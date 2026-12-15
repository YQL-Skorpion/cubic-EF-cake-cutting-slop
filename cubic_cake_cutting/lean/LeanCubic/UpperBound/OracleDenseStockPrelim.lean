import LeanCubic.UpperBound.OracleDenseTypes
import LeanCubic.UpperBound.OracleDensePrelim
import LeanCubic.UpperBound.OracleDensePrelimFull
import LeanCubic.UpperBound.OracleDenseAuditG3
import LeanCubic.UpperBound.DensePlacements
import LeanCubic.UpperBound.PathCertificates
import LeanCubic.UpperBound.OracleDenseLoop

/-!
# The full preliminary stage of a dense level-`j` call

`runDenseStockPrelim` is the preliminary stage of a dense call at level `1 ≤ j ≤ H` (Sections F.2
and G.1, Appendix D). It either returns an outcome that it has verified, or hands the loop and the
audit a state `st` together with the extension `ext` of `OracleDenseAuditG3` and placement metadata,
with `st.Valid` and `DenseAuditExtValid` (`StockPrelimReady.Valid.prelim`).

1. Every row reads the working slot `W`. For each incoming class `H` we fit the heavy private part
   of the normalized entrance table by `a_i + p_l` (`OptimalPrivateFit`, Appendix D). All open
   readers of a heavy private title share one reader, but there can be `k^2` such incidences, so
   their child entries are compressed through these `2k` parameters.
2. If some class misses the cap `δ_cap = F / (400 k)`, Lemma D.1 gives a heavy batch of weight
   above `1/8` with forcing loss at least `δ_cap`. We pay it at once (Section D.2): the reference
   buyer cuts `W` into one grant per title, shifted by the raised-table subsidies, and a tail. The
   audiences test the pieces. A failed test is a discrepancy on the intact slot, and otherwise the
   batch is deleted and guarded, which is a continuation charged by `PhaseLeafEvent.privatePrice`
   (`pay_sem`).
3. Otherwise we cut and test the two layouts of `OracleDensePrelimFull`. A failed test is a
   discrepancy on the intact slot. If the surviving graph of the forcing-loss pruning is not
   elementary, and the entry account can be read again within the level budget, we return it as a
   graph division with `HeldBound` (`prune_sem`).
4. On each layout `a`, the audiences read the placed pieces, every row reads `W_a`, and we cut
   prefixes of `W_a` (Section D.1): one residual prefix for each public, light or exceptional
   incidence, and one buyer prefix `P_r` and one title prefix `P_s` per row and title for the
   fitted incidences. The debit intervals of an incidence are at most five sub-slots of `W_a`
   (`wsp`, after `workingSlotPieces`), and none for a matched incidence. The child readers read
   the prefixes, and the child's table is minus the value of the debit intervals
   (`LayRec.childA_eq`). In the call's measures the score plus the debits is at most the common cap
   (the row's largest open score), and at least the cap minus `b_i` unless the entry is clipped at
   `4 σ_i(W_a)` (`LayRec.parent_table`). The error `b_i` is the class's fit error plus the matched
   entry's error, and `K_tax b_i ≤ F σ_i(W) / (200 k)`.
5. The placement metadata (`DensePlacementMeta`) records the reference buyer, its retained heavy
   component (the input of Proposition 3.3.4) and its candidate heads (the input of Proposition
   3.3.5, Section E.2), and the child's depot.

The main results are `runDenseStockPrelim_spec`, with at most `(30/64) levelWorkBudget C_w K j`
queries for `C_w ≥ C_w_stock_prelim`, and the callback `stockPrelimRunner` of `OracleDenseLoop`.

What is left out.
* The stock of Section C.2 is not prepared: `ext` records equal stock with no foreground, and the
  reserve stays empty. `TK.prepareStockMemo` cuts the special slots `W_1, W_2, T_1, T_2` and the
  anchor host from its own public stock (`PreparedStockValid.hSpecialFromPublic`), so running it
  means replacing the six-piece layout cut of `OracleDensePrelim` and its score transfer.
* `OracleDenseLoop.accountReadCost` charges every pre-grant once per open incidence. On a graph
  with many private incidences the entry account of the pruning exit can exceed the level budget.
  The stage then hands the layouts on, and `StockPrelimReady.Valid.surv` records why.
* The measured hypotheses of Propositions 3.3.4 and 3.3.5 come from the audit of Section F.5.
-/

namespace LeanCubic.UpperBound.OracleDenseStockPrelim

open LeanCubic.UpperBound
open LeanCubic.UpperBound.TrialToolkit
open LeanCubic.UpperBound.OracleDenseTypes
open LeanCubic.UpperBound.OracleDensePrelim
open LeanCubic.UpperBound.OracleDensePrelimFull
open LeanCubic.UpperBound.OracleDenseAuditG3
open Set MeasureTheory
open scoped BigOperators

/-! ## Part 1: Reading and cutting tools -/

section Tools

variable {n k : ℕ}

/-- Read, for each pair `(r, l)` of the list, the slots `slotOf l` in the measure of `rd r`, and
record the sum of their values in a table. -/
noncomputable def readGrid (rd : Fin k → Fin n) (slotOf : Fin k → List CakeSlot) :
    List (Fin k × Fin k) → RWTree n (Fin k → Fin k → ℝ)
  | [] => .pure fun _ _ => 0
  | p :: rest =>
      (TK.evalSlotListOnFinset (slotOf p.2) {rd p.1}).bind fun fn =>
        (readGrid rd slotOf rest).map fun tbl r l =>
          if r = p.1 ∧ l = p.2 then fn (rd p.1) else tbl r l

theorem readGrid_spec (V : Fin n → CakeValuation) (rd : Fin k → Fin n)
    (slotOf : Fin k → List CakeSlot) :
    ∀ ps : List (Fin k × Fin k),
      RWTree.Spec V (fun tbl => ∀ p ∈ ps, tbl p.1 p.2 = listVal (V (rd p.1)) (slotOf p.2))
        ((ps.map fun p => (slotOf p.2).length).sum) (readGrid rd slotOf ps)
  | [] => .pure fun _ h => nomatch h
  | p :: rest => by
      have hb : ((p :: rest).map fun p => (slotOf p.2).length).sum =
          (slotOf p.2).length * ({rd p.1} : Finset (Fin n)).card +
            ((rest.map fun p => (slotOf p.2).length).sum) := by
        simp
      rw [hb]
      refine (TK.evalSlotListOnFinset_spec V (slotOf p.2) {rd p.1}).bind fun fn hfn => ?_
      refine (readGrid_spec V rd slotOf rest).map fun tbl htbl q hq => ?_
      by_cases hqp : q.1 = p.1 ∧ q.2 = p.2
      · simp only [hqp, and_self, ite_true]
        rw [hfn (rd p.1) (Finset.mem_singleton_self _)]
        rfl
      · simp only [hqp, ite_false]
        rcases List.mem_cons.mp hq with rfl | hq'
        · exact absurd ⟨rfl, rfl⟩ hqp
        · exact htbl q hq'

/-- Read the slot `S i` in the measure of `rd i`, for every row `i`. -/
noncomputable def readRows (rd : Fin k → Fin n) (S : Fin k → CakeSlot) : RWTree n (Fin k → ℝ) :=
  runFin k fun i => .eval (rd i) (S i).leftEnd (S i).rightEnd .pure

theorem readRows_spec (V : Fin n → CakeValuation) (rd : Fin k → Fin n) (S : Fin k → CakeSlot) :
    RWTree.Spec V (fun v => ∀ i, v i = (V (rd i)).val (S i).toSet) k (readRows rd S) := by
  have h := spec_runFin (V := V) k (fun i v => v = (V (rd i)).val (S i).toSet) (fun _ => 1)
    (fun i => .eval (rd i) (S i).leftEnd (S i).rightEnd .pure)
    (fun i => .eval (S i).hLeft (S i).hLe (S i).hRight
      (.pure (LeanCubic.UpperBound.val_Ioc_eq_val_Icc _ (S i).hLe).symm))
  unfold readRows
  simpa using h

/-- Cut a prefix of value `t` off the slot `W`, in the measure of `b`. A target `t ≤ 0` gives the
empty prefix without a query. -/
noncomputable def cutPrefix (b : Fin n) (W : CakeSlot) (t : ℝ) : RWTree n CakeSlot :=
  if t ≤ 0 then .pure (W.prefixAt W.leftEnd)
  else .cut b W.leftEnd t fun x => .pure (W.prefixAt x)

/-- `P` is a prefix of `W`. -/
structure IsPrefix (W P : CakeSlot) : Prop where
  left : P.leftEnd = W.leftEnd
  right_le : P.rightEnd ≤ W.rightEnd

lemma IsPrefix.subset {W P : CakeSlot} (h : IsPrefix W P) : P.toSet ⊆ W.toSet := by
  intro x hx
  exact ⟨h.left ▸ hx.1, hx.2.trans h.right_le⟩

lemma isPrefix_prefixAt (W : CakeSlot) (x : ℝ) : IsPrefix W (W.prefixAt x) :=
  ⟨rfl, W.clamp_le_rightEnd x⟩

/-- Two prefixes of one slot are nested. The larger value in any measure has the larger end. -/
lemma IsPrefix.subset_of_le {W P Q : CakeSlot} (hP : IsPrefix W P) (hQ : IsPrefix W Q)
    (h : P.rightEnd ≤ Q.rightEnd) : P.toSet ⊆ Q.toSet := by
  intro x hx
  exact ⟨hQ.left ▸ hP.left ▸ hx.1, hx.2.trans h⟩

/-- If `v(P) < v(Q)` for two prefixes of one slot, then `P ⊆ Q`. -/
lemma IsPrefix.subset_of_val_lt (v : CakeValuation) {W P Q : CakeSlot} (hP : IsPrefix W P)
    (hQ : IsPrefix W Q) (h : v.val P.toSet < v.val Q.toSet) : P.toSet ⊆ Q.toSet := by
  refine hP.subset_of_le hQ (le_of_not_gt fun hlt => ?_)
  have : Q.toSet ⊆ P.toSet := hQ.subset_of_le hP hlt.le
  exact absurd (v.val_mono this) (not_le.mpr h)

theorem cutPrefix_spec (V : Fin n → CakeValuation) (b : Fin n) (W : CakeSlot) {t : ℝ}
    (ht0 : 0 ≤ t) (ht : t ≤ (V b).val W.toSet) :
    RWTree.Spec V (fun P => IsPrefix W P ∧ (V b).val P.toSet = t) 1 (cutPrefix b W t) := by
  unfold cutPrefix
  split_ifs with hle
  · refine .pure ⟨isPrefix_prefixAt W _, ?_⟩
    have ht' : t = 0 := le_antisymm hle ht0
    have hc : W.clamp W.leftEnd = W.leftEnd := W.clamp_eq_of_mem le_rfl W.hLe
    simp [CakeSlot.prefixAt, CakeSlot.toSet, hc, ht']
  · have hW1 : W.toSet ⊆ Set.Icc W.leftEnd 1 := fun x hx => ⟨hx.1.le, hx.2.trans W.hRight⟩
    refine .cut W.hLeft (W.hLe.trans W.hRight) ht0 (ht.trans ((V b).val_mono hW1)) ?_
    intro x hax _ hx
    refine .pure ⟨isPrefix_prefixAt W x, ?_⟩
    simp only [CakeSlot.prefixAt, CakeSlot.toSet, CakeSlot.clamp, max_eq_right
      (le_min hax W.hLe)]
    rcases le_total x W.rightEnd with hxr | hxr
    · rw [min_eq_left hxr, LeanCubic.UpperBound.val_Ioc_eq_val_Icc _ hax, hx]
    · rw [min_eq_right hxr]
      have h1 : (V b).val W.toSet ≤ t := by
        rw [← hx, CakeSlot.toSet, LeanCubic.UpperBound.val_Ioc_eq_val_Icc _ W.hLe]
        exact (V b).val_mono (Set.Icc_subset_Icc_right hxr)
      exact le_antisymm h1 ht

/-- Cut one prefix of `W` for each key of a list, in the measure `rd p` with target `tgt p`. -/
noncomputable def cutGrid {α : Type} [DecidableEq α] (rd : α → Fin n) (W : CakeSlot)
    (tgt : α → ℝ) : List α → RWTree n (α → CakeSlot)
  | [] => .pure fun _ => W.prefixAt W.leftEnd
  | p :: rest =>
      (cutPrefix (rd p) W (tgt p)).bind fun P =>
        (cutGrid rd W tgt rest).map fun tbl q => if q = p then P else tbl q

theorem cutGrid_spec {α : Type} [DecidableEq α] (V : Fin n → CakeValuation) (rd : α → Fin n)
    (W : CakeSlot) (tgt : α → ℝ) :
    ∀ ps : List α, (∀ p ∈ ps, 0 ≤ tgt p ∧ tgt p ≤ (V (rd p)).val W.toSet) →
      RWTree.Spec V
        (fun tbl => (∀ p, IsPrefix W (tbl p)) ∧
          ∀ p ∈ ps, (V (rd p)).val (tbl p).toSet = tgt p)
        ps.length (cutGrid rd W tgt ps)
  | [], _ => .pure ⟨fun _ => isPrefix_prefixAt W _, fun _ h => nomatch h⟩
  | p :: rest, hps => by
      have hb : (p :: rest).length = 1 + rest.length := by simp [Nat.add_comm]
      rw [hb]
      have hp := hps p List.mem_cons_self
      refine (cutPrefix_spec V (rd p) W hp.1 hp.2).bind fun P ⟨hP, hPv⟩ => ?_
      refine (cutGrid_spec V rd W tgt rest fun q hq => hps q (List.mem_cons_of_mem _ hq)).map
        fun tbl ⟨htP, htv⟩ => ⟨fun q => ?_, fun q hq => ?_⟩
      · by_cases hqp : q = p
        · simp only [hqp, ite_true]; exact hP
        · simp only [hqp, ite_false]; exact htP q
      · by_cases hqp : q = p
        · subst hqp; simp only [ite_true]; exact hPv
        · simp only [hqp, ite_false]
          rcases List.mem_cons.mp hq with h | h
          · exact absurd h hqp
          · exact htv q h

/-- Read `S p` in the measure `rd p` for each key of a list. -/
noncomputable def readKeys {α : Type} [DecidableEq α] (rd : α → Fin n) (S : α → CakeSlot) :
    List α → RWTree n (α → ℝ)
  | [] => .pure fun _ => 0
  | p :: rest =>
      (RWTree.eval (rd p) (S p).leftEnd (S p).rightEnd RWTree.pure).bind fun v =>
        (readKeys rd S rest).map fun tbl q => if q = p then v else tbl q

theorem readKeys_spec {α : Type} [DecidableEq α] (V : Fin n → CakeValuation) (rd : α → Fin n)
    (S : α → CakeSlot) :
    ∀ ps : List α,
      RWTree.Spec V (fun tbl => ∀ p ∈ ps, tbl p = (V (rd p)).val (S p).toSet)
        ps.length (readKeys rd S ps)
  | [] => .pure fun _ h => nomatch h
  | p :: rest => by
      have hb : (p :: rest).length = 1 + rest.length := by simp [Nat.add_comm]
      rw [hb]
      refine RWTree.Spec.bind (RWTree.Spec.eval (S p).hLeft (S p).hLe (S p).hRight (.pure rfl))
        fun v hv => ?_
      have hv' : v = (V (rd p)).val (S p).toSet := by
        rw [← hv]; exact (LeanCubic.UpperBound.val_Ioc_eq_val_Icc _ (S p).hLe).symm
      refine (readKeys_spec V rd S rest).map fun tbl htbl q hq => ?_
      by_cases hqp : q = p
      · subst hqp; simp only [ite_true]; exact hv'
      · simp only [hqp, ite_false]
        rcases List.mem_cons.mp hq with h | h
        · exact absurd h hqp
        · exact htbl q h

end Tools


/-! ## Part 2: Pieces of a working slot counted with multiplicity -/

section Pieces

/-- The slot `(x_s, x_r]` between the ends of two prefixes, and `W \ P_s` (Section D.1). -/
def midSlot (Pr Ps : CakeSlot) : CakeSlot := Pr.suffixAt Ps.rightEnd

/-- The `≤ 5` pieces of `W` that represent the deficit `(m - n) v(W) + v(P_r) - v(P_s)`, as in
`workingSlotPieces`: the slot between the two marks when `m ≤ n`, and otherwise the suffix
`W \ P_s`, `m - n - 1` whole copies of `W` and the prefix `P_r`. -/
def wsp (W Pr Ps : CakeSlot) (m n : ℤ) : List CakeSlot :=
  if m ≤ n then [midSlot Pr Ps]
  else [W.suffixAt Ps.rightEnd] ++ List.replicate (m - n - 1).toNat W ++ [Pr]

lemma listVal_append (v : CakeValuation) (L₁ L₂ : List CakeSlot) :
    listVal v (L₁ ++ L₂) = listVal v L₁ + listVal v L₂ := by
  simp [listVal, List.map_append, List.sum_append]

lemma listVal_replicate (v : CakeValuation) (q : ℕ) (W : CakeSlot) :
    listVal v (List.replicate q W) = q * v.val W.toSet := by
  simp [listVal, List.map_replicate, List.sum_replicate, nsmul_eq_mul]

@[simp] lemma listVal_nil (v : CakeValuation) : listVal v [] = 0 := by simp [listVal]

@[simp] lemma listVal_singleton (v : CakeValuation) (S : CakeSlot) :
    listVal v [S] = v.val S.toSet := by simp [listVal]

lemma listVal_nonneg (v : CakeValuation) (L : List CakeSlot) : 0 ≤ listVal v L := by
  unfold listVal
  exact List.sum_nonneg fun x hx => by
    obtain ⟨S, -, rfl⟩ := List.mem_map.mp hx
    exact v.val_nonneg _

/-- A list of sub-slots of `W` has value at most its length times `v(W)`. -/
lemma listVal_le_length_mul (v : CakeValuation) {W : CakeSlot} :
    ∀ L : List CakeSlot, (∀ S ∈ L, S.toSet ⊆ W.toSet) →
      listVal v L ≤ L.length * v.val W.toSet
  | [], _ => by simp
  | S :: L, h => by
      have h1 := v.val_mono (h S List.mem_cons_self)
      have h2 := listVal_le_length_mul v L fun T hT => h T (List.mem_cons_of_mem _ hT)
      have : listVal v (S :: L) = v.val S.toSet + listVal v L := by simp [listVal]
      rw [this]
      push_cast [List.length_cons]
      linarith

/-- The part of a slot `T` after the end of a prefix `P` of `T` is worth `v(T) - v(P)`. -/
lemma val_suffixAt_prefix (v : CakeValuation) {T P : CakeSlot} (hl : P.leftEnd = T.leftEnd)
    (hr : P.rightEnd ≤ T.rightEnd) :
    v.val (T.suffixAt P.rightEnd).toSet = v.val T.toSet - v.val P.toSet := by
  have hpre : (T.prefixAt P.rightEnd).toSet = P.toSet := by
    have hc : T.clamp P.rightEnd = P.rightEnd := T.clamp_eq_of_mem (hl ▸ P.hLe) hr
    simp [CakeSlot.prefixAt, CakeSlot.toSet, hc, hl]
  have hU := T.prefixAt_union_suffixAt P.rightEnd
  have hD := T.disjoint_prefixAt_suffixAt P.rightEnd
  have hsum := v.val_union_disjoint hD (T.suffixAt P.rightEnd).measurableSet
  rw [hU, hpre] at hsum
  linarith

/-- Of two prefixes of one slot, the one of larger value has the larger end. -/
lemma IsPrefix.rightEnd_le_of_val_lt (v : CakeValuation) {W P Q : CakeSlot} (hP : IsPrefix W P)
    (hQ : IsPrefix W Q) (h : v.val P.toSet < v.val Q.toSet) : P.rightEnd ≤ Q.rightEnd := by
  by_contra hlt
  push Not at hlt
  have : Q.toSet ⊆ P.toSet := hQ.subset_of_le hP hlt.le
  exact absurd (v.val_mono this) (not_le.mpr h)

variable {W Pr Ps : CakeSlot} {m n : ℤ}

lemma wsp_length_le (h4 : m - n ≤ 4) : (wsp W Pr Ps m n).length ≤ 5 := by
  unfold wsp
  split_ifs
  · simp
  · simp only [List.length_append, List.length_singleton, List.length_replicate]
    omega

lemma wsp_sub (hPr : IsPrefix W Pr) : ∀ S ∈ wsp W Pr Ps m n, S.toSet ⊆ W.toSet := by
  intro S hS
  unfold wsp at hS
  split_ifs at hS
  · simp only [List.mem_singleton] at hS
    subst hS
    exact (Pr.suffixAt_subset _).trans hPr.subset
  · simp only [List.mem_append, List.mem_singleton, List.mem_replicate] at hS
    rcases hS with (rfl | ⟨-, rfl⟩) | rfl
    · exact W.suffixAt_subset _
    · exact subset_rfl
    · exact hPr.subset

/-- The value of the pieces in any measure (`workingSlotPieces_sum_additive`). -/
lemma listVal_wsp (v : CakeValuation) (hPr : IsPrefix W Pr) (hPs : IsPrefix W Ps)
    (h0 : n ≤ m) (hord : m ≤ n → Ps.rightEnd ≤ Pr.rightEnd) :
    listVal v (wsp W Pr Ps m n) =
      ((m - n : ℤ) : ℝ) * v.val W.toSet + v.val Pr.toSet - v.val Ps.toSet := by
  unfold wsp
  split_ifs with hle
  · have hmn : m = n := le_antisymm hle h0
    rw [listVal_singleton, midSlot,
      val_suffixAt_prefix v (hPs.left.trans hPr.left.symm) (hord hle), hmn, sub_self]
    simp
  · have hpos : 1 ≤ m - n := by omega
    rw [listVal_append, listVal_append, listVal_singleton, listVal_singleton, listVal_replicate,
      val_suffixAt_prefix v hPs.left hPs.right_le]
    have hcast : (((m - n - 1).toNat : ℕ) : ℝ) = ((m - n : ℤ) : ℝ) - 1 := by
      have hnn : 0 ≤ m - n - 1 := by omega
      have h1 : (((m - n - 1).toNat : ℤ) : ℝ) = ((m - n - 1 : ℤ) : ℝ) := by
        rw [Int.toNat_of_nonneg hnn]
      push_cast at h1 ⊢
      linarith
    rw [hcast]
    ring

/-- The `q` whole copies of `W` and one prefix `P` of an individually cut entry. -/
def exactPieces (W P : CakeSlot) (q : ℕ) : List CakeSlot := List.replicate q W ++ [P]

lemma exactPieces_length (W P : CakeSlot) (q : ℕ) : (exactPieces W P q).length = q + 1 := by
  simp [exactPieces]

lemma exactPieces_sub {W P : CakeSlot} (hP : IsPrefix W P) (q : ℕ) :
    ∀ S ∈ exactPieces W P q, S.toSet ⊆ W.toSet := by
  intro S hS
  simp only [exactPieces, List.mem_append, List.mem_replicate, List.mem_singleton] at hS
  rcases hS with ⟨-, rfl⟩ | rfl
  · exact subset_rfl
  · exact hP.subset

lemma listVal_exactPieces (v : CakeValuation) (W P : CakeSlot) (q : ℕ) :
    listVal v (exactPieces W P q) = q * v.val W.toSet + v.val P.toSet := by
  rw [exactPieces, listVal_append, listVal_replicate, listVal_singleton]

end Pieces

/-! ## Part 3: Appendix D on a dense entrance -/

section AppendixD

variable {n K k : ℕ} (inp : EnclosedLevelInput n K k)

/-- Rows of incoming class `c`. They share one reader on new cake. -/
def clsSet (c : Fin inp.numCls) : Finset (Fin k) := Finset.univ.filter fun i => inp.cls i = c

/-- Tax multiplier of the anchor. With `K_tax = 1` the cap of Section D.2 is `F / (400 k)`, which
leaves room for the matched-entry error of the layouts. -/
noncomputable def K_taxS : ℝ := 1

/-- The capped threshold `δ_cap = F / (400 k K_tax)` on the fit error, in normalized entrance
units (Section D.2). -/
noncomputable def δcap (k : ℕ) : ℝ := Fm k / (400 * k)

/-- The optimal private fit of class `c` on the normalized entrance table (Appendix D). -/
noncomputable def fitC (sv : Fin k → ℝ) (c : Fin inp.numCls) :
    OptimalPrivateFit inp.G (clsSet inp c) (dLev inp) (normTable inp sv) :=
  chooseOptimalPrivateFit _ _ _ _

/-- Every class fits within the capped threshold. -/
def FitOK (sv : Fin k → ℝ) : Prop := ∀ c, (fitC inp sv c).b ≤ δcap k

/-- A heavy private incidence of the row's class that is not an exception of its fit. -/
def IsFittedEdge (sv : Fin k → ℝ) (i l : Fin k) : Prop :=
  (i, l) ∈ inp.G.heavyPrivateEdges (clsSet inp (inp.cls i)) (dLev inp) \ (fitC inp sv (inp.cls i)).S

/-- An open incidence off the matching `M` whose deficit is cut individually: public titles,
light titles, and exceptions of the fit. -/
def IsExactEdge (sv : Fin k → ℝ) (M : Fin k ≃ Fin k) (e : Fin k × Fin k) : Prop :=
  e ∈ inp.G.edges ∧ e.2 ≠ M e.1 ∧ ¬ IsFittedEdge inp sv e.1 e.2

open Classical in
/-- The individually cut incidences, as a list. -/
noncomputable def exactList (sv : Fin k → ℝ) (M : Fin k ≃ Fin k) : List (Fin k × Fin k) :=
  (inp.G.edges.filter (IsExactEdge inp sv M)).toList

lemma mem_exactList {sv : Fin k → ℝ} {M : Fin k ≃ Fin k} {e : Fin k × Fin k} :
    e ∈ exactList inp sv M ↔ IsExactEdge inp sv M e := by
  classical
  unfold exactList
  rw [Finset.mem_toList, Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨h.1, h⟩⟩

/-- A reader of title `l`: its partner in the entrance matching. -/
def titleRow (l : Fin k) : Fin k := inp.M₀.symm l

/-- Incoming representative of row `i`. -/
def rep (i : Fin k) : Fin k := inp.clsRep (inp.cls i)

/-- The child's reader of row `i` (`OracleDensePrelim.root`). -/
noncomputable def cRd (i : Fin k) : Fin n := inp.buyers (root inp i)

open Classical in
/-- The pairs `(r, l)` of a title and an incoming representative of one of its readers. -/
noncomputable def auditPairs : List (Fin k × Fin k) :=
  (List.finRange k).flatMap fun l => (readerReps inp l).toList.map fun r => (r, l)

lemma mem_auditPairs {r l : Fin k} : (r, l) ∈ auditPairs inp ↔ r ∈ readerReps inp l := by
  classical
  unfold auditPairs
  simp only [List.mem_flatMap, List.mem_finRange, true_and, List.mem_map, Finset.mem_toList,
    Prod.mk.injEq]
  constructor
  · rintro ⟨l', r', hr', rfl, rfl⟩; exact hr'
  · intro h; exact ⟨l, r, h, rfl, rfl⟩

lemma rep_mem_readerReps {i l : Fin k} (h : (i, l) ∈ inp.G.edges) :
    rep inp i ∈ readerReps inp l :=
  Finset.mem_image.mpr ⟨i, BipOpenGraph.mem_readers.mpr h, rfl⟩

lemma length_auditPairs : (auditPairs inp).length = ∑ l, (readerReps inp l).card := by
  classical
  unfold auditPairs
  simp only [List.length_flatMap, List.length_map, Finset.length_toList]
  rw [← Fin.sum_univ_def]

end AppendixD

/-! ## Part 4: The record of one layout -/

/-- What the preliminary stage reads and cuts on one layout. -/
structure LayRec (k : ℕ) where
  /-- `σ_r(placed l)` for each title `l` and incoming representative `r` of its readers. -/
  PV : Fin k → Fin k → ℝ
  /-- `σ_i(W_a)` in the incoming measure of row `i`. -/
  wA : Fin k → ℝ
  /-- Buyer prefixes `P_r` and title prefixes `P_s` of `W_a` (Section D.1). -/
  Pr : Fin k → CakeSlot
  Ps : Fin k → CakeSlot
  /-- The residual prefix of each individually cut incidence. -/
  Pe : Fin k × Fin k → CakeSlot
  /-- Readings in the child readers: `W_a`, the buyer and title prefixes, and the residual
  prefixes. -/
  cW : Fin k → ℝ
  cPr : Fin k → ℝ
  cPs : Fin k → ℝ
  cPe : Fin k × Fin k → ℝ

namespace LayRec

variable {n K k : ℕ} (inp : EnclosedLevelInput n K k) (sv : Fin k → ℝ) (M : Fin k ≃ Fin k)
  (W : CakeSlot) (R : LayRec k)

/-- The call's score of title `l` in row `i` after the placements of the layout. -/
def sc (i l : Fin k) : ℝ := inp.A_mod i l + R.PV (rep inp i) l

/-- The common cap of row `i`: its largest open score after the placements. -/
noncomputable def cap (i : Fin k) : ℝ := inp.G.openRowMax (sc inp R) i

/-- Deficit of an individually cut entry. -/
noncomputable def dEx (i l : Fin k) : ℝ := cap inp R i - sc inp R i l

/-- Whole copies of `W_a` in an individually cut entry, clipped at `4`. -/
noncomputable def qEx (i l : Fin k) : ℕ := min 4 ⌊dEx inp R i l / R.wA i⌋₊

/-- Target of the residual prefix of an individually cut entry. -/
noncomputable def tEx (p : Fin k × Fin k) : ℝ :=
  min (dEx inp R p.1 p.2) (4 * R.wA p.1) - (qEx inp R p.1 p.2 : ℝ) * R.wA p.1

/-- Row term `α_i = M_i - (u_i + g) σ(W)` of the fitted deficit `α_i - β_l` (Section D.1). -/
noncomputable def α (i : Fin k) : ℝ :=
  cap inp R i - ((fitC inp sv (inp.cls i)).u i + (fitC inp sv (inp.cls i)).g) * sv i

/-- Title term `β_l = p_l σ(W) + σ(placed l)` of the fitted deficit. -/
noncomputable def β (l : Fin k) : ℝ :=
  (fitC inp sv (inp.cls (titleRow inp l))).p l * sv (titleRow inp l) +
    R.PV (rep inp (titleRow inp l)) l

/-- Fitted deficit `α_i - β_l` of a heavy private incidence. -/
noncomputable def dFit (i l : Fin k) : ℝ := α inp sv R i - β inp sv R l

open Classical in
/-- **The debit intervals of the layout** (Section F.2 and Appendix D): none on a matched entry,
the five-piece representation of the fitted deficit on a heavy private incidence, and whole copies
plus a residual prefix on an individually cut one. -/
noncomputable def debits (i l : Fin k) : List CakeSlot :=
  if (i, l) ∉ inp.G.edges ∨ l = M i then []
  else if IsFittedEdge inp sv i l then
    if dFit inp sv R i l ≤ 0 then []
    else if 4 * R.wA i ≤ dFit inp sv R i l then List.replicate 4 W
    else wsp W (R.Pr i) (R.Ps l) (slotQuot (R.wA i) (α inp sv R i)) (slotQuot (R.wA i) (β inp sv R l))
  else exactPieces W (R.Pe (i, l)) (qEx inp R i l)

open Classical in
/-- **The child's table** in the child readers' measures, computed from the readings. -/
noncomputable def childA (i l : Fin k) : ℝ :=
  if (i, l) ∉ inp.G.edges ∨ l = M i then 0
  else if IsFittedEdge inp sv i l then
    if dFit inp sv R i l ≤ 0 then 0
    else if 4 * R.wA i ≤ dFit inp sv R i l then -(4 * R.cW i)
    else -(((slotQuot (R.wA i) (α inp sv R i) - slotQuot (R.wA i) (β inp sv R l) : ℤ) : ℝ) *
      R.cW i + R.cPr i - R.cPs l)
  else -((qEx inp R i l : ℝ) * R.cW i + R.cPe (i, l))

end LayRec


/-! ## Part 5: The queries on one layout -/

section LayoutTree

variable {n K k : ℕ} (inp : EnclosedLevelInput n K k)

/-- The record before the cuts: only the placed readings and the readings of `W_a`, which fix all
the targets. -/
def preRec (PV : Fin k → Fin k → ℝ) (wA : Fin k → ℝ) (W : CakeSlot) : LayRec k :=
  ⟨PV, wA, fun _ => W, fun _ => W, fun _ => W, 0, 0, 0, 0⟩

/-- The queries of one layout with working slot `W` and placed pieces `placedOf`: the audience of
each title reads its placed pieces, every row reads `W`, the rows cut the buyer, title and
residual prefixes of `W`, and the child readers read `W` and the prefixes. -/
noncomputable def layoutTree (sv : Fin k → ℝ) (M : Fin k ≃ Fin k) (W : CakeSlot)
    (placedOf : Fin k → List CakeSlot) : RWTree n (LayRec k) :=
  (readGrid inp.reader placedOf (auditPairs inp)).bind fun PV =>
  (readRows inp.reader (fun _ => W)).bind fun wA =>
  (cutGrid inp.reader W
      (fun i => slotRem (wA i) (LayRec.α inp sv (preRec PV wA W) i)) (List.finRange k)).bind
    fun Pr =>
  (cutGrid (fun l => inp.reader (titleRow inp l)) W
      (fun l => slotRem (wA (titleRow inp l)) (LayRec.β inp sv (preRec PV wA W) l))
      (List.finRange k)).bind fun Ps =>
  (cutGrid (fun p => inp.reader p.1) W (LayRec.tEx inp (preRec PV wA W))
      (exactList inp sv M)).bind fun Pe =>
  (readRows (cRd inp) (fun _ => W)).bind fun cW =>
  (readRows (cRd inp) Pr).bind fun cPr =>
  (readKeys (fun l => cRd inp (titleRow inp l)) Ps (List.finRange k)).bind fun cPs =>
  (readKeys (fun p => cRd inp p.1) Pe (exactList inp sv M)).map fun cPe =>
  ⟨PV, wA, Pr, Ps, Pe, cW, cPr, cPs, cPe⟩

/-- What the queries of one layout record. -/
structure LayRec.Valid (V : Fin n → CakeValuation) (sv : Fin k → ℝ) (M : Fin k ≃ Fin k)
    (W : CakeSlot) (placedOf : Fin k → List CakeSlot) (R : LayRec k) : Prop where
  PV_eq : ∀ l, ∀ r ∈ readerReps inp l, R.PV r l = listVal (V (inp.reader r)) (placedOf l)
  wA_eq : ∀ i, R.wA i = (V (inp.reader i)).val W.toSet
  Pr_pre : ∀ i, IsPrefix W (R.Pr i)
  Pr_val : ∀ i, (V (inp.reader i)).val (R.Pr i).toSet = slotRem (R.wA i) (LayRec.α inp sv R i)
  Ps_pre : ∀ l, IsPrefix W (R.Ps l)
  Ps_val : ∀ l, (V (inp.reader (titleRow inp l))).val (R.Ps l).toSet =
    slotRem (R.wA (titleRow inp l)) (LayRec.β inp sv R l)
  Pe_pre : ∀ p, IsPrefix W (R.Pe p)
  Pe_val : ∀ p ∈ exactList inp sv M, (V (inp.reader p.1)).val (R.Pe p).toSet = LayRec.tEx inp R p
  cW_eq : ∀ i, R.cW i = (V (cRd inp i)).val W.toSet
  cPr_eq : ∀ i, R.cPr i = (V (cRd inp i)).val (R.Pr i).toSet
  cPs_eq : ∀ l, R.cPs l = (V (cRd inp (titleRow inp l))).val (R.Ps l).toSet
  cPe_eq : ∀ p ∈ exactList inp sv M, R.cPe p = (V (cRd inp p.1)).val (R.Pe p).toSet

/-- Budget of the queries of one layout. -/
noncomputable def layoutBudget (sv : Fin k → ℝ) (M : Fin k ≃ Fin k)
    (placedOf : Fin k → List CakeSlot) : ℕ :=
  ((auditPairs inp).map fun p => (placedOf p.2).length).sum +
    (k + (k + (k + ((exactList inp sv M).length +
      (k + (k + (k + (exactList inp sv M).length)))))))

/-- The open scores of a row are at most its cap. -/
lemma LayRec.sc_le_cap (R : LayRec k) {i l : Fin k} (h : (i, l) ∈ inp.G.edges) :
    LayRec.sc inp R i l ≤ LayRec.cap inp R i :=
  BipOpenGraph.le_openRowMax _ h

lemma LayRec.dEx_nonneg (R : LayRec k) {i l : Fin k} (h : (i, l) ∈ inp.G.edges) :
    0 ≤ LayRec.dEx inp R i l := by
  unfold LayRec.dEx; linarith [LayRec.sc_le_cap inp R h]

/-- The whole copies and the residual of an individually cut entry. -/
lemma LayRec.tEx_bounds (R : LayRec k) {i l : Fin k} (h : (i, l) ∈ inp.G.edges)
    (hw : 0 < R.wA i) :
    0 ≤ LayRec.tEx inp R (i, l) ∧ LayRec.tEx inp R (i, l) < R.wA i ∧
      (LayRec.qEx inp R i l : ℝ) * R.wA i + LayRec.tEx inp R (i, l) =
        min (LayRec.dEx inp R i l) (4 * R.wA i) ∧
      LayRec.qEx inp R i l ≤ 4 := by
  have hD := LayRec.dEx_nonneg inp R h
  set D := LayRec.dEx inp R i l with hDdef
  set w := R.wA i
  have hq : LayRec.qEx inp R i l = min 4 ⌊D / w⌋₊ := rfl
  have ht : LayRec.tEx inp R (i, l) = min D (4 * w) - (LayRec.qEx inp R i l : ℝ) * w := rfl
  refine ⟨?_, ?_, by rw [ht]; ring, by rw [hq]; exact min_le_left _ _⟩
  · rw [ht, hq]
    rcases le_total 4 ⌊D / w⌋₊ with h4 | h4
    · rw [min_eq_left h4]
      have h4' : (4 : ℝ) ≤ D / w := by
        have := (Nat.le_floor_iff (div_nonneg hD hw.le)).mp h4
        exact_mod_cast this
      have : 4 * w ≤ D := by rwa [le_div_iff₀ hw] at h4'
      rw [min_eq_right this]; push_cast; linarith
    · rw [min_eq_right h4]
      have hfl : (⌊D / w⌋₊ : ℝ) * w ≤ D := by
        have := Nat.floor_le (div_nonneg hD hw.le)
        rwa [le_div_iff₀ hw] at this
      have hfl4 : (⌊D / w⌋₊ : ℝ) ≤ 4 := by exact_mod_cast h4
      rcases le_total D (4 * w) with hD4 | hD4
      · rw [min_eq_left hD4]; linarith
      · rw [min_eq_right hD4]; nlinarith
  · rw [ht, hq]
    rcases le_total 4 ⌊D / w⌋₊ with h4 | h4
    · rw [min_eq_left h4]
      have h4' : (4 : ℝ) ≤ D / w := by
        have := (Nat.le_floor_iff (div_nonneg hD hw.le)).mp h4
        exact_mod_cast this
      have : 4 * w ≤ D := by rwa [le_div_iff₀ hw] at h4'
      rw [min_eq_right this]; push_cast; linarith
    · rw [min_eq_right h4]
      have hlt : D / w < (⌊D / w⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
      have hlt' : D < ((⌊D / w⌋₊ : ℝ) + 1) * w := by rwa [div_lt_iff₀ hw] at hlt
      have := min_le_left D (4 * w)
      nlinarith

theorem layoutTree_spec (V : Fin n → CakeValuation) (sv : Fin k → ℝ) (M : Fin k ≃ Fin k)
    (W : CakeSlot) (placedOf : Fin k → List CakeSlot)
    (hW : ∀ i, 0 < (V (inp.reader i)).val W.toSet) :
    RWTree.Spec V (fun R => LayRec.Valid inp V sv M W placedOf R)
      (layoutBudget inp sv M placedOf) (layoutTree inp sv M W placedOf) := by
  unfold layoutTree layoutBudget
  refine (readGrid_spec V inp.reader placedOf (auditPairs inp)).bind fun PV hPV => ?_
  refine (readRows_spec V inp.reader (fun _ => W)).bind fun wA hwA => ?_
  have hwpos : ∀ i, 0 < wA i := fun i => by rw [hwA i]; exact hW i
  have hPrS := cutGrid_spec V inp.reader W
    (fun i => slotRem (wA i) (LayRec.α inp sv (preRec PV wA W) i)) (List.finRange k) fun i _ =>
      ⟨slotRem_nonneg (hwpos i) _, by rw [← hwA i]; exact (slotRem_lt (hwpos i) _).le⟩
  rw [List.length_finRange] at hPrS
  refine hPrS.bind fun Pr ⟨hPr, hPrv⟩ => ?_
  have hPsS := cutGrid_spec V (fun l => inp.reader (titleRow inp l)) W
    (fun l => slotRem (wA (titleRow inp l)) (LayRec.β inp sv (preRec PV wA W) l))
    (List.finRange k) fun l _ =>
      ⟨slotRem_nonneg (hwpos _) _, by rw [← hwA _]; exact (slotRem_lt (hwpos _) _).le⟩
  rw [List.length_finRange] at hPsS
  refine hPsS.bind fun Ps ⟨hPs, hPsv⟩ => ?_
  have hPeS := cutGrid_spec V (fun p => inp.reader p.1) W (LayRec.tEx inp (preRec PV wA W))
    (exactList inp sv M) fun p hp => by
      have hp' := (mem_exactList inp).mp hp
      have hb := LayRec.tEx_bounds inp (preRec PV wA W) hp'.1 (hwpos p.1)
      exact ⟨hb.1, by rw [← hwA p.1]; exact hb.2.1.le⟩
  refine hPeS.bind fun Pe ⟨hPe, hPev⟩ => ?_
  refine (readRows_spec V (cRd inp) (fun _ => W)).bind fun cW hcW => ?_
  refine (readRows_spec V (cRd inp) Pr).bind fun cPr hcPr => ?_
  have hcPsS := readKeys_spec V (fun l => cRd inp (titleRow inp l)) Ps (List.finRange k)
  rw [List.length_finRange] at hcPsS
  refine hcPsS.bind fun cPs hcPs => ?_
  refine (readKeys_spec V (fun p => cRd inp p.1) Pe (exactList inp sv M)).map
    fun cPe hcPe => ?_
  exact
    { PV_eq := fun l r hr => hPV (r, l) ((mem_auditPairs inp).mpr hr)
      wA_eq := hwA
      Pr_pre := hPr
      Pr_val := fun i => hPrv i (List.mem_finRange i)
      Ps_pre := hPs
      Ps_val := fun l => hPsv l (List.mem_finRange l)
      Pe_pre := hPe
      Pe_val := hPev
      cW_eq := hcW
      cPr_eq := hcPr
      cPs_eq := fun l => hcPs l (List.mem_finRange l)
      cPe_eq := hcPe }

end LayoutTree


/-! ## Part 6: The debit intervals convert the call's table -/

section Facts

variable {n K k : ℕ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {j₀ : ℕ}

lemma reader_rep (hinp : inp.Valid j₀ V) (i : Fin k) : inp.reader (rep inp i) = inp.reader i := by
  simp [EnclosedLevelInput.reader, rep, hinp.rep_cls]

lemma rep_eq_of_cls {i i' : Fin k} (h : inp.cls i = inp.cls i') : rep inp i = rep inp i' := by
  simp [rep, h]

lemma reader_eq_of_cls {i i' : Fin k} (h : inp.cls i = inp.cls i') :
    inp.reader i = inp.reader i' := by
  simp [EnclosedLevelInput.reader, h]

lemma cRd_eq_of_cls (hinp : inp.Valid j₀ V) {i i' : Fin k} (h : inp.cls i = inp.cls i') :
    cRd inp i = cRd inp i' := by
  unfold cRd
  rw [root_eq_of_reach hinp.rep_cls (reachable_of_link inp (Or.inl h))]

lemma titleRow_edge (hinp : inp.Valid j₀ V) (l : Fin k) : (titleRow inp l, l) ∈ inp.G.edges := by
  have h := hinp.matching (titleRow inp l)
  simpa [titleRow] using h

/-- A fitted incidence and the matched reader of its title lie in one class. -/
lemma cls_titleRow_of_fitted (hinp : inp.Valid j₀ V) {sv : Fin k → ℝ} {i l : Fin k}
    (h : IsFittedEdge inp sv i l) : inp.cls (titleRow inp l) = inp.cls i := by
  have h1 := (Finset.mem_sdiff.mp h).1
  rw [BipOpenGraph.mem_heavyPrivateEdges] at h1
  have hr := h1.2.2.1 (BipOpenGraph.mem_readers.mpr (titleRow_edge hinp l))
  simpa [clsSet] using hr

lemma fitted_edge {sv : Fin k → ℝ} {i l : Fin k} (h : IsFittedEdge inp sv i l) :
    (i, l) ∈ inp.G.edges := by
  have h1 := (Finset.mem_sdiff.mp h).1
  rw [BipOpenGraph.mem_heavyPrivateEdges] at h1
  exact h1.1

/-- The fit of class `c` bounds the normalized old score of a fitted incidence. -/
lemma fit_bound {sv : Fin k → ℝ} {i l : Fin k} (h : IsFittedEdge inp sv i l) :
    |normTable inp sv i l - (fitC inp sv (inp.cls i)).u i - (fitC inp sv (inp.cls i)).p l| ≤
      (fitC inp sv (inp.cls i)).g :=
  (fitC inp sv (inp.cls i)).abs_sub_le_g (e := (i, l)) h

end Facts

section LayoutFacts

variable {n K k : ℕ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {j₀ : ℕ}
  {sv : Fin k → ℝ} {M : Fin k ≃ Fin k} {W : CakeSlot} {placedOf : Fin k → List CakeSlot}
  {R : LayRec k}

/-- The recorded score is the call's score after the placements. -/
lemma LayRec.sc_eq (hinp : inp.Valid j₀ V) (hR : LayRec.Valid inp V sv M W placedOf R)
    (hpw : ∀ l, (placedOf l).Pairwise fun S T => Disjoint S.toSet T.toSet) {i l : Fin k}
    (hil : (i, l) ∈ inp.G.edges) :
    LayRec.sc inp R i l = inp.score V placedOf i l := by
  unfold LayRec.sc EnclosedLevelInput.score EnclosedLevelInput.mval
  rw [hR.PV_eq l _ (rep_mem_readerReps inp hil), reader_rep hinp, val_slotListSet_of_pw _ (hpw l)]
  rfl

lemma LayRec.wA_pos (hR : LayRec.Valid inp V sv M W placedOf R)
    (hW : ∀ i, 0 < (V (inp.reader i)).val W.toSet) (i : Fin k) : 0 < R.wA i := by
  rw [hR.wA_eq]; exact hW i

/-- On a fitted incidence, the deficit `α_i - β_l` is the cap minus the fitted score. -/
lemma LayRec.fitted_bounds (hinp : inp.Valid j₀ V) (R : LayRec k)
    (hsv : ∀ a, sv a = inp.mval V a inp.W_slot.toSet) {i l : Fin k}
    (h : IsFittedEdge inp sv i l) :
    LayRec.cap inp R i - (fitC inp sv (inp.cls i)).b * sv i ≤
        LayRec.sc inp R i l + LayRec.dFit inp sv R i l ∧
      LayRec.sc inp R i l + LayRec.dFit inp sv R i l ≤ LayRec.cap inp R i := by
  have hc := cls_titleRow_of_fitted hinp h
  have hs : 0 < sv i := by rw [hsv]; exact hinp.mval_pos i
  have hsvt : sv (titleRow inp l) = sv i := by
    rw [hsv, hsv]
    simp only [EnclosedLevelInput.mval, reader_eq_of_cls hc]
  have hfit := abs_le.mp (fit_bound h)
  set f := fitC inp sv (inp.cls i)
  have hb : f.b = 2 * f.g := rfl
  have hβ : LayRec.β inp sv R l = f.p l * sv i + R.PV (rep inp i) l := by
    unfold LayRec.β
    rw [hc, hsvt, rep_eq_of_cls hc]
  have hA : normTable inp sv i l * sv i = inp.A_mod i l := by
    unfold normTable; field_simp
  have h1 : (f.u i + f.p l - f.g) * sv i ≤ inp.A_mod i l := by
    rw [← hA]; exact mul_le_mul_of_nonneg_right (by linarith [hfit.1]) hs.le
  have h2 : inp.A_mod i l ≤ (f.u i + f.p l + f.g) * sv i := by
    rw [← hA]; exact mul_le_mul_of_nonneg_right (by linarith [hfit.2]) hs.le
  unfold LayRec.dFit LayRec.α
  rw [hβ]
  unfold LayRec.sc
  constructor <;> nlinarith

/-- The value of the debit intervals of a fitted incidence in a measure `v`, when the deficit lies
in `(0, 4 w)`. -/
lemma LayRec.listVal_fitted (hinp : inp.Valid j₀ V) (hR : LayRec.Valid inp V sv M W placedOf R)
    (hW : ∀ i, 0 < (V (inp.reader i)).val W.toSet) {i l : Fin k}
    (h : IsFittedEdge inp sv i l) (hpos : 0 < LayRec.dFit inp sv R i l)
    (hlt : LayRec.dFit inp sv R i l < 4 * R.wA i) (v : CakeValuation) :
    listVal v (wsp W (R.Pr i) (R.Ps l) (slotQuot (R.wA i) (LayRec.α inp sv R i))
        (slotQuot (R.wA i) (LayRec.β inp sv R l))) =
      (((slotQuot (R.wA i) (LayRec.α inp sv R i) - slotQuot (R.wA i) (LayRec.β inp sv R l) : ℤ) :
        ℝ)) * v.val W.toSet + v.val (R.Pr i).toSet - v.val (R.Ps l).toSet := by
  have hw := LayRec.wA_pos hR hW i
  have hc := cls_titleRow_of_fitted hinp h
  obtain ⟨h0, -⟩ := slotQuot_sub_bounds hw hpos hlt
  refine listVal_wsp v (hR.Pr_pre i) (hR.Ps_pre l) (by omega) fun hle => ?_
  have heq : slotQuot (R.wA i) (LayRec.α inp sv R i) - slotQuot (R.wA i) (LayRec.β inp sv R l) = 0 := by
    omega
  have hgt := slotRem_gt_of_slotQuot_sub_eq_zero hpos heq
  have hwt : R.wA (titleRow inp l) = R.wA i := by
    rw [hR.wA_eq, hR.wA_eq, reader_eq_of_cls hc]
  have hvs : (V (inp.reader i)).val (R.Ps l).toSet < (V (inp.reader i)).val (R.Pr i).toSet := by
    rw [hR.Pr_val i, ← reader_eq_of_cls hc, hR.Ps_val l, hwt]
    exact hgt
  exact (hR.Ps_pre l).rightEnd_le_of_val_lt _ (hR.Pr_pre i) hvs

/-- In the true reader of the row, the pieces of a fitted incidence are worth `α_i - β_l`. -/
lemma LayRec.listVal_fitted_self (hinp : inp.Valid j₀ V) (hR : LayRec.Valid inp V sv M W placedOf R)
    (hW : ∀ i, 0 < (V (inp.reader i)).val W.toSet) {i l : Fin k}
    (h : IsFittedEdge inp sv i l) (hpos : 0 < LayRec.dFit inp sv R i l)
    (hlt : LayRec.dFit inp sv R i l < 4 * R.wA i) :
    listVal (V (inp.reader i)) (wsp W (R.Pr i) (R.Ps l) (slotQuot (R.wA i) (LayRec.α inp sv R i))
        (slotQuot (R.wA i) (LayRec.β inp sv R l))) = LayRec.dFit inp sv R i l := by
  have hc := cls_titleRow_of_fitted hinp h
  have hwt : R.wA (titleRow inp l) = R.wA i := by
    rw [hR.wA_eq, hR.wA_eq, reader_eq_of_cls hc]
  rw [LayRec.listVal_fitted hinp hR hW h hpos hlt, ← hR.wA_eq, hR.Pr_val i,
    ← reader_eq_of_cls hc, hR.Ps_val l, hwt]
  have := modeledDeficitVal_exact (R.wA i) (LayRec.α inp sv R i) (LayRec.β inp sv R l)
  unfold modeledDeficitVal at this
  unfold LayRec.dFit
  linarith

/-- The debit intervals of a layout are at most five sub-slots of `W_a`. -/
lemma LayRec.debits_facts (hR : LayRec.Valid inp V sv M W placedOf R)
    (hW : ∀ i, 0 < (V (inp.reader i)).val W.toSet) (i l : Fin k) :
    (LayRec.debits inp sv M W R i l).length ≤ 5 ∧
      ∀ S ∈ LayRec.debits inp sv M W R i l, S.toSet ⊆ W.toSet := by
  classical
  unfold LayRec.debits
  split_ifs with h1 h2 h3 h4
  · simp
  · simp
  · refine ⟨by simp, fun S hS => ?_⟩
    rw [List.mem_replicate] at hS
    rw [hS.2]
  · have hw := LayRec.wA_pos hR hW i
    obtain ⟨-, h4'⟩ := slotQuot_sub_bounds hw (lt_of_not_ge h3) (lt_of_not_ge h4)
    exact ⟨wsp_length_le h4', wsp_sub (hR.Pr_pre i)⟩
  · refine ⟨?_, exactPieces_sub (hR.Pe_pre _) _⟩
    rw [exactPieces_length]
    have : LayRec.qEx inp R i l ≤ 4 := min_le_left _ _
    omega

/-- **Child table.** The child's entry is minus the child reader's value of the debit intervals. -/
lemma LayRec.childA_eq (hinp : inp.Valid j₀ V) (hR : LayRec.Valid inp V sv M W placedOf R)
    (hW : ∀ i, 0 < (V (inp.reader i)).val W.toSet) (i l : Fin k) :
    LayRec.childA inp sv M R i l = -listVal (V (cRd inp i)) (LayRec.debits inp sv M W R i l) := by
  classical
  unfold LayRec.childA LayRec.debits
  split_ifs with h1 h2 h3 h4
  · simp
  · simp
  · rw [listVal_replicate, hR.cW_eq]; push_cast; ring
  · rw [LayRec.listVal_fitted hinp hR hW h2 (lt_of_not_ge h3) (lt_of_not_ge h4), hR.cW_eq,
      hR.cPr_eq, hR.cPs_eq, cRd_eq_of_cls hinp (cls_titleRow_of_fitted hinp h2)]
  · have hex : (i, l) ∈ exactList inp sv M := by
      refine (mem_exactList inp).mpr ⟨?_, ?_, h2⟩
      · by_contra hn; exact h1 (Or.inl hn)
      · intro hn; exact h1 (Or.inr hn)
    rw [listVal_exactPieces, hR.cW_eq, hR.cPe_eq _ hex]

/-- The matched-entry error of a row: its cap minus its matched score. -/
noncomputable def LayRec.mErr (inp : EnclosedLevelInput n K k) (M : Fin k ≃ Fin k) (R : LayRec k)
    (i : Fin k) : ℝ :=
  LayRec.cap inp R i - LayRec.sc inp R i (M i)

/-- **Parent table.** The call's score plus the debit intervals is at most the cap, and when the
entry is not clipped it is at least the cap minus the one-sided error `b`. -/
lemma LayRec.parent_table (hinp : inp.Valid j₀ V) (hR : LayRec.Valid inp V sv M W placedOf R)
    (hW : ∀ i, 0 < (V (inp.reader i)).val W.toSet)
    (hsv : ∀ a, sv a = inp.mval V a inp.W_slot.toSet) {b : ℝ}
    (hb1 : (fitC inp sv (inp.cls i)).b * sv i ≤ b) (hb2 : LayRec.mErr inp M R i ≤ b) (hb0 : 0 ≤ b)
    {l : Fin k} (hil : (i, l) ∈ inp.G.edges) :
    LayRec.sc inp R i l + listVal (V (inp.reader i)) (LayRec.debits inp sv M W R i l) ≤
        LayRec.cap inp R i ∧
      (listVal (V (inp.reader i)) (LayRec.debits inp sv M W R i l) < 4 * (V (inp.reader i)).val W.toSet →
        LayRec.cap inp R i - b ≤
          LayRec.sc inp R i l + listVal (V (inp.reader i)) (LayRec.debits inp sv M W R i l)) := by
  classical
  have hle := LayRec.sc_le_cap inp R hil
  have hw := LayRec.wA_pos hR hW i
  rw [← hR.wA_eq]
  unfold LayRec.debits
  split_ifs with h1 h2 h3 h4
  · rcases h1 with h1 | h1
    · exact absurd hil h1
    · subst h1
      refine ⟨by simpa using hle, fun _ => ?_⟩
      simp only [listVal_nil, add_zero]
      unfold LayRec.mErr at hb2
      linarith
  · obtain ⟨hlo, hhi⟩ := LayRec.fitted_bounds hinp R hsv h2
    have := hb1
    refine ⟨by simpa using hle, fun _ => ?_⟩
    simp only [listVal_nil, add_zero]
    linarith
  · obtain ⟨-, hhi⟩ := LayRec.fitted_bounds hinp R hsv h2
    rw [listVal_replicate, ← hR.wA_eq]
    refine ⟨by push_cast; linarith, fun hlt => ?_⟩
    push_cast at hlt; linarith
  · obtain ⟨hlo, hhi⟩ := LayRec.fitted_bounds hinp R hsv h2
    rw [LayRec.listVal_fitted_self hinp hR hW h2 (lt_of_not_ge h3) (lt_of_not_ge h4)]
    have := hb1
    exact ⟨hhi, fun _ => by linarith⟩
  · have hex : (i, l) ∈ exactList inp sv M := by
      refine (mem_exactList inp).mpr ⟨hil, ?_, h2⟩
      intro hn; exact h1 (Or.inr hn)
    obtain ⟨-, -, hsum, -⟩ := LayRec.tEx_bounds inp R hil hw
    rw [listVal_exactPieces, ← hR.wA_eq, hR.Pe_val _ hex, hsum]
    have hD : LayRec.sc inp R i l + LayRec.dEx inp R i l = LayRec.cap inp R i := by
      unfold LayRec.dEx; ring
    refine ⟨by linarith [min_le_left (LayRec.dEx inp R i l) (4 * R.wA i)], fun hlt => ?_⟩
    have : min (LayRec.dEx inp R i l) (4 * R.wA i) = LayRec.dEx inp R i l := by
      rcases le_total (LayRec.dEx inp R i l) (4 * R.wA i) with h | h
      · exact min_eq_left h
      · rw [min_eq_right h] at hlt; exact absurd hlt (lt_irrefl _)
    rw [this]; linarith

end LayoutFacts


/-! ## Part 7: The state handed to the loop and the audit -/

section Assembly

variable {n K k : ℕ}

/-- A child entrance with a new table and a new deficit bound. -/
def withTable (c : EnclosedLevelInput n K k) (A : Fin k → Fin k → ℝ) (c0 : Fin k → ℝ) :
    EnclosedLevelInput n K k :=
  { c with A_mod := A, c0_bound := c0 }

/-- A child entrance stays valid under a new table whose matched entries are exact favorites. -/
lemma withTable_valid {V : Fin n → CakeValuation} {j₀ : ℕ} {c : EnclosedLevelInput n K k}
    (hc : c.Valid j₀ V) {A : Fin k → Fin k → ℝ} {c0 : Fin k → ℝ}
    (hc0 : ∀ a, 0 ≤ c0 a)
    (hdef : ∀ a b, (a, b) ∈ c.G.edges → A a (c.M₀ a) - A a b ≤ c0 a)
    (hshort : ∀ a, c.G.rowShortfall A c.M₀ a ≤ 0) :
    (withTable c A c0).Valid j₀ V :=
  { hc with
    c0_nonneg := hc0
    c0_deficit := hdef
    entrance_shortfall := fun a => (hshort a).trans (mul_nonneg
      (by unfold tau_0_tol; exact pow_nonneg (inv_nonneg.mpr (by unfold N_prec; positivity)) _)
      (hc.mval_pos a).le) }

/-- What the stock preparation hands to the audit: the kind of stock, its face pairs, its neutral
front packets and its calibration prefix (Sections C.2 and F.4). -/
structure StockRec where
  kind : OracleDenseAuditG3.StockKind
  faces : List (CakeSlot × CakeSlot)
  packets : List CakeSlot
  calibPrefix : Option CakeSlot

/-- The stock lies in the working slot. -/
def StockRec.Valid (W : CakeSlot) (s : StockRec) : Prop :=
  (∀ p ∈ s.faces, p.1.toSet ⊆ W.toSet ∧ p.2.toSet ⊆ W.toSet) ∧
    (∀ I ∈ s.packets, I.toSet ⊆ W.toSet) ∧ (∀ Z ∈ s.calibPrefix, Z.toSet ⊆ W.toSet)

/-- Equal stock carries no foreground. -/
def equalStock : StockRec := ⟨.equal, [], [], none⟩

lemma equalStock_valid (W : CakeSlot) : equalStock.Valid W := by
  refine ⟨fun _ h => ?_, fun _ h => ?_, fun _ h => ?_⟩ <;> simp [equalStock] at h

variable (inp : EnclosedLevelInput n K k)

/-- One-sided compression error `b_i` of row `i` (Appendix D): the fit error of its class plus
the larger of its two matched-entry errors. -/
noncomputable def bErrOf (fs : FullPrelimState n K k) (R : Fin 2 → LayRec k) (i : Fin k) : ℝ :=
  (fitC inp fs.sv (inp.cls i)).b * fs.sv i +
    max (LayRec.mErr inp fs.M (R 0) i) (LayRec.mErr inp fs.M (R 1) i)

/-- The child of layout `a` with the debit table. -/
noncomputable def debitChild (fs : FullPrelimState n K k) (R : Fin 2 → LayRec k) (a : Fin 2) :
    EnclosedLevelInput n K k :=
  withTable (fs.st.layout a).child (LayRec.childA inp fs.sv fs.M (R a))
    (fun i => 5 * (R a).cW i)

/-- **The preliminary state**: the layouts of `fs` with the debit tables as the children's tables,
and the compression errors. -/
noncomputable def mkStockState (fs : FullPrelimState n K k) (R : Fin 2 → LayRec k) :
    DensePrelimState n K k where
  layout := fun a => { fs.st.layout a with child := debitChild inp fs R a }
  anchorHost := fs.st.anchorHost
  bErr := bErrOf inp fs R
  c0 := fs.st.c0

/-- **The audit extension**: debit intervals, common caps, placed readings, entry matchings, the
stock and the anchor. -/
noncomputable def mkExt (fs : FullPrelimState n K k) (R : Fin 2 → LayRec k) (s : StockRec) :
    DenseAuditExtData n K k where
  debits := fun a i l =>
    LayRec.debits inp fs.sv fs.M (fs.st.layout a).child.W_slot (R a) i l
  commonCap := fun a i => LayRec.cap inp (R a) i
  placedVal := fun a i l => (R a).PV (rep inp i) l
  entryMatching := fun _ => fs.M
  stockKind := s.kind
  faces := s.faces
  packets := s.packets
  calibPrefix := s.calibPrefix
  shellCap := fun _ i l => if (i, l) ∈ inp.G.edges then (Fm k / k + δt k) * fs.sv i else fs.sv i
  anchorTitle := fun _ => inp.depot
  K_tax := K_taxS
  shellReader := none

end Assembly

section AssemblyValid

variable {n K k : ℕ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {j₀ : ℕ}
  {fs : FullPrelimState n K k} {R : Fin 2 → LayRec k} {s : StockRec}

/-- What the assembly needs about one layout record. -/
def LaysValid (V : Fin n → CakeValuation) (inp : EnclosedLevelInput n K k)
    (fs : FullPrelimState n K k) (R : Fin 2 → LayRec k) : Prop :=
  ∀ a, LayRec.Valid inp V fs.sv fs.M (fs.st.layout a).child.W_slot (fs.st.layout a).placed (R a)

/-- The concrete facts of the layouts that the abstract `ExtCore` does not record. -/
structure LayoutExtras (V : Fin n → CakeValuation) (inp : EnclosedLevelInput n K k)
    (fs : FullPrelimState n K k) : Prop where
  child_reader : ∀ a i, (fs.st.layout a).child.reader i = cRd inp i
  shell : ∀ a i l, (i, l) ∈ inp.G.edges →
    inp.mval V i ((fs.st.layout a).shellGrants l).toSet ≤ (Fm k / k + δt k) * fs.sv i
  anchor : ∀ a, fs.st.anchorHost ∈ (fs.st.layout a).placed inp.depot

variable (hinp : inp.Valid j₀ V) (h : fs.ExtCore j₀ V inp)
include hinp h

omit hinp in
lemma placed_pw (a : Fin 2) (l : Fin k) :
    ((fs.st.layout a).placed l).Pairwise fun S T => Disjoint S.toSet T.toSet :=
  (h.base_valid.cover a).grants_pw l

lemma Wa_pos (a : Fin 2) (i : Fin k) :
    0 < (V (inp.reader i)).val (fs.st.layout a).child.W_slot.toSet :=
  FullPrelimState.W_pos hinp h a i

/-- The matched-entry error of a layout is at most `10 δ` of the slot. -/
lemma mErr_le (hR : LaysValid V inp fs R) (a : Fin 2) (i : Fin k) :
    LayRec.mErr inp fs.M (R a) i ≤ 10 * δt k * inp.mval V i inp.W_slot.toSet := by
  have hs := hinp.mval_pos i
  have hMi := h.matching i
  unfold LayRec.mErr LayRec.cap
  rw [LayRec.sc_eq hinp (hR a) (placed_pw h a) hMi]
  have hne : (inp.G.neighbors i).Nonempty := ⟨fs.M i, BipOpenGraph.mem_neighbors.mpr hMi⟩
  have hle : inp.G.openRowMax (LayRec.sc inp (R a)) i ≤
      inp.score V (fs.st.layout a).placed i (fs.M i) + 10 * δt k * inp.mval V i inp.W_slot.toSet := by
    refine BipOpenGraph.openRowMax_le_of_forall hne fun l hl => ?_
    rw [LayRec.sc_eq hinp (hR a) (placed_pw h a) hl]
    have := score_sub_le_of_transfer hs (h.score_transfer a i) h.supp h.matching hl
    linarith
  linarith

omit hinp in
lemma mErr_nonneg (R : Fin 2 → LayRec k) (a : Fin 2) (i : Fin k) :
    0 ≤ LayRec.mErr inp fs.M (R a) i := by
  unfold LayRec.mErr
  linarith [LayRec.sc_le_cap inp (R a) (h.matching i)]

lemma bErrOf_nonneg (R : Fin 2 → LayRec k) (i : Fin k) : 0 ≤ bErrOf inp fs R i := by
  unfold bErrOf
  have h1 := (fitC inp fs.sv (inp.cls i)).b_nonneg
  have h2 : 0 ≤ fs.sv i := by rw [h.sv_eq]; exact (hinp.mval_pos i).le
  have h3 := mErr_nonneg h R 0 i
  have h4 := le_max_left (LayRec.mErr inp fs.M (R 0) i) (LayRec.mErr inp fs.M (R 1) i)
  nlinarith

omit h in
/-- `10 δ ≤ F / (400 k)`. -/
lemma ten_δt_le_cap : 10 * δt k ≤ Fm k / (400 * k) := by
  have hk1 : 1 ≤ k := by have := hinp.two_le_k; omega
  have h5 := δt_le_pow hk1 (m := 5) (by norm_num)
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk1
  have hk1' : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  have hx := inv_N_pos hk1
  have hN : (N_prec k)⁻¹ ^ 5 = Fm k * ((N_prec k)⁻¹ ^ 2) := by unfold Fm; ring
  have hN2 : (N_prec k)⁻¹ ^ 2 ≤ 1 / (4000 * k) := by
    have hNi : (N_prec k)⁻¹ = 1 / (1000 * k) := by unfold N_prec; rw [one_div]
    rw [hNi, div_pow, one_pow, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hF := (Fm_pos hk1).le
  have h6 : (N_prec k)⁻¹ ^ 5 ≤ Fm k * (1 / (4000 * k)) := by
    rw [hN]; exact mul_le_mul_of_nonneg_left hN2 hF
  have h7 := h5.trans h6
  rw [le_div_iff₀ (by positivity)]
  calc 10 * δt k * (400 * k) = δt k * (4000 * k) := by ring
    _ ≤ Fm k * (1 / (4000 * k)) * (4000 * k) := mul_le_mul_of_nonneg_right h7 (by positivity)
    _ = Fm k := by field_simp

/-- **The assembled state and extension are valid.** -/
theorem assembly_valid (hfit : FitOK inp fs.sv) (hR : LaysValid V inp fs R)
    (hx : LayoutExtras V inp fs) (hs : s.Valid inp.W_slot) :
    (mkStockState inp fs R).Valid j₀ V inp ∧
      DenseAuditExtValid j₀ V inp (mkStockState inp fs R) (mkExt inp fs R s) := by
  have hk1 : 1 ≤ k := by have := hinp.two_le_k; omega
  have hbase := h.base_valid
  have hW : ∀ a i, 0 < (V (inp.reader i)).val (fs.st.layout a).child.W_slot.toSet :=
    Wa_pos hinp h
  -- The children with the debit tables are valid.
  have hchild : ∀ a, (debitChild inp fs R a).Valid j₀ V := by
    intro a
    have hcv := hbase.child_valid a
    have hG : (fs.st.layout a).child.G = inp.G := (hbase.child_frame a).2.2.2
    have hM0 : (fs.st.layout a).child.M₀ = fs.M := h.child_M a
    refine withTable_valid hcv (fun i => by
      rw [(hR a).cW_eq]; exact mul_nonneg (by norm_num) ((V _).val_nonneg _)) ?_ ?_
    · intro i b hib
      rw [hG] at hib
      rw [hM0]
      have hzero : LayRec.childA inp fs.sv fs.M (R a) i (fs.M i) = 0 := by
        unfold LayRec.childA; simp
      rw [hzero, LayRec.childA_eq hinp (hR a) (hW a) i b, zero_sub, neg_neg, (hR a).cW_eq]
      obtain ⟨hlen, hsub⟩ := LayRec.debits_facts (hR a) (hW a) i b
      have h1 := listVal_le_length_mul (V (cRd inp i)) _ hsub
      have h2 : (((LayRec.debits inp fs.sv fs.M (fs.st.layout a).child.W_slot (R a) i b).length :
          ℕ) : ℝ) ≤ 5 := by exact_mod_cast hlen
      have h3 := (V (cRd inp i)).val_nonneg (fs.st.layout a).child.W_slot.toSet
      nlinarith
    · intro i
      rw [hG, hM0]
      have hne : (inp.G.neighbors i).Nonempty :=
        ⟨fs.M i, BipOpenGraph.mem_neighbors.mpr (h.matching i)⟩
      refine BipOpenGraph.rowShortfall_le_of_forall hne fun l _ => ?_
      have hzero : LayRec.childA inp fs.sv fs.M (R a) i (fs.M i) = 0 := by
        unfold LayRec.childA; simp
      rw [hzero, sub_zero, LayRec.childA_eq hinp (hR a) (hW a) i l]
      exact neg_nonpos.mpr (listVal_nonneg _ _)
  -- The scores and the bounds of the compression error.
  have hsc : ∀ a i l, (i, l) ∈ inp.G.edges →
      inp.A_mod i l + (R a).PV (rep inp i) l = LayRec.sc inp (R a) i l := fun _ _ _ _ => rfl
  have hbmax : ∀ a i, LayRec.mErr inp fs.M (R a) i ≤
      max (LayRec.mErr inp fs.M (R 0) i) (LayRec.mErr inp fs.M (R 1) i) := by
    intro a i
    fin_cases a
    · exact le_max_left _ _
    · exact le_max_right _ _
  have hb_ge_fit : ∀ i, (fitC inp fs.sv (inp.cls i)).b * fs.sv i ≤ bErrOf inp fs R i := by
    intro i
    unfold bErrOf
    linarith [le_max_left (LayRec.mErr inp fs.M (R 0) i) (LayRec.mErr inp fs.M (R 1) i),
      mErr_nonneg h R 0 i]
  have hb_ge_m : ∀ a i, LayRec.mErr inp fs.M (R a) i ≤ bErrOf inp fs R i := by
    intro a i
    unfold bErrOf
    have h1 := (fitC inp fs.sv (inp.cls i)).b_nonneg
    have h2 : 0 ≤ fs.sv i := by rw [h.sv_eq]; exact (hinp.mval_pos i).le
    have := hbmax a i
    nlinarith
  refine ⟨?_, ?_⟩
  · exact
    { dense_level := hbase.dense_level
      child_j := hbase.child_j
      child_frame := hbase.child_frame
      child_valid := hchild
      child_reps := hbase.child_reps
      cover := hbase.cover
      slots_disjoint := hbase.slots_disjoint
      other_whole := hbase.other_whole
      shell_placed := hbase.shell_placed
      anchor_whole := hbase.anchor_whole
      bErr_nonneg := bErrOf_nonneg hinp h R
      reserve_le_c0 := hbase.reserve_le_c0 }
  · exact
    { entry_account := fun a => FullPrelimState.entry_valid hinp h a
      entry_shortfall := fun a i => by
        have h1 := FullPrelimState.entry_shortfall hinp h a i
        have h2 : 0 ≤ a_tol TK.A_trial k inp.j / k *
            (fs.entryAccount a inp.G).effVal V inp i := by
          rw [FullPrelimState.entry_effVal h]
          have := (a_tol_div_ge_of_valid hinp)
          have h0 := (inv_N_pow_pos hk1 22).le
          exact mul_nonneg (h0.trans this) ((V (inp.reader i)).val_nonneg _)
        show inp.G.rowShortfall ((fs.entryAccount a inp.G).effScore V inp) fs.M i ≤
          a_tol TK.A_trial k inp.j / k / 4 * (fs.entryAccount a inp.G).effVal V inp i
        nlinarith
      debits_len := fun a i l => (LayRec.debits_facts (hR a) (hW a) i l).1
      debits_sub := fun a i l => (LayRec.debits_facts (hR a) (hW a) i l).2
      child_table := fun a i l _ => by
        show LayRec.childA inp fs.sv fs.M (R a) i l = _
        rw [LayRec.childA_eq hinp (hR a) (hW a) i l]
        show _ = -listVal (V ((fs.st.layout a).child.reader i)) _
        rw [hx.child_reader]
        rfl
      parent_table_le := fun a i l hil => by
        show inp.A_mod i l + (R a).PV (rep inp i) l ≤ LayRec.cap inp (R a) i -
          listVal (V (inp.reader i))
            (LayRec.debits inp fs.sv fs.M (fs.st.layout a).child.W_slot (R a) i l)
        rw [hsc a i l hil]
        have := (LayRec.parent_table hinp (hR a) (hW a) h.sv_eq (hb_ge_fit i) (hb_ge_m a i)
          (bErrOf_nonneg hinp h R i) hil).1
        linarith
      parent_table_ge := fun a i l hil hlt => by
        show LayRec.cap inp (R a) i - listVal (V (inp.reader i))
            (LayRec.debits inp fs.sv fs.M (fs.st.layout a).child.W_slot (R a) i l) -
          bErrOf inp fs R i ≤ inp.A_mod i l + (R a).PV (rep inp i) l
        rw [hsc a i l hil]
        have := (LayRec.parent_table hinp (hR a) (hW a) h.sv_eq (hb_ge_fit i) (hb_ge_m a i)
          (bErrOf_nonneg hinp h R i) hil).2 hlt
        linarith
      K_tax_ge_one := by show (1 : ℝ) ≤ K_taxS; unfold K_taxS; norm_num
      bErr_le := fun i => by
        show K_taxS * bErrOf inp fs R i ≤ F_slot k / (200 * k) * inp.mval V i inp.W_slot.toSet
        have hfi := hfit (inp.cls i)
        have hsv := h.sv_eq i
        have hs := hinp.mval_pos i
        have hm : max (LayRec.mErr inp fs.M (R 0) i) (LayRec.mErr inp fs.M (R 1) i) ≤
            10 * δt k * inp.mval V i inp.W_slot.toSet :=
          max_le (mErr_le hinp h hR 0 i) (mErr_le hinp h hR 1 i)
        have hten := ten_δt_le_cap hinp
        have hFs : F_slot k = Fm k := rfl
        unfold bErrOf K_taxS δcap at *
        rw [hsv, hFs, one_mul]
        have hk0 : (0 : ℝ) < k := by exact_mod_cast hk1
        have h400 : Fm k / (400 * k) + Fm k / (400 * k) = Fm k / (200 * k) := by
          field_simp; ring
        have hb1 : (fitC inp fs.sv (inp.cls i)).b * inp.mval V i inp.W_slot.toSet ≤
            Fm k / (400 * k) * inp.mval V i inp.W_slot.toSet :=
          mul_le_mul_of_nonneg_right hfi hs.le
        have hb2 : 10 * δt k * inp.mval V i inp.W_slot.toSet ≤
            Fm k / (400 * k) * inp.mval V i inp.W_slot.toSet :=
          mul_le_mul_of_nonneg_right hten hs.le
        nlinarith
      placedVal_eq := fun a i l hil => by
        show (R a).PV (rep inp i) l = _
        rw [(hR a).PV_eq l _ (rep_mem_readerReps inp hil), reader_rep hinp]
        show listVal (V (inp.reader i)) ((fs.st.layout a).placed l) =
          (V (inp.reader i)).val (TK.slotListSet ((fs.st.layout a).placed l))
        rw [val_slotListSet_of_pw _ (placed_pw h a l)]
        rfl
      slot_share := fun a i => by
        show F_slot k / 2 * _ ≤ inp.mval V i (fs.st.layout a).child.W_slot.toSet
        have hw := (abs_le.mp (h.W_frac a i)).1
        have hs := hinp.mval_pos i
        have hδ := thousand_δt_le_Fm hk1
        have hδ0 := (δt_pos hk1).le
        have h1 : F_slot k / 2 ≤ inp.mval V i (fs.st.layout a).child.W_slot.toSet /
            inp.mval V i inp.W_slot.toSet := by
          show Fm k / 2 ≤ _; linarith
        rwa [le_div_iff₀ hs] at h1
      shell_le_cap := fun a i l => by
        show _ ≤ if (i, l) ∈ inp.G.edges then (Fm k / k + δt k) * fs.sv i else fs.sv i
        split_ifs with hil
        · exact hx.shell a i l hil
        · rw [h.sv_eq]
          have hsub : ((fs.st.layout a).shellGrants l).toSet ⊆ inp.W_slot.toSet :=
            ((hbase.cover a).grant_subset l).trans' (subset_slotListSet (hbase.shell_placed a l))
          exact (V (inp.reader i)).val_mono hsub
      anchor_placed := fun a => hx.anchor a
      anchor_value := fun i => by
        show F_slot k / 2 * _ ≤ inp.mval V i fs.st.anchorHost.toSet
        have hw := (abs_le.mp (h.anchor_frac i)).1
        have hs := hinp.mval_pos i
        have hδ := thousand_δt_le_Fm hk1
        have hδ0 := (δt_pos hk1).le
        have h1 : F_slot k / 2 ≤ inp.mval V i fs.st.anchorHost.toSet /
            inp.mval V i inp.W_slot.toSet := by
          show Fm k / 2 ≤ _; linarith
        rwa [le_div_iff₀ hs] at h1
      faces_sub := hs.1
      packets_sub := hs.2.1
      calib_sub := hs.2.2 }

end AssemblyValid


/-! ## Part 8: The private-price exit of Section D.2 -/

section Embed

variable {K u : ℕ} {inPB inPT : Fin u ↪ Fin K}

lemma readers_embed (G : BipOpenGraph (Fin u) (Fin u)) (l : Fin u) :
    (embedToPhase inPB inPT G).readers (inPT l) = (G.readers l).map inPB := by
  ext x
  rw [BipOpenGraph.mem_readers, Finset.mem_map]
  constructor
  · intro hx
    obtain ⟨⟨a, b⟩, hab, heq⟩ := Finset.mem_map.mp hx
    have h1 : inPB a = x := congrArg Prod.fst heq
    have h2 : inPT b = inPT l := congrArg Prod.snd heq
    rw [inPT.injective h2] at hab
    exact ⟨a, BipOpenGraph.mem_readers.mpr hab, h1⟩
  · rintro ⟨a, ha, rfl⟩
    exact Finset.mem_map.mpr ⟨(a, l), BipOpenGraph.mem_readers.mp ha, rfl⟩

lemma titleDeg_embed (G : BipOpenGraph (Fin u) (Fin u)) (l : Fin u) :
    (embedToPhase inPB inPT G).titleDeg (inPT l) = G.titleDeg l := by
  unfold BipOpenGraph.titleDeg
  rw [readers_embed, Finset.card_map]

/-- A batch of deleted incidences of reciprocal-degree weight at least `1/8`, all at titles of
degree at least the cutoff of level `j`, is a private-price event (Section 3.5). -/
lemma privatePrice_event {c_ord c_sp : ℝ} {G G' : BipOpenGraph (Fin u) (Fin u)} {j : ℕ}
    {E : Finset (Fin u × Fin u)} (hj1 : 1 ≤ j) (hjH : j ≤ GlobalComplexity.levelsH K + 1)
    (hE : E ⊆ G.edges) (hE' : ∀ e ∈ E, e ∉ G'.edges)
    (hheavy : ∀ e ∈ E, levelCutoff K j ≤ G.titleDeg e.2)
    (hwt : (1 : ℝ) / 8 ≤ ∑ e ∈ E, G.edgeWeight e) :
    PhaseLeafEvent c_ord c_sp inPB inPT G G' j := by
  refine .privatePrice (E.map (Function.Embedding.prodMap inPB inPT)) hj1 hjH ?_ ?_ ?_
  · intro x hx
    obtain ⟨e, he, rfl⟩ := Finset.mem_map.mp hx
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_map_of_mem _ (hE he), fun hx' => ?_⟩
    obtain ⟨e', he', heq⟩ := Finset.mem_map.mp hx'
    rw [(Function.Embedding.prodMap inPB inPT).injective heq] at he'
    exact hE' e he he'
  · intro x hx
    obtain ⟨e, he, rfl⟩ := Finset.mem_map.mp hx
    show levelCutoff K j ≤ (embedToPhase inPB inPT G).titleDeg (inPT e.2)
    rw [titleDeg_embed]
    exact hheavy e he
  · rw [Finset.sum_map]
    refine hwt.trans (le_of_eq (Finset.sum_congr rfl fun e _ => ?_))
    show G.edgeWeight e = (embedToPhase inPB inPT G).edgeWeight (inPB e.1, inPT e.2)
    unfold BipOpenGraph.edgeWeight
    rw [titleDeg_embed]

end Embed

section PayConstants

variable {k : ℕ}

/-- Reference fraction of the tail of a private-price payment. -/
noncomputable def bT (k : ℕ) : ℝ := δcap k / (40 * k)

lemma δcap_pos (hk : 1 ≤ k) : 0 < δcap k := by
  unfold δcap
  have := Fm_pos hk
  have : (0 : ℝ) < k := by exact_mod_cast hk
  positivity

lemma bT_pos (hk : 1 ≤ k) : 0 < bT k := by
  unfold bT
  have := δcap_pos hk
  have : (0 : ℝ) < k := by exact_mod_cast hk
  positivity

/-- `δ` against the payment scales: `N^{-5} = F / (10^6 k^2)`. -/
lemma δt_le_Fm_div (hk : 1 ≤ k) : δt k ≤ Fm k / (10 ^ 6 * (k : ℝ) ^ 2) := by
  have h5 := δt_le_pow hk (m := 5) (by norm_num)
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hN : (N_prec k)⁻¹ ^ 5 = Fm k / (10 ^ 6 * (k : ℝ) ^ 2) := by
    unfold Fm N_prec
    field_simp
    ring
  linarith

lemma bT_eq (hk : 1 ≤ k) : bT k = Fm k / (16000 * (k : ℝ) ^ 2) := by
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  unfold bT δcap
  field_simp
  ring

lemma δt_lt_bT (hk : 1 ≤ k) : 2 * δt k ≤ bT k := by
  have h := δt_le_Fm_div hk
  rw [bT_eq hk]
  have hF := Fm_pos hk
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have h2 : Fm k / (10 ^ 6 * (k : ℝ) ^ 2) * 2 ≤ Fm k / (16000 * (k : ℝ) ^ 2) := by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [pow_pos hk0 2]
  linarith

/-- The witness margin of a payment: `13 (b + δ) + 2 δ ≤ δ_cap / k`. -/
lemma pay_guard (hk : 1 ≤ k) : 13 * (bT k + δt k) + 2 * δt k ≤ δcap k / k := by
  have h := δt_le_Fm_div hk
  have hF := Fm_pos hk
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hc : δcap k / k = Fm k / (400 * (k : ℝ) ^ 2) := by
    unfold δcap; field_simp
  rw [hc, bT_eq hk]
  have e1 : Fm k / (16000 * (k : ℝ) ^ 2) = Fm k / (400 * (k : ℝ) ^ 2) / 40 := by
    field_simp; ring
  have e2 : Fm k / (10 ^ 6 * (k : ℝ) ^ 2) = Fm k / (400 * (k : ℝ) ^ 2) / 2500 := by
    field_simp; ring
  rw [e1]
  rw [e2] at h
  have hX : 0 < Fm k / (400 * (k : ℝ) ^ 2) := by positivity
  linarith

/-- The shortfall of a payment: `2 δ ≤ u_j (b - δ)`. -/
lemma pay_short (hk : 1 ≤ k) {K j : ℕ} (hj : j ≤ H_levels K + 1) :
    2 * δt k ≤ u_cont_tol TK.T_trial K k j * (bT k - δt k) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hx := inv_N_pos hk
  have hx1 := inv_N_le hk
  set x := (N_prec k)⁻¹ with hxdef
  have hNi : x = 1 / (1000 * k) := by rw [hxdef]; unfold N_prec; rw [one_div]
  have hu : x ^ 35 / (100 * k) ≤ u_cont_tol TK.T_trial K k j := by
    unfold u_cont_tol eps_g_tol tau_0_tol TK.T_trial
    have h1 : (1 : ℝ) ≤ ((H_levels K + 2 - j : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 1 ≤ H_levels K + 2 - j)
    have h0 : 0 ≤ x ^ 35 / (100 * k) := by positivity
    rw [← hxdef]
    nlinarith
  have hb : bT k - δt k ≥ bT k / 2 := by linarith [δt_lt_bT hk]
  have hbx : x ^ 5 ≤ bT k / 2 := by
    rw [bT_eq hk]
    have hx5 : x ^ 5 = x ^ 3 * x ^ 2 := by ring
    have hx2 : x ^ 2 ≤ 1 / (32000 * (k : ℝ) ^ 2) := by
      rw [hNi, div_pow, one_pow, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [pow_pos hk0 2]
    have hFx : Fm k = x ^ 3 := rfl
    rw [hx5, hFx]
    have h3 : 0 < x ^ 3 := by positivity
    calc x ^ 3 * x ^ 2 ≤ x ^ 3 * (1 / (32000 * (k : ℝ) ^ 2)) :=
          mul_le_mul_of_nonneg_left hx2 h3.le
      _ = x ^ 3 / (16000 * (k : ℝ) ^ 2) / 2 := by field_simp; ring
  have hk100 : x ^ 35 / (100 * k) ≥ x ^ 36 := by
    rw [ge_iff_le, le_div_iff₀ (by positivity)]
    have : x * (100 * k) ≤ 1 := by rw [hNi]; field_simp; norm_num
    have h35 : 0 < x ^ 35 := by positivity
    calc x ^ 36 * (100 * k) = x ^ 35 * (x * (100 * k)) := by ring
      _ ≤ x ^ 35 * 1 := mul_le_mul_of_nonneg_left this h35.le
      _ = x ^ 35 := by ring
  have hδ := δt_le_pow hk (m := 42) (by norm_num)
  rw [← hxdef] at hδ
  have hx42 : 2 * x ^ 42 ≤ x ^ 36 * x ^ 5 := by
    have hx41 : x ^ 36 * x ^ 5 = x ^ 41 := by ring
    rw [hx41]
    have : x ^ 42 = x ^ 41 * x := by ring
    rw [this]
    have h41 : 0 < x ^ 41 := by positivity
    nlinarith
  have hu0 : 0 ≤ x ^ 36 := by positivity
  have hb0 : 0 ≤ x ^ 5 := by positivity
  calc 2 * δt k ≤ 2 * x ^ 42 := by linarith
    _ ≤ x ^ 36 * x ^ 5 := hx42
    _ ≤ u_cont_tol TK.T_trial K k j * (bT k - δt k) := by
        apply mul_le_mul (by linarith) (by linarith) hb0 (by linarith)

end PayConstants

section PrivatePrice

variable {n K k : ℕ} (inp : EnclosedLevelInput n K k)

/-- The supporting subsidy of the optimal matching of the normalized entrance table. -/
noncomputable def qStar (sv : Fin k → ℝ) : Fin k → ℝ :=
  inp.G.minSubsidy (normTable inp sv) (optMatch inp (normTable inp sv))

/-- A heavy private batch of one class, of reciprocal-degree weight above `1/8`, whose supporting
slack is at least the cap (Lemma D.1). -/
def IsPayBatch (sv : Fin k → ℝ) (E : Finset (Fin k × Fin k)) : Prop :=
  (∃ c, E ⊆ inp.G.heavyPrivateEdges (clsSet inp c) (dLev inp)) ∧
    (1 : ℝ) / 8 < ∑ e ∈ E, inp.G.edgeWeight e ∧
    ∀ e ∈ E, δcap k ≤ BipOpenGraph.supportSlack (normTable inp sv)
      (optMatch inp (normTable inp sv)) (qStar inp sv) e.1 e.2

open Classical in
/-- The batch that the private-price exit pays. -/
noncomputable def payBatch (sv : Fin k → ℝ) : Finset (Fin k × Fin k) :=
  if h : ∃ E, IsPayBatch inp sv E then h.choose else ∅

/-- Subsidies of the payment: the raised table of the batch (Section A.1). -/
noncomputable def pPay (sv : Fin k → ℝ) : Fin k → ℝ :=
  inp.G.minSubsidy (BipOpenGraph.raisedTable (normTable inp sv) (payBatch inp sv) (δcap k))
    (optMatch inp (normTable inp sv))

/-- Reference fraction of the grant of title `l`. -/
noncomputable def fT (sv : Fin k → ℝ) (l : Fin k) : ℝ :=
  pPay inp sv l + (1 - bT k - ∑ l', pPay inp sv l') / k

/-- Reference fractions of the `k` grants and the tail. -/
noncomputable def payFrac (sv : Fin k → ℝ) (t : Fin (k + 1)) : ℝ :=
  if h : t.val < k then fT inp sv ⟨t.val, h⟩ else bT k

/-- Tests of the payment: every row tests the tail, and the audience of each title tests its
grant. -/
noncomputable def payTests (pcs : Fin (k + 1) → CakeSlot) (sv : Fin k → ℝ) : List (Test k) :=
  (List.finRange k).map (fun r => ⟨r, pcs (Fin.last k), bT k⟩) ++
    (List.finRange k).flatMap fun l =>
      (readerReps inp l).toList.map fun r => ⟨r, pcs (Fin.castSucc l), fT inp sv l⟩

/-- The graph after the payment: the batch is deleted. -/
noncomputable def payGraph (sv : Fin k → ℝ) : BipOpenGraph (Fin k) (Fin k) := ⟨inp.G.edges \ payBatch inp sv⟩

/-- **The private-price exit** (Section D.2): the reference buyer cuts the working slot into a
grant per title, shifted by the subsidies of the raised table, and a tail. The audiences test the
pieces, and the batch is deleted. -/
noncomputable def payTree (sv : Fin k → ℝ) : RWTree n (EnclosedLevelOutcome k) :=
  (TK.cutConsecutiveSubslots (refBuyer inp) (k + 1) (Nat.succ_le_succ (Nat.zero_le k))
      inp.W_slot (fun t => payFrac inp sv t * inp.vW)).bind fun pcs =>
    (runTests inp (payTests inp pcs sv)).bind fun res =>
      match res with
      | some t => .pure (.discrepancy t.slot t.row inp.r_ref)
      | none =>
          (readGrid inp.reader (fun l => [pcs (Fin.castSucc l)]) (auditPairs inp)).map fun tbl =>
            .continued (fun l => [pcs (Fin.castSucc l)]) (pcs (Fin.last k)) (payGraph inp sv)
              (optMatch inp (normTable inp sv))
              (fun a b => inp.A_mod a b + tbl (rep inp a) b)

end PrivatePrice


section PaySpec

variable {n K k : ℕ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {j₀ : ℕ}

/-- **Lemma D.1.** If some class does not fit within the cap, the payable batch exists. -/
lemma payBatch_spec (hinp : inp.Valid j₀ V) {sv : Fin k → ℝ} (hfit : ¬ FitOK inp sv) :
    IsPayBatch inp sv (payBatch inp sv) := by
  classical
  have hk1 : 1 ≤ k := by have := hinp.two_le_k; omega
  unfold FitOK at hfit
  push Not at hfit
  obtain ⟨c, hc⟩ := hfit
  set A := normTable inp sv
  have hMne := perfectMatchings_nonempty hinp
  obtain ⟨hMmem, hopt⟩ := optMatch_spec hinp A
  have hsupp : inp.G.IsSupportingSubsidy A (optMatch inp A) (qStar inp sv) :=
    inp.G.isSupportingSubsidy_minSubsidy hMne A hMmem hopt
  have hb : 0 < (fitC inp sv c).b := lt_of_le_of_lt (δcap_pos hk1).le hc
  obtain ⟨E, hsub, -, hwt, hslack, -, -⟩ := (fitC inp sv c).exists_payable_subset hb
    (A_true := A) (r := fun _ => 0) (c := fun _ => 0) (by intro e _; simp only [add_zero]; rfl)
    hMmem hsupp
  have hex : ∃ E, IsPayBatch inp sv E :=
    ⟨E, ⟨c, hsub.trans ((fitC inp sv c).payableEdges_subset _ _ _)⟩, hwt,
      fun e he => hc.le.trans (hslack e he)⟩
  unfold payBatch
  rw [dite_eq_left hex]
  exact hex.choose_spec

/-- What the payment subsidies give. -/
lemma pay_facts (hinp : inp.Valid j₀ V) {sv : Fin k → ℝ}
    (hsv : ∀ a, sv a = inp.mval V a inp.W_slot.toSet) (hfit : ¬ FitOK inp sv) :
    inp.G.IsPerfectMatching (optMatch inp (normTable inp sv)) ∧
      inp.G.IsSupportingSubsidy (normTable inp sv) (optMatch inp (normTable inp sv))
        (pPay inp sv) ∧
      (∀ e ∈ payBatch inp sv, δcap k / k ≤ BipOpenGraph.supportSlack (normTable inp sv)
        (optMatch inp (normTable inp sv)) (pPay inp sv) e.1 e.2) ∧
      ∑ l, pPay inp sv l ≤ 1 / 10 ^ 7 ∧
      payBatch inp sv ⊆ inp.G.edges ∧ (payBatch inp sv).Nonempty ∧
      (∀ e ∈ payBatch inp sv, dLev inp ≤ inp.G.titleDeg e.2) ∧
      (1 : ℝ) / 8 ≤ ∑ e ∈ payBatch inp sv, inp.G.edgeWeight e := by
  classical
  have hk1 : 1 ≤ k := by have := hinp.two_le_k; omega
  have : Nonempty (Fin k) := ⟨⟨0, by omega⟩⟩
  have hcard : (Fintype.card (Fin k) : ℝ) = k := by rw [Fintype.card_fin]
  obtain ⟨⟨c, hEsub⟩, hwt, hslack⟩ := payBatch_spec hinp hfit
  set A := normTable inp sv
  set E := payBatch inp sv
  have hMne := perfectMatchings_nonempty hinp
  obtain ⟨hMmem, hopt⟩ := optMatch_spec hinp A
  have hsupp : inp.G.IsSupportingSubsidy A (optMatch inp A) (qStar inp sv) :=
    inp.G.isSupportingSubsidy_minSubsidy hMne A hMmem hopt
  have hEG : E ⊆ inp.G.edges := fun e he =>
    (BipOpenGraph.mem_heavyPrivateEdges.mp (hEsub he)).1
  have hloss : ∀ i l, (i, l) ∈ E → inp.G.HasForcingLossAtLeast hMne A (δcap k) i l :=
    fun i l hil => BipOpenGraph.hasForcingLossAtLeast_mono (hslack (i, l) hil)
      (inp.G.hasForcingLossAtLeast_supportSlack hMne hMmem hsupp i l)
  have hδ := δcap_pos hk1
  refine ⟨BipOpenGraph.mem_perfectMatchings.mp hMmem, ?_, ?_, ?_, hEG, ?_, ?_, hwt.le⟩
  · exact BipOpenGraph.isSupportingSubsidy_raisedTable_minSubsidy hMne A hMmem hopt hδ hloss
  · intro e he
    have h := BipOpenGraph.supportSlack_raisedTable_minSubsidy hMne A hMmem hopt hδ hEG hloss
      (i := e.1) (l := e.2) he
    rw [hcard] at h
    exact h
  · have h := BipOpenGraph.sum_raisedTable_minSubsidy_le_sq hMne A
      (BipOpenGraph.mem_perfectMatchings.mpr hinp.matching) hMmem hopt
      (rowShortfall_normTable_le hinp hsv) hδ hloss
    rw [hcard] at h
    refine h.trans ?_
    have h1 := cube_mul_tau_0_le hk1
    have hk1' : (1 : ℝ) ≤ k := by exact_mod_cast hk1
    have hk0 : (0 : ℝ) < k := by exact_mod_cast hk1
    have hτ : 0 ≤ tau_0_tol TK.T_trial k := by
      unfold tau_0_tol; exact (inv_N_pow_pos hk1 _).le
    have hsq : (k : ℝ) ^ 2 * tau_0_tol TK.T_trial k ≤ (k : ℝ) ^ 3 * tau_0_tol TK.T_trial k :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hk1' (by norm_num)) hτ
    have hcap : (k : ℝ) ^ 2 * (δcap k / k) = Fm k / 400 := by
      unfold δcap; field_simp
    have hkF := k_mul_Fm_le hk1
    rw [mul_add, hcap]
    nlinarith
  · by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    rw [hne, Finset.sum_empty] at hwt
    norm_num at hwt
  · intro e he
    exact (BipOpenGraph.mem_heavyPrivateEdges.mp (hEsub he)).2.2.2

lemma fT_nonneg (hinp : inp.Valid j₀ V) {sv : Fin k → ℝ}
    (hsv : ∀ a, sv a = inp.mval V a inp.W_slot.toSet) (hfit : ¬ FitOK inp sv) (l : Fin k) :
    0 ≤ fT inp sv l := by
  have hk1 : 1 ≤ k := by have := hinp.two_le_k; omega
  obtain ⟨-, hsupp, -, hsum, -⟩ := pay_facts hinp hsv hfit
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk1
  have hb : bT k ≤ 1 / 10 := by
    rw [bT_eq hk1]
    have := Fm_le hk1
    have hk1' : (1 : ℝ) ≤ k := by exact_mod_cast hk1
    rw [div_le_iff₀ (by positivity)]
    nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) hk1' 2]
  unfold fT
  have := hsupp.1 l
  have : 0 ≤ (1 - bT k - ∑ l', pPay inp sv l') / k := div_nonneg (by linarith) hk0.le
  linarith

lemma sum_payFrac (hk : 1 ≤ k) (sv : Fin k → ℝ) : ∑ t, payFrac inp sv t = 1 := by
  rw [Fin.sum_univ_castSucc]
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h1 : ∀ l : Fin k, payFrac inp sv (Fin.castSucc l) = fT inp sv l := by
    intro l
    unfold payFrac
    rw [dite_eq_left (by simp)]
    rfl
  have h2 : payFrac inp sv (Fin.last k) = bT k := by
    unfold payFrac
    rw [dite_eq_right (by simp)]
  simp only [h1, h2, fT, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  field_simp
  ring

lemma payFrac_castSucc (sv : Fin k → ℝ) (l : Fin k) :
    payFrac inp sv (Fin.castSucc l) = fT inp sv l := by
  unfold payFrac; rw [dite_eq_left (by simp)]; rfl

lemma payFrac_last (sv : Fin k → ℝ) : payFrac inp sv (Fin.last k) = bT k := by
  unfold payFrac; rw [dite_eq_right (by simp)]

lemma mem_payTests_tail (pcs : Fin (k + 1) → CakeSlot) (sv : Fin k → ℝ) (r : Fin k) :
    (⟨r, pcs (Fin.last k), bT k⟩ : Test k) ∈ payTests inp pcs sv :=
  List.mem_append_left _ (List.mem_map.mpr ⟨r, List.mem_finRange r, rfl⟩)

lemma mem_payTests_grant (pcs : Fin (k + 1) → CakeSlot) (sv : Fin k → ℝ) {a l : Fin k}
    (hal : (a, l) ∈ inp.G.edges) :
    (⟨inp.clsRep (inp.cls a), pcs (Fin.castSucc l), fT inp sv l⟩ : Test k) ∈
      payTests inp pcs sv := by
  classical
  refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨l, List.mem_finRange l, ?_⟩)
  refine List.mem_map.mpr ⟨inp.clsRep (inp.cls a), ?_, rfl⟩
  rw [Finset.mem_toList]
  exact rep_mem_readerReps inp hal

lemma payTests_ok (pcs : Fin (k + 1) → CakeSlot) (sv : Fin k → ℝ)
    (hsub : ∀ t, (pcs t).toSet ⊆ inp.W_slot.toSet)
    (hval : ∀ t, (V (refBuyer inp)).val (pcs t).toSet = payFrac inp sv t * inp.vW)
    {t : Test k} (ht : t ∈ payTests inp pcs sv) :
    t.slot.toSet ⊆ inp.W_slot.toSet ∧ (V (refBuyer inp)).val t.slot.toSet = t.frac * inp.vW := by
  classical
  rcases List.mem_append.mp ht with h | h
  · obtain ⟨r, -, rfl⟩ := List.mem_map.mp h
    exact ⟨hsub _, by rw [hval, payFrac_last]⟩
  · obtain ⟨l, -, h'⟩ := List.mem_flatMap.mp h
    obtain ⟨r, -, rfl⟩ := List.mem_map.mp h'
    exact ⟨hsub _, by rw [hval, payFrac_castSucc]⟩

lemma length_payTests (pcs : Fin (k + 1) → CakeSlot) (sv : Fin k → ℝ) :
    (payTests inp pcs sv).length = k + ∑ l, (readerReps inp l).card := by
  classical
  unfold payTests
  simp only [List.length_append, List.length_map, List.length_finRange, List.length_flatMap,
    Finset.length_toList]
  rw [← Fin.sum_univ_def]

/-- **The payment is a continuation.** If the tests pass, the grants and the tail cover the
working slot, every row keeps a positive tail, the batch is guarded and deleted, and the deletion
is a private-price event at level `j`. -/
theorem pay_sem {C_w : ℝ} (hinp : inp.Valid j₀ V) (hdense : inp.j ≤ GlobalComplexity.levelsH K)
    {sv : Fin k → ℝ} (hsv : ∀ a, sv a = inp.mval V a inp.W_slot.toSet) (hfit : ¬ FitOK inp sv)
    {pcs : Fin (k + 1) → CakeSlot}
    (hpart : IsConsecutiveShellPartition (Nat.succ_le_succ (Nat.zero_le k)) inp.W_slot pcs)
    (hU : (⋃ t, (pcs t).toSet) = inp.W_slot.toSet)
    (hpass : ∀ t ∈ payTests inp pcs sv, ¬ TestFails V inp t)
    {tbl : Fin k → Fin k → ℝ}
    (htbl : ∀ p ∈ auditPairs inp, tbl p.1 p.2 =
      listVal (V (inp.reader p.1)) [pcs (Fin.castSucc p.2)]) :
    (EnclosedLevelOutcome.continued (fun l => [pcs (Fin.castSucc l)]) (pcs (Fin.last k))
      (payGraph inp sv) (optMatch inp (normTable inp sv))
      (fun a b => inp.A_mod a b + tbl (rep inp a) b)).Sem C_w V inp := by
  classical
  have hk1 : 1 ≤ k := by have := hinp.two_le_k; omega
  obtain ⟨hM, hsupp, hslack, -, hEG, hEne, hheavy, hwt⟩ := pay_facts hinp hsv hfit
  set A := normTable inp sv
  set M := optMatch inp A
  set E := payBatch inp sv
  set grants : Fin k → List CakeSlot := fun l => [pcs (Fin.castSucc l)]
  set tail := pcs (Fin.last k)
  have hδ0 := (δt_pos hk1).le
  have hpd := hpart.pairwise_disjoint
  -- Readings of the tail and the grants.
  have htail : ∀ a, |inp.mval V a tail.toSet / inp.mval V a inp.W_slot.toSet - bT k| ≤ δt k := by
    intro a
    have h := hpass _ (mem_payTests_tail (inp := inp) pcs sv a)
    unfold TestFails at h
    exact not_lt.mp h
  have htail_lo : ∀ a, (bT k - δt k) * inp.mval V a inp.W_slot.toSet ≤ inp.mval V a tail.toSet := by
    intro a
    have hs := hinp.mval_pos a
    have h := (abs_le.mp (htail a)).1
    have : bT k - δt k ≤ inp.mval V a tail.toSet / inp.mval V a inp.W_slot.toSet := by linarith
    rwa [le_div_iff₀ hs] at this
  have htail_hi : ∀ a, inp.mval V a tail.toSet ≤ (bT k + δt k) * inp.mval V a inp.W_slot.toSet := by
    intro a
    have hs := hinp.mval_pos a
    have h := (abs_le.mp (htail a)).2
    have : inp.mval V a tail.toSet / inp.mval V a inp.W_slot.toSet ≤ bT k + δt k := by linarith
    rwa [div_le_iff₀ hs] at this
  have hscore : ∀ a l, inp.score V grants a l = inp.A_mod a l + inp.mval V a (pcs (Fin.castSucc l)).toSet := by
    intro a l
    simp only [EnclosedLevelInput.score, grants, TK.slotListSet_singleton]
  have hT : ∀ a l, (a, l) ∈ inp.G.edges →
      |inp.score V grants a l / inp.mval V a inp.W_slot.toSet -
        (A a l + pPay inp sv l + (1 - bT k - ∑ l', pPay inp sv l') / k)| ≤ 5 * (δt k / 5) := by
    intro a l hal
    have h := pass_le hinp hpass (mem_payTests_grant (inp := inp) pcs sv hal)
    rw [hscore, add_div]
    have hA : A a l = inp.A_mod a l / inp.mval V a inp.W_slot.toSet := by
      simp only [A, normTable, hsv]
    rw [hA]
    unfold fT at h
    have : 5 * (δt k / 5) = δt k := by ring
    rw [this]
    have : inp.A_mod a l / inp.mval V a inp.W_slot.toSet +
        inp.mval V a (pcs (Fin.castSucc l)).toSet / inp.mval V a inp.W_slot.toSet -
        (inp.A_mod a l / inp.mval V a inp.W_slot.toSet + pPay inp sv l +
          (1 - bT k - ∑ l', pPay inp sv l') / k) =
        inp.mval V a (pcs (Fin.castSucc l)).toSet / inp.mval V a inp.W_slot.toSet -
          (pPay inp sv l + (1 - bT k - ∑ l', pPay inp sv l') / k) := by ring
    rw [this]
    exact h
  have hγ := gamma_margin_le_13 (K := K) hinp.j_le
  have hγ0 : 0 ≤ gamma_margin K inp.j := by unfold gamma_margin; positivity
  have hEM : ∀ a, (a, M a) ∉ E := by
    intro a ha
    have h := hslack _ ha
    have h0 : BipOpenGraph.supportSlack A M (pPay inp sv) a (M a) = 0 := by
      unfold BipOpenGraph.supportSlack; ring
    have hk0 : (0 : ℝ) < k := by exact_mod_cast hk1
    have := div_pos (δcap_pos hk1) hk0
    simp only at h
    linarith
  have hG'M : (payGraph inp sv).IsPerfectMatching M := fun a =>
    Finset.mem_sdiff.mpr ⟨hM a, hEM a⟩
  have hnewA : ∀ a b, (a, b) ∈ inp.G.edges →
      inp.A_mod a b + tbl (rep inp a) b = inp.score V grants a b := by
    intro a b hab
    rw [htbl (rep inp a, b) ((mem_auditPairs inp).mpr (rep_mem_readerReps inp hab)),
      listVal_singleton, reader_rep hinp, hscore]
    rfl
  refine ⟨?_, fun a => ?_, Finset.sdiff_subset, ?_, hG'M, ?_, fun a => ?_, ?_, ?_⟩
  · -- The grants and the tail partition the working slot.
    refine ⟨fun _ => List.pairwise_singleton _ _, List.pairwise_singleton _ _,
      fun b₁ b₂ hne => ?_, fun b => ?_, ?_⟩
    · simp only [grants, TK.slotListSet_singleton]
      exact hpd (fun h => hne (Fin.castSucc_injective _ h))
    · simp only [grants, tail, TK.slotListSet_singleton]
      exact hpd (Fin.castSucc_lt_last b).ne
    · simp only [grants, tail, TK.slotListSet_singleton]
      rw [← hU]
      ext x
      simp only [Set.mem_union, Set.mem_iUnion]
      constructor
      · rintro (⟨b, hb⟩ | hb)
        · exact ⟨_, hb⟩
        · exact ⟨_, hb⟩
      · rintro ⟨t, ht⟩
        rcases Fin.eq_castSucc_or_eq_last t with ⟨b, rfl⟩ | rfl
        · exact Or.inl ⟨b, ht⟩
        · exact Or.inr ht
  · have hs := hinp.mval_pos a
    have hb := δt_lt_bT hk1
    have hδp := δt_pos hk1
    have h1 := htail_lo a
    have h2 : 0 < (bT k - δt k) * inp.mval V a inp.W_slot.toSet := mul_pos (by linarith) hs
    linarith
  · exact Finset.card_lt_card (Finset.sdiff_ssubset hEG hEne)
  · intro a b hab
    exact hnewA a b (Finset.mem_sdiff.mp hab).1
  · -- The tail meets the continuation tolerance.
    have hs := hinp.mval_pos a
    have hne : ((payGraph inp sv).neighbors a).Nonempty :=
      ⟨M a, BipOpenGraph.mem_neighbors.mpr (hG'M a)⟩
    refine BipOpenGraph.rowShortfall_le_of_forall hne fun l hl => ?_
    have hl' := (Finset.mem_sdiff.mp hl).1
    rw [hnewA a l hl', hnewA a (M a) (hM a)]
    have h1 := score_sub_le_of_transfer hs (hT a) hsupp hM hl'
    have h2 := pay_short hk1 (K := K) (j := inp.j) hinp.j_le
    have h3 := htail_lo a
    have hu : 0 ≤ u_cont_tol TK.T_trial K k inp.j := by
      unfold u_cont_tol eps_g_tol tau_0_tol
      have := (inv_N_pow_pos hk1 TK.T_trial).le
      positivity
    have h4 : u_cont_tol TK.T_trial K k inp.j * ((bT k - δt k) * inp.mval V a inp.W_slot.toSet) ≤
        u_cont_tol TK.T_trial K k inp.j * inp.mval V a tail.toSet :=
      mul_le_mul_of_nonneg_left h3 hu
    have h5 : 10 * (δt k / 5) * inp.mval V a inp.W_slot.toSet =
        2 * δt k * inp.mval V a inp.W_slot.toSet := by ring
    rw [h5] at h1
    have h6 : 2 * δt k * inp.mval V a inp.W_slot.toSet ≤
        u_cont_tol TK.T_trial K k inp.j * (bT k - δt k) * inp.mval V a inp.W_slot.toSet :=
      mul_le_mul_of_nonneg_right h2 hs.le
    nlinarith
  · -- The deleted batch is guarded.
    intro a b hab hab'
    have hE : (a, b) ∈ E := by
      by_contra hn
      exact hab' (Finset.mem_sdiff.mpr ⟨hab, hn⟩)
    have hs := hinp.mval_pos a
    have hlead := lead_ge_of_transfer hs (hT a) hM hab
    have hsl := hslack _ hE
    have hg := pay_guard hk1
    have h1 := htail_hi a
    have h5 : 10 * (δt k / 5) = 2 * δt k := by ring
    rw [h5] at hlead
    have hγt : gamma_margin K inp.j * inp.mval V a tail.toSet ≤
        13 * ((bT k + δt k) * inp.mval V a inp.W_slot.toSet) :=
      mul_le_mul hγ h1 ((V (inp.reader a)).val_nonneg _) (by norm_num)
    have hm : (δcap k / k - 2 * δt k) * inp.mval V a inp.W_slot.toSet ≤
        (BipOpenGraph.supportSlack A M (pPay inp sv) a b - 2 * δt k) *
          inp.mval V a inp.W_slot.toSet :=
      mul_le_mul_of_nonneg_right (by simp only at hsl; linarith) hs.le
    have hm2 : 13 * ((bT k + δt k) * inp.mval V a inp.W_slot.toSet) ≤
        (δcap k / k - 2 * δt k) * inp.mval V a inp.W_slot.toSet := by
      have := mul_le_mul_of_nonneg_right hg hs.le
      nlinarith
    linarith
  · -- The deletion is a private-price event at level `j`.
    have hcut : levelCutoff K inp.j = dLev inp := by
      unfold levelCutoff dLev
      simp [hdense]
    refine ⟨_, le_rfl, chain_single Finset.sdiff_subset ?_⟩
    refine privatePrice_event (hinp.j₀_pos.trans hinp.j₀_le) hinp.j_le hEG
      (fun e he he' => (Finset.mem_sdiff.mp he').2 he) (fun e he => ?_) hwt
    rw [hcut]; exact hheavy e he

/-- **The private-price exit** returns a valid outcome within `7 k + 3 |activeEdges|` queries. -/
theorem payTree_spec {C_w : ℝ} (hinp : inp.Valid j₀ V)
    (hdense : inp.j ≤ GlobalComplexity.levelsH K)
    {sv : Fin k → ℝ} (hsv : ∀ a, sv a = inp.mval V a inp.W_slot.toSet) (hfit : ¬ FitOK inp sv) :
    SpecDep V (fun out q => q ≤ 6 * k + 3 * inp.activeEdges.card ∧ out.Sem C_w V inp ∧
      OracleDenseLoop.HeldBound C_w inp out) (payTree inp sv) := by
  classical
  have hk1 : 1 ≤ k := by have := hinp.two_le_k; omega
  have hvW0 := hinp.vW_pos
  have hsumR := sum_readerReps_le (inp := inp)
  unfold payTree
  refine (cut_spec V inp (k + 1) _ inp.W_slot (fun t => payFrac inp sv t * inp.vW)
    (fun t => mul_nonneg ?_ hvW0.le) ?_).bind fun pcs q₁ ⟨⟨hpart, hU, hval⟩, hq₁⟩ => ?_
  · rcases Fin.eq_castSucc_or_eq_last t with ⟨l, rfl⟩ | rfl
    · rw [payFrac_castSucc]; exact fT_nonneg hinp hsv hfit l
    · rw [payFrac_last]; exact (bT_pos hk1).le
  · rw [← Finset.sum_mul, sum_payFrac (inp := inp) hk1 sv, one_mul]
    exact hinp.vW_eq
  have hsub : ∀ t, (pcs t).toSet ⊆ inp.W_slot.toSet := fun t => by
    rw [← hU]; exact Set.subset_iUnion (fun t => (pcs t).toSet) t
  refine (runTests_spec V inp (payTests inp pcs sv)).bind fun res q₂ ⟨hq₂, hres⟩ => ?_
  rw [length_payTests (inp := inp) pcs sv] at hq₂
  cases res with
  | some t =>
      obtain ⟨hmem, hfail⟩ := hres
      obtain ⟨hs, hv⟩ := payTests_ok (inp := inp) pcs sv hsub hval hmem
      refine .pure ⟨by omega, discrepancy_sem hinp hs hv hfail, trivial⟩
  | none =>
      have hrd := SpecDep.of_spec (readGrid_spec V inp.reader
        (fun l => [pcs (Fin.castSucc l)]) (auditPairs inp))
      refine hrd.map fun tbl q₃ ⟨htbl, hq₃⟩ => ⟨?_, pay_sem hinp hdense hsv hfit hpart hU hres htbl,
        trivial⟩
      have hlen : ((auditPairs inp).map fun p => ([pcs (Fin.castSucc p.2)] : List CakeSlot).length).sum =
          (auditPairs inp).length := by
        simp
      rw [hlen, length_auditPairs] at hq₃
      omega

end PaySpec


/-! ## Part 9: Placement metadata of Section 3.3 and Appendix E -/

section Placement

variable {n K k : ℕ}

/-- The combinatorial data of Section 3.3 and Appendix E that Section F.5 needs to place its
pieces: the reference buyer `r` with more than `θ_j` heavy neighbors, its retained heavy component
`(R_B, R_T)` (the input of Proposition 3.3.4), its `12 d_j` candidate heads (the input `T_cand` of
Proposition 3.3.5, Section E.2), and the child's depot. -/
structure DensePlacementMeta (n K k : ℕ) where
  refBuyer : Fin k
  compBuyers : Finset (Fin k)
  compTitles : Finset (Fin k)
  candHeads : Finset (Fin k)
  childDepot : Fin k

/-- The conclusion of `BipOpenGraph.exists_candHeads` for a set of heads. -/
def IsCandHeads (G : BipOpenGraph (Fin k) (Fin k)) (d : ℕ) (r : Fin k) (J : Finset (Fin k)) :
    Prop :=
  J.card = 12 * d ∧ J ⊆ G.heavyNbrs d r ∧ Disjoint J (G.crowdedHeads d r) ∧
    ∀ h ∈ J,
      (r, h) ∈ G.edges ∧ d ≤ G.titleDeg h ∧
      G.readers h ⊆ G.compBuyers d (G.heavyCompOf d (Sum.inl r)) ∧
      2 * (G.pendantReaders d h).card ≤ d ∧
      d ≤ 2 * (G.nonpendantReaders d h).card ∧
      ⌈(d : ℝ) / 2⌉₊ ≤ (G.nonpendantReaders d h).card ∧
      ∀ i ∈ G.nonpendantReaders d h,
        2 ≤ G.heavyBuyerDeg d i ∧ ∃ l₂ ∈ G.heavyNbrs d i, l₂ ≠ h

variable (inp : EnclosedLevelInput n K k)

/-- Retention threshold `100 K / T_j` of the call, as a real number. -/
noncomputable def retCut : ℝ := 100 * (K : ℝ) / (GlobalComplexity.scaleT inp.j : ℝ)

/-- The heavy component of the reference buyer, in the heavy subgraph at `d_j`. -/
noncomputable def refComp : (inp.G.heavySubgraph (dLev inp)).toSimpleGraph.ConnectedComponent :=
  (inp.G.heavySubgraph (dLev inp)).toSimpleGraph.connectedComponentMk (Sum.inl (heavyBuyer inp))

open Classical in
/-- The placement metadata of the call. -/
noncomputable def mkMeta : DensePlacementMeta n K k where
  refBuyer := heavyBuyer inp
  compBuyers := Finset.univ.filter fun i =>
    (inp.G.heavySubgraph (dLev inp)).toSimpleGraph.connectedComponentMk (Sum.inl i) = refComp inp
  compTitles := Finset.univ.filter fun l => l ∈ inp.G.heavyTitles (dLev inp) ∧
    (inp.G.heavySubgraph (dLev inp)).toSimpleGraph.connectedComponentMk (Sum.inr l) = refComp inp
  candHeads :=
    if h : ∃ J, IsCandHeads inp.G (dLev inp) (heavyBuyer inp) J then h.choose else ∅
  childDepot := childDepot inp

/-- Validity of the placement metadata. -/
structure DensePlacementMeta.Valid (m : DensePlacementMeta n K k) : Prop where
  ref_heavy : θLev inp < GlobalComplexity.heavyDeg inp.G (dLev inp) m.refBuyer
  retained : inp.G.IsRetainedHeavyComponent (dLev inp) (retCut inp) m.compBuyers m.compTitles
  ref_mem : m.refBuyer ∈ m.compBuyers
  depot : (m.refBuyer, m.childDepot) ∈ inp.G.edges ∧ dLev inp ≤ inp.G.titleDeg m.childDepot ∧
    m.childDepot ∈ m.compTitles
  cand : 12 * dLev inp + 2 * K / dLev inp ≤ inp.G.heavyBuyerDeg (dLev inp) m.refBuyer →
    IsCandHeads inp.G (dLev inp) m.refBuyer m.candHeads

variable {inp}

lemma retCut_lt {V : Fin n → CakeValuation} {j₀ : ℕ} (hinp : inp.Valid j₀ V)
    (hdense : inp.j ≤ GlobalComplexity.levelsH K) :
    retCut inp < (GlobalComplexity.heavyDeg inp.G (dLev inp) (heavyBuyer inp) : ℝ) := by
  have h := heavyBuyer_spec hinp hdense
  have hT := GlobalComplexity.scaleT_pos inp.j
  have hT' : (0 : ℝ) < GlobalComplexity.scaleT inp.j := by exact_mod_cast hT
  have hlt := Nat.lt_div_mul_add (a := 100 * K) hT
  have h1 : (100 * K : ℝ) < ((100 * K / GlobalComplexity.scaleT inp.j : ℕ) : ℝ) *
      GlobalComplexity.scaleT inp.j + GlobalComplexity.scaleT inp.j := by exact_mod_cast hlt
  have h2 : retCut inp < ((θLev inp : ℕ) : ℝ) + 1 := by
    unfold retCut θLev
    rw [div_lt_iff₀ hT']
    linarith
  have h3 : ((θLev inp : ℕ) : ℝ) + 1 ≤ (GlobalComplexity.heavyDeg inp.G (dLev inp) (heavyBuyer inp) : ℝ) := by
    exact_mod_cast h
  linarith

lemma heavyDeg_eq_filter_card (i : Fin k) :
    GlobalComplexity.heavyDeg inp.G (dLev inp) i =
      ((inp.G.neighbors i).filter fun l => dLev inp ≤ inp.G.titleDeg l).card := by
  unfold GlobalComplexity.heavyDeg GlobalComplexity.heavyNbrs
  congr 1
  ext l
  simp [BipOpenGraph.neighbors]

lemma heavyBuyerDeg_eq (i : Fin k) :
    inp.G.heavyBuyerDeg (dLev inp) i = GlobalComplexity.heavyDeg inp.G (dLev inp) i := by
  rw [heavyDeg_eq_filter_card]
  rfl

/-- **The placement metadata is valid.** -/
theorem mkMeta_valid {V : Fin n → CakeValuation} {j₀ : ℕ} (hinp : inp.Valid j₀ V)
    (hdense : inp.j ≤ GlobalComplexity.levelsH K) : (mkMeta inp).Valid inp := by
  classical
  have hdep := childDepot_spec hinp hdense
  set r := heavyBuyer inp
  set d := dLev inp
  set Hs := (inp.G.heavySubgraph d).toSimpleGraph
  have hadj : ∀ {i l}, (i, l) ∈ inp.G.edges → d ≤ inp.G.titleDeg l →
      Hs.connectedComponentMk (Sum.inr l) = Hs.connectedComponentMk (Sum.inl i) := by
    intro i l hil hl
    have h : Hs.Adj (Sum.inl i) (Sum.inr l) := by
      simp [Hs, BipOpenGraph.toSimpleGraph, hil, hl]
    exact (SimpleGraph.ConnectedComponent.eq.mpr h.reachable).symm
  have hdepT : childDepot inp ∈ (mkMeta inp).compTitles := by
    simp only [mkMeta, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨BipOpenGraph.mem_heavyTitles.mpr hdep.2, hadj hdep.1 hdep.2⟩
  refine ⟨heavyBuyer_spec hinp hdense, ⟨⟨⟨_, hdepT⟩, ?_, refComp inp, ?_, ?_⟩, r, ?_, ?_⟩, ?_,
    ⟨hdep.1, hdep.2, hdepT⟩, ?_⟩
  · intro l hl
    simp only [mkMeta, Finset.mem_filter, Finset.mem_univ, true_and] at hl
    exact hl.1
  · intro i; simp [mkMeta]
  · intro l; simp [mkMeta]
  · simp [mkMeta, refComp, r]
  · rw [← heavyDeg_eq_filter_card]
    exact retCut_lt hinp hdense
  · simp [mkMeta, refComp]
  · intro hdeg
    have hex : ∃ J, IsCandHeads inp.G d r J := by
      obtain ⟨J, h1, h2, h3, h4⟩ := inp.G.exists_candHeads (K := K) (d := d)
        (by rw [Fintype.card_fin]; exact hinp.k_le) r hdeg
      exact ⟨J, h1, h2, h3, h4⟩
    show IsCandHeads inp.G d r (if h : ∃ J, IsCandHeads inp.G d r J then h.choose else ∅)
    rw [dite_eq_left hex]
    exact hex.choose_spec

end Placement

/-! ## Part 10: The forcing-loss pruning exit -/

section Pruning

variable {n K k : ℕ}

/-- Constant of the query bound of the full preliminary stage. -/
noncomputable def C_w_stock_prelim : ℝ := 10 ^ 6

lemma C_w_stock_prelim_pos : 0 < C_w_stock_prelim := by unfold C_w_stock_prelim; norm_num

/-- The pruning exit is taken when the surviving graph is not elementary and its account can be
read again within the level budget (`OracleDenseLoop.HeldBound`). -/
def PruneExit (inp : EnclosedLevelInput n K k) (fs : FullPrelimState n K k) : Prop :=
  ¬ fs.G_surv.IsElementary ∧
    (OracleDenseLoop.accountReadCost (fs.entryAccount 0 fs.G_surv) : ℝ) ≤
      levelWorkBudget C_w_stock_prelim K inp.j

lemma levelWorkBudget_mono {C C' : ℝ} (h : C ≤ C') (K j : ℕ) :
    levelWorkBudget C K j ≤ levelWorkBudget C' K j := by
  unfold levelWorkBudget
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h (by positivity)) (by positivity)

/-- **The pruning exit** returns a graph division on the entry account of layout `0` that the
genuine root can read again. -/
theorem prune_sem {C_w : ℝ} (hCw : C_w_stock_prelim ≤ C_w) {V : Fin n → CakeValuation} {j₀ : ℕ}
    {inp : EnclosedLevelInput n K k} (hinp : inp.Valid j₀ V) {fs : FullPrelimState n K k}
    (h : fs.ExtCore j₀ V inp) (hp : PruneExit inp fs) :
    (EnclosedLevelOutcome.earlyDivision (fs.entryAccount 0 fs.G_surv) .graph).Sem C_w V inp ∧
      OracleDenseLoop.HeldBound C_w inp
        (.earlyDivision (fs.entryAccount 0 fs.G_surv) .graph) := by
  refine ⟨⟨FullPrelimState.entry_surv_valid hinp h 0, fun row => ?_, hp.1⟩, ?_, ?_⟩
  · rw [FullPrelimState.entry_effVal h]
    exact FullPrelimState.W_pos hinp h 0 row
  · exact hp.2.trans (levelWorkBudget_mono hCw K inp.j)
  · rw [FullPrelimState.entry_E h 0 fs.G_surv]
    simp only [List.length_singleton]
    have : 1 ≤ 1000 * (k + 2) := by omega
    calc 1 + 1 ≤ 1000 * (k + 2) := by omega
      _ ≤ (1000 * (k + 2)) ^ 10 := Nat.le_self_pow (by norm_num) _

end Pruning


/-! ## Part 11: Counting the queries -/

section Counting

variable {n K k : ℕ} (inp : EnclosedLevelInput n K k)

lemma sum_map_le_mul {α : Type} (f : α → ℕ) (c : ℕ) :
    ∀ L : List α, (∀ x ∈ L, f x ≤ c) → (L.map f).sum ≤ c * L.length
  | [], _ => by simp
  | x :: L, h => by
      have h1 := h x List.mem_cons_self
      have h2 := sum_map_le_mul f c L fun y hy => h y (List.mem_cons_of_mem _ hy)
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      nlinarith

lemma placed_length_le (top : Fin 6 → CakeSlot) (sg : Fin 2 → Fin k → CakeSlot)
    (base : Fin k → CakeSlot) (a : Fin 2) (b : Fin k) :
    (placed inp top sg base a b).length ≤ 5 := by
  unfold placed
  split_ifs <;> simp

/-- Exceptions of the fits number at most `k`. -/
lemma card_exceptions_le (sv : Fin k → ℝ) :
    (inp.G.edges.filter fun e => e ∈ (fitC inp sv (inp.cls e.1)).S).card ≤ k := by
  classical
  have hsub : (inp.G.edges.filter fun e => e ∈ (fitC inp sv (inp.cls e.1)).S) ⊆
      Finset.univ.biUnion fun c => (fitC inp sv c).S := by
    intro e he
    rw [Finset.mem_filter] at he
    exact Finset.mem_biUnion.mpr ⟨inp.cls e.1, Finset.mem_univ _, he.2⟩
  refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans ?_)
  have h1 : ∀ c, (fitC inp sv c).S.card ≤ (clsSet inp c).card := fun c =>
    ((fitC inp sv c).card_S_le).trans (Nat.div_le_self _ _)
  have h2 : ∑ c, (clsSet inp c).card = k := by
    have := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (Fin k)))
      (t := (Finset.univ : Finset (Fin inp.numCls))) (f := inp.cls)
      (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _))
    rw [Finset.card_univ, Fintype.card_fin] at this
    exact this.symm
  calc ∑ c, (fitC inp sv c).S.card ≤ ∑ c, (clsSet inp c).card := Finset.sum_le_sum fun c _ => h1 c
    _ = k := h2

/-- The individually cut incidences are public, light, or exceptions of the fits. -/
lemma exactList_length_le (sv : Fin k → ℝ) (M : Fin k ≃ Fin k) :
    (exactList inp sv M).length ≤ inp.activeEdges.card + k * dLev inp + k := by
  classical
  unfold exactList
  rw [Finset.length_toList]
  set L := inp.G.edges.filter fun e => inp.G.titleDeg e.2 < dLev inp
  set X := inp.G.edges.filter fun e => e ∈ (fitC inp sv (inp.cls e.1)).S
  have hsub : inp.G.edges.filter (IsExactEdge inp sv M) ⊆ inp.activeEdges ∪ L ∪ X := by
    intro e he
    rw [Finset.mem_filter] at he
    obtain ⟨hG, -, -, hnf⟩ := he
    rw [Finset.mem_union, Finset.mem_union]
    by_cases hX : e ∈ (fitC inp sv (inp.cls e.1)).S
    · exact Or.inr (Finset.mem_filter.mpr ⟨hG, hX⟩)
    by_cases hL : inp.G.titleDeg e.2 < dLev inp
    · exact Or.inl (Or.inr (Finset.mem_filter.mpr ⟨hG, hL⟩))
    refine Or.inl (Or.inl (Finset.mem_filter.mpr ⟨hG, fun hpriv => hnf ?_⟩))
    refine Finset.mem_sdiff.mpr ⟨BipOpenGraph.mem_heavyPrivateEdges.mpr ⟨hG, ?_, ?_, le_of_not_gt hL⟩, hX⟩
    · simp [clsSet]
    · intro a ha
      have := hpriv a e.1 (BipOpenGraph.mem_readers.mp ha) hG
      simpa [clsSet] using this
  have hL : L.card ≤ k * dLev inp := card_light_le (G := inp.G) (dLev inp)
  have hX : X.card ≤ k := card_exceptions_le inp sv
  calc (inp.G.edges.filter (IsExactEdge inp sv M)).card ≤ (inp.activeEdges ∪ L ∪ X).card :=
        Finset.card_le_card hsub
    _ ≤ (inp.activeEdges ∪ L).card + X.card := Finset.card_union_le _ _
    _ ≤ inp.activeEdges.card + L.card + X.card := by
        have := Finset.card_union_le inp.activeEdges L; omega
    _ ≤ _ := by omega

lemma layoutBudget_le (sv : Fin k → ℝ) (M : Fin k ≃ Fin k) {placedOf : Fin k → List CakeSlot}
    (hpl : ∀ l, (placedOf l).length ≤ 5) :
    layoutBudget inp sv M placedOf ≤ 13 * k + 7 * inp.activeEdges.card + 2 * (k * dLev inp) := by
  unfold layoutBudget
  have h1 := sum_map_le_mul (fun p : Fin k × Fin k => (placedOf p.2).length) 5 (auditPairs inp)
    fun p _ => hpl p.2
  rw [length_auditPairs] at h1
  have h2 := sum_readerReps_le (inp := inp)
  have h3 := exactList_length_le inp sv M
  omega

/-- The query count of the full stage. -/
noncomputable def stockBudget : ℕ := 50 * k + 21 * inp.activeEdges.card + 4 * (k * dLev inp) + 7

/-- The count fits `(30/64)` of the level budget for `C_w ≥ C_w_stock_prelim`. -/
theorem stockBudget_le {V : Fin n → CakeValuation} {j₀ : ℕ} {C_w : ℝ}
    (hCw : C_w_stock_prelim ≤ C_w) (hinp : inp.Valid j₀ V)
    (hdense : inp.j ≤ GlobalComplexity.levelsH K) {q : ℕ} (hq : q ≤ stockBudget inp) :
    (q : ℝ) ≤ (30 / 64 : ℝ) * levelWorkBudget C_w K inp.j := by
  have hKA := K_le_budgetA hinp hdense
  have haud := hinp.audience
  unfold C_aud at haud
  have hkK : (k : ℝ) ≤ K := by exact_mod_cast hinp.k_le
  have hj1 : 1 ≤ inp.j := hinp.j₀_pos.trans hinp.j₀_le
  have hkd : ((k * dLev inp : ℕ) : ℝ) ≤ GlobalComplexity.budgetA K (inp.j - 1) := by
    have h1 := kd_le (inp := inp) hinp.k_le
    have h2 := budgetA_succ_le K (inp.j - 1)
    rw [Nat.sub_add_cancel hj1] at h2
    linarith
  have hqR : (q : ℝ) ≤ 50 * (k : ℝ) + 21 * (inp.activeEdges.card : ℝ) +
      4 * ((k * dLev inp : ℕ) : ℝ) + 7 := by
    unfold stockBudget at hq
    exact_mod_cast hq
  have hA0 : 0 ≤ GlobalComplexity.budgetA K (inp.j - 1) := by
    unfold GlobalComplexity.budgetA; positivity
  have hK1 : (1 : ℝ) ≤ K := by
    have := hinp.two_le_k
    have : (2 : ℝ) ≤ k := by exact_mod_cast this
    linarith
  have hpow : (1 : ℝ) ≤ (128 : ℝ) ^ (inp.j - 1) := one_le_pow₀ (by norm_num)
  have hCw' : (10 ^ 6 : ℝ) ≤ C_w := by unfold C_w_stock_prelim at hCw; exact hCw
  rw [levelWorkBudget_eq_budgetA]
  have h1 : 10 ^ 6 * GlobalComplexity.budgetA K (inp.j - 1) ≤
      C_w * (128 : ℝ) ^ (inp.j - 1) * GlobalComplexity.budgetA K (inp.j - 1) := by
    have : (10 ^ 6 : ℝ) ≤ C_w * (128 : ℝ) ^ (inp.j - 1) := by nlinarith
    exact mul_le_mul_of_nonneg_right this hA0
  nlinarith

end Counting

/-! ## Part 12: The outcome and the query tree -/

section Outcome

variable {n K k : ℕ}

/-- What the full preliminary stage hands to the loop and the audit: the state, its audit
extension and its placement metadata, together with the enriched state of
`OracleDensePrelimFull` and the two layout records. -/
structure StockPrelimReady (n K k : ℕ) where
  st : DensePrelimState n K k
  ext : DenseAuditExtData n K k
  «meta» : DensePlacementMeta n K k
  full : FullPrelimState n K k
  lays : Fin 2 → LayRec k

/-- Result of the full preliminary stage. -/
inductive StockPrelimOutcome (n K k : ℕ)
  | ready (r : StockPrelimReady n K k)
  | done (out : EnclosedLevelOutcome k)

/-- Postcondition of a ready hand-off. -/
structure StockPrelimReady.Valid (j₀ : ℕ) (V : Fin n → CakeValuation)
    (inp : EnclosedLevelInput n K k) (r : StockPrelimReady n K k) : Prop where
  st_valid : r.st.Valid j₀ V inp
  ext_valid : DenseAuditExtValid j₀ V inp r.st r.ext
  meta_valid : r.«meta».Valid inp
  full_core : r.full.ExtCore j₀ V inp
  /-- Every class fits within the cap of Section D.2. -/
  fit : FitOK inp r.full.sv
  /-- The common cap is the largest open score after the placements. -/
  cap_eq : ∀ a i, r.ext.commonCap a i = inp.G.openRowMax (inp.score V (r.st.layout a).placed) i
  /-- Matched entries carry no debit. -/
  matched_free : ∀ a i, r.ext.debits a i (r.full.M i) = []
  /-- Entry matching of both layouts. -/
  entry_matching : ∀ a, r.ext.entryMatching a = r.full.M
  /-- The surviving graph is elementary, unless its account is too costly to read again. -/
  surv : r.full.G_surv.IsElementary ∨
    levelWorkBudget C_w_stock_prelim K inp.j <
      (OracleDenseLoop.accountReadCost (r.full.entryAccount 0 r.full.G_surv) : ℝ)

theorem StockPrelimReady.Valid.prelim {j₀ : ℕ} {V : Fin n → CakeValuation}
    {inp : EnclosedLevelInput n K k} {r : StockPrelimReady n K k} (h : r.Valid j₀ V inp) :
    r.st.Valid j₀ V inp ∧ DenseAuditExtValid j₀ V inp r.st r.ext :=
  ⟨h.st_valid, h.ext_valid⟩

def StockPrelimOutcome.Valid (C_w : ℝ) (j₀ : ℕ) (V : Fin n → CakeValuation)
    (inp : EnclosedLevelInput n K k) : StockPrelimOutcome n K k → Prop
  | .ready r => r.Valid j₀ V inp
  | .done out => out.Sem C_w V inp ∧ OracleDenseLoop.HeldBound C_w inp out

/-- The outcome seen by the interface of `OracleDenseTypes`. -/
def StockPrelimOutcome.toPrelim : StockPrelimOutcome n K k → PrelimOutcome n K k
  | .ready r => .ready r.st
  | .done out => .done out

theorem StockPrelimOutcome.Valid.toPrelim {C_w : ℝ} {j₀ : ℕ} {V : Fin n → CakeValuation}
    {inp : EnclosedLevelInput n K k} {out : StockPrelimOutcome n K k}
    (h : out.Valid C_w j₀ V inp) :
    out.toPrelim.Valid C_w j₀ V inp ∧ OracleDenseLoop.PrelimHeldBound C_w inp out.toPrelim := by
  cases out with
  | ready r => exact ⟨h.st_valid, trivial⟩
  | done out => exact h

end Outcome

section Tree

variable {n K k : ℕ} (inp : EnclosedLevelInput n K k)

/-- The queries of both layouts, and the hand-off. -/
noncomputable def layoutsTree (fs : FullPrelimState n K k) : RWTree n (StockPrelimOutcome n K k) :=
  (layoutTree inp fs.sv fs.M (fs.st.layout 0).child.W_slot (fs.st.layout 0).placed).bind
    fun R0 =>
  (layoutTree inp fs.sv fs.M (fs.st.layout 1).child.W_slot (fs.st.layout 1).placed).map
    fun R1 =>
  .ready ⟨mkStockState inp fs ![R0, R1], mkExt inp fs ![R0, R1] equalStock, mkMeta inp, fs,
    ![R0, R1]⟩

open Classical in
/-- After the tests pass: the pruning exit, or the layouts. -/
noncomputable def afterTests (fs : FullPrelimState n K k) : RWTree n (StockPrelimOutcome n K k) :=
  if PruneExit inp fs then .pure (.done (.earlyDivision (fs.entryAccount 0 fs.G_surv) .graph))
  else layoutsTree inp fs

/-- The cuts and tests of `OracleDensePrelimFull`, followed by the layouts. -/
noncomputable def fullTree (hk : 1 ≤ k) (sv : Fin k → ℝ) : RWTree n (StockPrelimOutcome n K k) :=
  (TK.cutConsecutiveSubslots (refBuyer inp) 6 (by norm_num) inp.W_slot
      (fun i => topFrac k i * inp.vW)).bind fun top =>
    (TK.cutConsecutiveSubslots (refBuyer inp) k hk (top 3)
        (fun _ => Fm k / k * inp.vW)).bind fun sg0 =>
      (TK.cutConsecutiveSubslots (refBuyer inp) k hk (top 4)
          (fun _ => Fm k / k * inp.vW)).bind fun sg1 =>
        (TK.cutConsecutiveSubslots (refBuyer inp) k hk (top 5)
            (fun b => baseFrac inp (subs inp sv) b * inp.vW)).bind fun base =>
          (runTests inp (specialTests top ++
              titleTests inp ![sg0, sg1] base (subs inp sv))).bind fun res =>
            match res with
            | some t => .pure (.done (.discrepancy t.slot t.row inp.r_ref))
            | none =>
                (readChildVW inp top).bind fun vWs =>
                  afterTests inp (mkFull inp top ![sg0, sg1] base sv vWs)

open Classical in
/-- **The full preliminary stage of a dense level-`j` call.** Every row reads the working slot.
If some class's old scores do not fit within the cap of Appendix D, the call pays a heavy private
batch at once (Section D.2). Otherwise it cuts and tests the two layouts of Section F.2, checks
the forcing-loss pruning, and converts the call's table into each child's table through debit
intervals on the child's working slot (Section D.1). -/
noncomputable def runDenseStockPrelim : RWTree n (StockPrelimOutcome n K k) :=
  if hk : 1 ≤ k then
    (readW inp).bind fun sv =>
      if FitOK inp sv then fullTree inp hk sv else (payTree inp sv).map .done
  else .pure (.done (.completed (fun _ => []) (Equiv.refl _)))

end Tree


/-! ## Part 13: The specification -/

section MainSpec

variable {n K k : ℕ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {j₀ : ℕ}

lemma openRowMax_congr {A B : Fin k → Fin k → ℝ} {i : Fin k}
    (h : ∀ l, (i, l) ∈ inp.G.edges → A i l = B i l) :
    inp.G.openRowMax A i = inp.G.openRowMax B i := by
  unfold BipOpenGraph.openRowMax
  split_ifs with hne
  · exact Finset.sup'_congr hne rfl fun l hl => h l (BipOpenGraph.mem_neighbors.mp hl)
  · rfl

/-- The layouts of `mkFull` carry the facts that `ExtCore` does not record. -/
lemma mkFull_extras (hinp : inp.Valid j₀ V) {sv : Fin k → ℝ}
    (hsv : ∀ a, sv a = inp.mval V a inp.W_slot.toSet) {top : Fin 6 → CakeSlot}
    {sg0 sg1 : Fin k → CakeSlot} {base : Fin k → CakeSlot}
    (hpass : ∀ t ∈ specialTests top ++ titleTests inp ![sg0, sg1] base (subs inp sv),
      ¬ TestFails V inp t) (vWs : Fin 2 → ℝ) :
    LayoutExtras V inp (mkFull inp top ![sg0, sg1] base sv vWs) where
  child_reader := fun a i => child_reader (inp := inp) _ _ i
  shell := fun a i l hil => by
    have h := (abs_le.mp (pass_le hinp hpass (List.mem_append_right _
      (mem_titleTests_sg (sg := ![sg0, sg1]) (base := base) (p := subs inp sv) hil a)))).2
    have hs := hinp.mval_pos i
    show inp.mval V i ((![sg0, sg1] : Fin 2 → Fin k → CakeSlot) a l).toSet ≤
      (Fm k / k + δt k) * sv i
    rw [hsv]
    have : inp.mval V i ((![sg0, sg1] : Fin 2 → Fin k → CakeSlot) a l).toSet /
        inp.mval V i inp.W_slot.toSet ≤ Fm k / k + δt k := by linarith
    rwa [div_le_iff₀ hs] at this
  anchor := fun a => by
    show top 2 ∈ placed inp top ![sg0, sg1] base a inp.depot
    simp [placed]

/-- **After the tests pass.** The pruning exit, or two valid layouts handed to the loop. -/
theorem afterTests_spec {C_w : ℝ} (hCw : C_w_stock_prelim ≤ C_w) (hinp : inp.Valid j₀ V)
    (hdense : inp.j ≤ GlobalComplexity.levelsH K) {fs : FullPrelimState n K k}
    (h : fs.ExtCore j₀ V inp) (hfit : FitOK inp fs.sv) (hx : LayoutExtras V inp fs)
    (hpl : ∀ a l, ((fs.st.layout a).placed l).length ≤ 5) :
    SpecDep V (fun out q => q ≤ 2 * (13 * k + 7 * inp.activeEdges.card + 2 * (k * dLev inp)) ∧
      out.Valid C_w j₀ V inp) (afterTests inp fs) := by
  classical
  unfold afterTests
  split_ifs with hp
  · exact .pure ⟨Nat.zero_le _, prune_sem hCw hinp h hp⟩
  · unfold layoutsTree
    have hW := Wa_pos hinp h
    refine (SpecDep.of_spec (layoutTree_spec inp V fs.sv fs.M _ _ (hW 0))).bind
      fun R0 q₁ ⟨hR0, hq₁⟩ => ?_
    refine (SpecDep.of_spec (layoutTree_spec inp V fs.sv fs.M _ _ (hW 1))).map
      fun R1 q₂ ⟨hR1, hq₂⟩ => ⟨?_, ?_⟩
    · have h0 := layoutBudget_le inp fs.sv fs.M (hpl 0)
      have h1 := layoutBudget_le inp fs.sv fs.M (hpl 1)
      omega
    · have hR : LaysValid V inp fs ![R0, R1] := by
        intro a
        fin_cases a
        · exact hR0
        · exact hR1
      obtain ⟨hst, hext⟩ := assembly_valid hinp h hfit hR hx (equalStock_valid inp.W_slot)
      exact
        { st_valid := hst
          ext_valid := hext
          meta_valid := mkMeta_valid hinp hdense
          full_core := h
          fit := hfit
          cap_eq := fun a i => by
            show LayRec.cap inp (![R0, R1] a) i = _
            unfold LayRec.cap
            exact openRowMax_congr fun l hl =>
              LayRec.sc_eq hinp (hR a) (placed_pw h a) hl
          matched_free := fun a i => by
            show LayRec.debits inp fs.sv fs.M _ _ i (fs.M i) = []
            unfold LayRec.debits
            simp
          entry_matching := fun _ => rfl
          surv := by
            by_cases he : fs.G_surv.IsElementary
            · exact Or.inl he
            · exact Or.inr (lt_of_not_ge fun hle => hp ⟨he, hle⟩) }

/-- **The cuts, tests and layouts** after a passed fit check. -/
theorem fullTree_spec {C_w : ℝ} (hCw : C_w_stock_prelim ≤ C_w) (hinp : inp.Valid j₀ V)
    (hdense : inp.j ≤ GlobalComplexity.levelsH K) (hk1 : 1 ≤ k) {sv : Fin k → ℝ}
    (hsv : ∀ a, sv a = inp.mval V a inp.W_slot.toSet) (hfit : FitOK inp sv) :
    SpecDep V (fun out q => q ≤ 49 * k + 21 * inp.activeEdges.card + 4 * (k * dLev inp) + 7 ∧
      out.Valid C_w j₀ V inp) (fullTree inp hk1 sv) := by
  have hvW0 := hinp.vW_pos
  have hsumR := sum_readerReps_le (inp := inp)
  unfold fullTree
  obtain ⟨hM, -, hsupp, hP, -, -⟩ := pruning_facts hinp hsv
  have hp0 : ∀ l, 0 ≤ subs inp sv l := fun l => inp.G.minSubsidy_nonneg _ _ l
  have hshell0 : ∀ _t : Fin k, 0 ≤ Fm k / k * inp.vW := fun _ =>
    mul_nonneg (div_nonneg (Fm_pos hk1).le (Nat.cast_nonneg k)) hvW0.le
  refine (cut_spec V inp 6 (by norm_num) inp.W_slot (fun i => topFrac k i * inp.vW)
    (fun i => mul_nonneg (topFrac_nonneg hk1 i) hvW0.le) ?_).bind
    fun top q₂ ⟨⟨htopP, htopU, htopV⟩, hq₂⟩ => ?_
  · rw [← Finset.sum_mul, sum_topFrac, one_mul]
    exact hinp.vW_eq
  refine (cut_spec V inp k hk1 (top 3) (fun _ => Fm k / k * inp.vW) hshell0 ?_).bind
    fun sg0 q₃ ⟨⟨h0P, h0U, h0V⟩, hq₃⟩ => ?_
  · rw [htopV 3, topFrac_lt_five (by decide), sum_shell hk1]
  refine (cut_spec V inp k hk1 (top 4) (fun _ => Fm k / k * inp.vW) hshell0 ?_).bind
    fun sg1 q₄ ⟨⟨h1P, h1U, h1V⟩, hq₄⟩ => ?_
  · rw [htopV 4, topFrac_lt_five (by decide), sum_shell hk1]
  refine (cut_spec V inp k hk1 (top 5) (fun b => baseFrac inp (subs inp sv) b * inp.vW)
    (fun b => mul_nonneg (baseFrac_nonneg_of_small hk1 hp0 hP b) hvW0.le) ?_).bind
    fun base q₅ ⟨⟨hbP, hbU, hbV⟩, hq₅⟩ => ?_
  · rw [← Finset.sum_mul, sum_baseFrac hk1, htopV 5]
    simp [topFrac]
  have hcut : CutFacts inp top ![sg0, sg1] base :=
    { topD := htopP.pairwise_disjoint
      topU := htopU
      sgT := fun a t => by
        fin_cases a
        · exact h0P.subset_shell t
        · exact h1P.subset_shell t
      sgD := fun a => by
        fin_cases a
        · exact h0P.pairwise_disjoint
        · exact h1P.pairwise_disjoint
      sgU := fun a => by
        fin_cases a
        · exact h0U
        · exact h1U
      baseT := hbP.subset_shell
      baseD := hbP.pairwise_disjoint
      baseU := hbU }
  have hsgV : ∀ a t, (V (refBuyer inp)).val ((![sg0, sg1] : Fin 2 → Fin k → CakeSlot) a t).toSet =
      Fm k / k * inp.vW := by
    intro a t
    fin_cases a
    · exact h0V t
    · exact h1V t
  have hlen : (specialTests top ++ titleTests inp ![sg0, sg1] base (subs inp sv)).length =
      5 * k + 3 * ∑ b, (readerReps inp b).card := by
    rw [List.length_append, length_specialTests, length_titleTests]
  refine (runTests_spec V inp _).bind fun res q₆ ⟨hq₆, hres⟩ => ?_
  cases res with
  | some t =>
      obtain ⟨hmem, hfail⟩ := hres
      obtain ⟨hsub, hval⟩ := tests_ok hcut htopV hsgV hbV hmem
      exact .pure ⟨by omega, discrepancy_sem hinp hsub hval hfail, trivial⟩
  | none =>
      refine (readChildVW_spec V inp top).bind fun vWs q₇ ⟨hvWs, hq₇⟩ => ?_
      have h := mkFull_core hinp hdense hsv hcut hres hvWs
      refine (afterTests_spec hCw hinp hdense h hfit (mkFull_extras hinp hsv hres vWs)
        fun a l => placed_length_le inp _ _ _ a l).mono fun out q₈ ⟨hq₈, hv⟩ => ⟨?_, hv⟩
      omega

/-- **The full preliminary stage.** For a valid dense entrance, `runDenseStockPrelim` either
returns an outcome that it has verified, with `HeldBound` (a discrepancy on the intact slot, a
private-price continuation, or a graph division after the forcing-loss pruning), or hands the loop
two layouts whose state and audit extension are valid (`StockPrelimReady.Valid`). It asks at most
`(30/64) levelWorkBudget C_w K j` queries for `C_w ≥ C_w_stock_prelim`. -/
theorem runDenseStockPrelim_spec {C_w : ℝ} (hCw : C_w_stock_prelim ≤ C_w)
    (V : Fin n → CakeValuation) (inp : EnclosedLevelInput n K k)
    (hinp : inp.Valid j₀ V) (hdense : inp.j ≤ GlobalComplexity.levelsH K) :
    SpecDep V
      (fun out q =>
        (q : ℝ) ≤ (30 / 64 : ℝ) * levelWorkBudget C_w K inp.j ∧
        out.Valid C_w j₀ V inp ∧
        OracleDenseLoop.PrelimHeldBound C_w inp out.toPrelim)
      (runDenseStockPrelim inp) := by
  classical
  have hk2 := hinp.two_le_k
  have hk1 : 1 ≤ k := by omega
  suffices hs : SpecDep V (fun out q => q ≤ stockBudget inp ∧ out.Valid C_w j₀ V inp)
      (runDenseStockPrelim inp) by
    exact hs.mono fun out q ⟨hq, hv⟩ =>
      ⟨stockBudget_le inp hCw hinp hdense hq, hv, hv.toPrelim.2⟩
  unfold runDenseStockPrelim
  rw [dite_eq_left hk1]
  refine (readW_spec V inp).bind fun sv q₁ ⟨hsv, hq₁⟩ => ?_
  split_ifs with hfit
  · refine (fullTree_spec hCw hinp hdense hk1 hsv hfit).mono fun out q ⟨hq, hv⟩ => ⟨?_, hv⟩
    unfold stockBudget; omega
  · refine (payTree_spec (C_w := C_w) hinp hdense hsv hfit).map fun out q ⟨hq, hsem, hheld⟩ =>
      ⟨?_, hsem, hheld⟩
    unfold stockBudget; omega

/-- The stage seen through the interface of `OracleDenseTypes`. -/
theorem runDenseStockPrelim_spec_toPrelim {C_w : ℝ} (hCw : C_w_stock_prelim ≤ C_w)
    (V : Fin n → CakeValuation) (inp : EnclosedLevelInput n K k)
    (hinp : inp.Valid j₀ V) (hdense : inp.j ≤ GlobalComplexity.levelsH K) :
    SpecDep V
      (fun out q =>
        (q : ℝ) ≤ (30 / 64 : ℝ) * levelWorkBudget C_w K inp.j ∧
        out.Valid C_w j₀ V inp ∧ OracleDenseLoop.PrelimHeldBound C_w inp out)
      ((runDenseStockPrelim inp).map StockPrelimOutcome.toPrelim) :=
  (runDenseStockPrelim_spec hCw V inp hinp hdense).map fun _ _ ⟨hq, hv, hh⟩ =>
    ⟨hq, hv.toPrelim.1, hh⟩

end MainSpec

/-- **The preliminary-stage callback of `OracleDenseLoop`**, built from the full stage. -/
noncomputable def stockPrelimRunner : OracleDenseLoop.DensePrelimRunner where
  C_w_prelim := C_w_stock_prelim
  C_w_prelim_pos := C_w_stock_prelim_pos
  run := fun inp => (runDenseStockPrelim inp).map StockPrelimOutcome.toPrelim
  spec := by
    intro C_w hCw n K k V j₀ inp hinp hdense
    exact runDenseStockPrelim_spec_toPrelim hCw V inp hinp hdense


end LeanCubic.UpperBound.OracleDenseStockPrelim
