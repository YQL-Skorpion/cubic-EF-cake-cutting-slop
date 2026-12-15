import LeanCubic.UpperBound.OracleDenseTypes
import LeanCubic.UpperBound.OracleLastEnclosed
import LeanCubic.UpperBound.OracleLastStep1
import LeanCubic.UpperBound.OracleLastStep2

/-!
# The enclosed last scale, stage 1: cheap exits, stock, calibration and the fine layout

This module is the first of two stages of the last-scale call (`j = H + 1`) on an
`OracleDenseTypes.EnclosedLevelInput`. It returns a verified `EnclosedLevelOutcome`, or it hands
stage 2 a verified `EncFineState`: a physical layout of `W_slot` whose modeled allocation is exact
and in which every incoming row is a favorite up to `28 discGap k` of its value of `W_slot`.

## The protocol (`runEncBotStep1`)

1. Each class representative reads `W_slot`.
2. *Plain completion.* The reference cuts `W_slot` into the modeled grants of the row-normalized
   table (supporting subsidies plus an equal share of the surplus), and the audience reads them,
   once per private title and once per active edge. A grant whose normalized value differs from
   the reference's by at least `discGap k = (1000k)^{-18000}` returns `.discrepancy`, and an exact
   favorite returns `.completed`.
3. *Blocks.* The reference cuts `W_slot` into five consecutive blocks of shares
   `F, kF², F, F, 1 - 3F - kF²` with `F = (1000k)^{-3}`: the stock slot, the backups (`k` slots of
   share `F²`), the anchor host, the payment shell (`k` consecutive grants of share `F/k`) and the
   base block.
4. *Stock.* Every class reads the stock slot, and a share that is `discGap` away from `F` is a
   discrepancy. Then `TK.prepareStockMemo` prepares stock with one test pair (`m = 1`) on the
   stock slot. A failed `F`-test is a discrepancy on the working slot (`two_discGap_le_delta_Fs`).
5. *Arms.* For comparable and fine stock, the arms `X, Y` are the test pair and the reserve `C`
   is the cutoff prefix `C₀`. Equal stock has empty arms and no reserve. Every class reads
   `X, Y, C`, again with a discrepancy exit.
6. *Calibration.* For fine stock whose reserve is positive in every row, the calibration host is
   read. If a row values the reserve above the host, the reserve separates it from the cutoff
   attainer by at least `discGap` (`excess_transfer`). Otherwise the prefix of Lemma C.3 is cut.
7. *Layout.* The reference reads the fixed holdings: a shell grant and a backup at every title,
   and the anchor host, the rest of the stock slot and the two arms at the depot. It then cuts the
   base block into base grants that make an optimal matching `M₁` of the modeled table an exact
   favorite. The audience reads every piece of every holding, with a discrepancy exit.

## Main results

* `EncFineState` and `EncFineState.Valid`, the state handed to stage 2, with `Valid.slotCover`,
  `Valid.piecesValid` (the hypothesis of `OracleLastStep2.exchangeHosts_install`),
  `hold_set_owned`, `Valid.shell_grant_mem` and `Valid.anchor_mem`.
* `EncStep1Outcome`, `runEncBotStep1` and `runEncBotStep1_spec`. Every run uses at most
  `4100 k + 30 |activeEdges|` queries, which is at most half of `levelWorkBudget C_w K (H + 1)`
  once `C_w_enc1 = 50000 ≤ C_w`.

## What passes to stage 2 unresolved

* Comparable stock (`stock.kind = .comparable`). Its test pair differs by `η b_i` in units of the
  stock slot, where `b_i = v_i(C₀)` may be arbitrarily small, so it gives no gap of `discGap`.
* Fine stock whose reserve is null in some row (`cal = none`), since the calibration marks need
  positive targets.
* Graph splits. There is no baseline pruning exit here; the funded exchange of stage 2 divides
  when its surviving graph is disconnected.

The backups are fresh reference cuts of share `F²`, so they agree with the arms only up to
`discGap` in each row. The agreement bounds in `EncFineState.Valid` are stated with `≤`.
-/

namespace LeanCubic.UpperBound.OracleEncBotStep1

open LeanCubic LeanCubic.UpperBound
open OracleDenseTypes
open TrialToolkit
open Set MeasureTheory
open scoped BigOperators

/-! ## Part 1: Reading lists of slots in the audience -/

/-- The gap `(N_prec k)⁻¹ ^ c_disc` of `EnclosedLevelOutcome.discrepancy` is `discGap k`. -/
lemma discGap_eq (k : ℕ) :
    (N_prec k)⁻¹ ^ OracleDenseTypes.c_disc = OracleLastEnclosed.discGap k := by
  unfold OracleLastEnclosed.discGap N_prec
  rw [inv_pow]
  rfl

/-- One evaluation query of a slot. -/
noncomputable def evalSlot {n : ℕ} (i : Fin n) (S : CakeSlot) : RWTree n ℝ :=
  RWTree.askEval i S.leftEnd S.rightEnd

lemma evalSlot_spec {n : ℕ} (V : Fin n → CakeValuation) (i : Fin n) (S : CakeSlot) :
    RWTree.Spec V (fun x => x = (V i).val S.toSet) 1 (evalSlot i S) :=
  (RWTree.Spec.askEval i S.hLeft S.hLe S.hRight).mono_post
    (fun _ hx => hx.trans (OracleLastEnclosed.val_slot_eq_val_Icc _ S).symm)

/-- Read every slot of a list in one measure (one query per slot). -/
noncomputable def readList {n : ℕ} (i : Fin n) : List CakeSlot → RWTree n (List ℝ)
  | [] => .pure []
  | S :: L => (evalSlot i S).bind fun x => (readList i L).map fun xs => x :: xs

lemma readList_spec {n : ℕ} (V : Fin n → CakeValuation) (i : Fin n) :
    ∀ L : List CakeSlot, RWTree.Spec V (fun xs => xs = L.map fun S => (V i).val S.toSet)
      L.length (readList i L)
  | [] => .pure rfl
  | S :: L => by
      have h := (evalSlot_spec V i S).bind (q₂ := L.length) fun x hx =>
        (readList_spec V i L).map (f := fun xs => x :: xs)
          (postB := fun xs => xs = (S :: L).map fun S => (V i).val S.toSet) fun xs hxs => by
          rw [hxs, hx]; rfl
      rw [show (S :: L).length = 1 + L.length by simp [Nat.add_comm]]
      exact h

variable {n K k : ℕ}

open Classical in
/-- The incoming reader of a private title: the reader of any of its open buyers. -/
noncomputable def privReader (inp : EnclosedLevelInput n K k) (t : Fin k) : Fin n :=
  if h : ∃ a, (a, t) ∈ inp.G.edges then inp.reader (Classical.choose h)
  else inp.buyers inp.r_ref

lemma privReader_eq (inp : EnclosedLevelInput n K k) {a t : Fin k}
    (ht : inp.IsPrivateTitle t) (hat : (a, t) ∈ inp.G.edges) :
    privReader inp t = inp.reader a := by
  classical
  have h : ∃ a, (a, t) ∈ inp.G.edges := ⟨a, hat⟩
  unfold privReader
  rw [dite_eq_left h]
  unfold EnclosedLevelInput.reader
  rw [ht _ _ (Classical.choose_spec h) hat]

/-- Recorded readings of holdings: the reference reads every piece, a private title is read
once by its incoming reader, and an active edge is read by its buyer's reader. -/
structure HoldReads (k : ℕ) where
  ref : Fin k → List ℝ
  priv : Fin k → List ℝ
  act : Fin k → Fin k → List ℝ

open Classical in
/-- Read the holdings `hold` in the reference measure and in the audience. -/
noncomputable def readHold (inp : EnclosedLevelInput n K k) (hold : Fin k → List CakeSlot) :
    RWTree n (HoldReads k) :=
  (runFin k fun t => readList (inp.buyers inp.r_ref) (hold t)).bind fun ref =>
    (runFin k fun t => if inp.IsPrivateTitle t then readList (privReader inp t) (hold t)
      else .pure []).bind fun priv =>
      (runFin k fun a => runFin k fun t =>
        if (a, t) ∈ inp.activeEdges then readList (inp.reader a) (hold t) else .pure []).map
        fun act => ⟨ref, priv, act⟩

open Classical in
/-- The recorded readings of the holding of `t` in row `a`'s measure. -/
noncomputable def HoldReads.row (inp : EnclosedLevelInput n K k) (R : HoldReads k)
    (a t : Fin k) : List ℝ :=
  if inp.IsPrivateTitle t then R.priv t else R.act a t

/-- The readings are the true values on every open edge. -/
def HoldReads.Valid (V : Fin n → CakeValuation) (inp : EnclosedLevelInput n K k)
    (hold : Fin k → List CakeSlot) (R : HoldReads k) : Prop :=
  (∀ t, R.ref t = (hold t).map fun S => (V (inp.buyers inp.r_ref)).val S.toSet) ∧
  (∀ a t, (a, t) ∈ inp.G.edges → R.row inp a t = (hold t).map fun S => inp.mval V a S.toSet)

open Classical in
/-- Number of queries of `readHold`. -/
noncomputable def holdCost (inp : EnclosedLevelInput n K k) (hold : Fin k → List CakeSlot) : ℕ :=
  ∑ t, (hold t).length + ∑ t, (if inp.IsPrivateTitle t then (hold t).length else 0) +
    ∑ a, ∑ t, (if (a, t) ∈ inp.activeEdges then (hold t).length else 0)

lemma readHold_spec (V : Fin n → CakeValuation) (inp : EnclosedLevelInput n K k)
    (hold : Fin k → List CakeSlot) :
    RWTree.Spec V (HoldReads.Valid V inp hold) (holdCost inp hold) (readHold inp hold) := by
  classical
  have h1 := spec_runFin (V := V) k
    (fun t xs => xs = (hold t).map fun S => (V (inp.buyers inp.r_ref)).val S.toSet)
    (fun t => (hold t).length) _ (fun t => readList_spec V _ (hold t))
  have h2 := spec_runFin (V := V) k
    (fun t xs => inp.IsPrivateTitle t →
      xs = (hold t).map fun S => (V (privReader inp t)).val S.toSet)
    (fun t => if inp.IsPrivateTitle t then (hold t).length else 0)
    (fun t => if inp.IsPrivateTitle t then readList (privReader inp t) (hold t) else .pure [])
    (fun t => by
      by_cases ht : inp.IsPrivateTitle t
      · simp only [ht, ↓reduceIte]
        exact (readList_spec V _ (hold t)).mono_post fun _ h _ => h
      · simp only [ht, ↓reduceIte]
        exact .pure fun h => h.elim)
  have hrow : ∀ a : Fin k, RWTree.Spec V
      (fun row : Fin k → List ℝ => ∀ t, (a, t) ∈ inp.activeEdges →
        row t = (hold t).map fun S => (V (inp.reader a)).val S.toSet)
      (∑ t, if (a, t) ∈ inp.activeEdges then (hold t).length else 0)
      (runFin k fun t =>
        if (a, t) ∈ inp.activeEdges then readList (inp.reader a) (hold t) else .pure []) :=
    fun a => spec_runFin (V := V) k
      (fun t xs => (a, t) ∈ inp.activeEdges →
        xs = (hold t).map fun S => (V (inp.reader a)).val S.toSet)
      (fun t => if (a, t) ∈ inp.activeEdges then (hold t).length else 0)
      (fun t => if (a, t) ∈ inp.activeEdges then readList (inp.reader a) (hold t) else .pure [])
      (fun t => by
        by_cases ht : (a, t) ∈ inp.activeEdges
        · simp only [ht, ↓reduceIte]
          exact (readList_spec V _ (hold t)).mono_post fun _ h _ => h
        · simp only [ht, ↓reduceIte]
          exact .pure fun h => h.elim)
  have h3 := spec_runFin (V := V) k _ _ _ hrow
  have hall := h1.bind fun ref href => h2.bind fun priv hpriv =>
    h3.map (f := fun act => (⟨ref, priv, act⟩ : HoldReads k))
      (postB := HoldReads.Valid V inp hold) fun act hact => by
      refine ⟨href, fun a t hat => ?_⟩
      unfold HoldReads.row
      by_cases ht : inp.IsPrivateTitle t
      · simp only [ht, ↓reduceIte]
        rw [hpriv t ht, privReader_eq inp ht hat]
        rfl
      · simp only [ht, ↓reduceIte]
        have hact' : (a, t) ∈ inp.activeEdges := by
          unfold EnclosedLevelInput.activeEdges
          exact Finset.mem_filter.mpr ⟨hat, ht⟩
        rw [hact a t hact']
        rfl
  unfold readHold holdCost
  exact hall.mono_budget (by omega)

/-- The cost of reading holdings of length at most `L`. -/
lemma holdCost_le (inp : EnclosedLevelInput n K k) (hold : Fin k → List CakeSlot) {L : ℕ}
    (hL : ∀ t, (hold t).length ≤ L) :
    holdCost inp hold ≤ 2 * (k * L) + L * inp.activeEdges.card := by
  classical
  unfold holdCost
  have e1 : ∑ t, (hold t).length ≤ k * L := by
    calc ∑ t, (hold t).length ≤ ∑ _t : Fin k, L := Finset.sum_le_sum fun t _ => hL t
      _ = k * L := by simp
  have e2 : ∑ t, (if inp.IsPrivateTitle t then (hold t).length else 0) ≤ k * L := by
    calc _ ≤ ∑ _t : Fin k, L := Finset.sum_le_sum fun t _ => by split_ifs <;> simp [hL t]
      _ = k * L := by simp
  have e3 : ∑ a, ∑ t, (if (a, t) ∈ inp.activeEdges then (hold t).length else 0) ≤
      L * inp.activeEdges.card := by
    have hc := OracleLastEnclosed.sum_sum_ite_mem_eq_card inp.activeEdges
    calc _ ≤ ∑ a : Fin k, ∑ t : Fin k, L * (if (a, t) ∈ inp.activeEdges then 1 else 0) :=
          Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun t _ => by
            split_ifs <;> simp [hL t]
      _ = L * ∑ a : Fin k, ∑ t : Fin k, (if (a, t) ∈ inp.activeEdges then 1 else 0) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun a _ => (Finset.mul_sum _ _ _).symm
      _ = _ := by rw [hc]
  omega


/-! ## Part 2: Modeled completions and the plain whole-slot exit -/

/-- A slot with empty interior, used as a default. -/
def nilSlot : CakeSlot := ⟨0, 0, le_rfl, le_rfl, zero_le_one⟩

open Classical in
/-- An optimal matching of the table `T` on the open graph (the entrance matching if none). -/
noncomputable def optM (inp : EnclosedLevelInput n K k) (T : Fin k → Fin k → ℝ) : Fin k ≃ Fin k :=
  if h : inp.G.perfectMatchings.Nonempty then Classical.choose (inp.G.exists_max_matching h T)
  else inp.M₀

/-- Raw reference targets: supporting subsidies of `T` at `optM` plus an equal share of what is
left of the normalized budget `β`, in units of `vW`. -/
noncomputable def modelTgt (inp : EnclosedLevelInput n K k) (T : Fin k → Fin k → ℝ) (β : ℝ)
    (t : Fin k) : ℝ :=
  inp.vW * LastScale.slotGrant k β (inp.G.minSubsidy T (optM inp T)) t

lemma optM_spec (inp : EnclosedLevelInput n K k) (T : Fin k → Fin k → ℝ)
    (hM₀ : inp.G.IsPerfectMatching inp.M₀) :
    ∃ hne : inp.G.perfectMatchings.Nonempty, optM inp T ∈ inp.G.perfectMatchings ∧
      BipOpenGraph.matchingScore T (optM inp T) = inp.G.maxMatchingScore hne T := by
  classical
  have hne : inp.G.perfectMatchings.Nonempty :=
    ⟨inp.M₀, BipOpenGraph.mem_perfectMatchings.mpr hM₀⟩
  refine ⟨hne, ?_⟩
  unfold optM
  rw [dite_eq_left hne]
  exact Classical.choose_spec (inp.G.exists_max_matching hne T)

/-- The modeled targets: nonnegative, of total `vW β`, and `optM` is an exact modeled favorite,
whenever the entrance shortfall of `T` at `M₀` is at most `ε` and `k³ ε ≤ β`. -/
lemma modelTgt_props (inp : EnclosedLevelInput n K k) (T : Fin k → Fin k → ℝ) (hk : 1 ≤ k)
    (hM₀ : inp.G.IsPerfectMatching inp.M₀) (hvW : 0 < inp.vW) {ε β : ℝ} (hε : 0 ≤ ε)
    (hshort : ∀ a, inp.G.rowShortfall T inp.M₀ a ≤ ε) (hβ : (k : ℝ) ^ 3 * ε ≤ β) :
    inp.G.IsPerfectMatching (optM inp T) ∧ (∀ t, 0 ≤ modelTgt inp T β t) ∧
      (∑ t, modelTgt inp T β t = inp.vW * β) ∧
      ∀ a l, (a, l) ∈ inp.G.edges →
        T a l + modelTgt inp T β l / inp.vW ≤
          T a (optM inp T a) + modelTgt inp T β (optM inp T a) / inp.vW := by
  obtain ⟨hne, hmem, hopt⟩ := optM_spec inp T hM₀
  have hsup := inp.G.isSupportingSubsidy_minSubsidy hne T hmem hopt
  have hcube := inp.G.sum_minSubsidy_le_cube_mul hne T
    (BipOpenGraph.mem_perfectMatchings.mpr hM₀) hmem hopt (by simpa using hk) hε hshort
  rw [Fintype.card_fin] at hcube
  obtain ⟨h1, h2, h3, -⟩ := LastScale.slotGrant_properties (G := inp.G) (Fintype.card_fin k) hk
    hsup (hcube.trans hβ)
  refine ⟨BipOpenGraph.mem_perfectMatchings.mp hmem, fun t => mul_nonneg hvW.le (h1 t), ?_,
    fun a l hal => ?_⟩
  · unfold modelTgt; rw [← Finset.mul_sum, h2]
  · unfold modelTgt
    rw [mul_div_cancel_left₀ _ hvW.ne', mul_div_cancel_left₀ _ hvW.ne']
    exact h3 a l hal

/-- Dividing each row by a positive normalizer divides its shortfall. -/
lemma rowShortfall_norm_le {G : BipOpenGraph (Fin k) (Fin k)} {A : Fin k → Fin k → ℝ}
    {M : Fin k ≃ Fin k} {w : Fin k → ℝ} {a : Fin k} (hw : 0 < w a) {ε : ℝ} (hε : 0 ≤ ε)
    (h : G.rowShortfall A M a ≤ ε * w a) :
    G.rowShortfall (fun a' b => A a' b / w a') M a ≤ ε := by
  refine OracleLastStep1.rowShortfall_le_of_forall hε fun l hl => ?_
  have h1 := G.sub_le_rowShortfall A M hl
  rw [← sub_div, div_le_iff₀ hw]
  linarith

/-- `τ₀ = (1000k)^{-35}`. -/
lemma tau0_eq (k : ℕ) : tau_0_tol TK.T_trial k = 1 / (1000 * (k : ℝ)) ^ 35 := by
  unfold tau_0_tol TK.T_trial N_prec
  rw [inv_pow, one_div]

lemma tau0_nonneg (k : ℕ) : 0 ≤ tau_0_tol TK.T_trial k := by
  rw [tau0_eq]; positivity

/-- The recorded normalized gap of piece `i` of the holding of `t` in row `a`. -/
noncomputable def gapAt (inp : EnclosedLevelInput n K k) (wRow : Fin k → ℝ) (R : HoldReads k)
    (a t : Fin k) (i : ℕ) : ℝ :=
  (R.row inp a t).getD i 0 / wRow a - (R.ref t).getD i 0 / inp.vW

/-- Some open edge sees a piece of its title whose normalized value differs from the reference's
by at least `discGap k`. -/
def DiscFound (inp : EnclosedLevelInput n K k) (wRow : Fin k → ℝ)
    (hold : Fin k → List CakeSlot) (R : HoldReads k) : Prop :=
  ∃ e : Fin k × Fin k × ℕ, (e.1, e.2.1) ∈ inp.G.edges ∧ e.2.2 < (hold e.2.1).length ∧
    OracleLastEnclosed.discGap k ≤ |gapAt inp wRow R e.1 e.2.1 e.2.2|

/-- The discrepancy return of a flagged piece. -/
noncomputable def discOut (inp : EnclosedLevelInput n K k) (wRow : Fin k → ℝ)
    (hold : Fin k → List CakeSlot) (R : HoldReads k) (h : DiscFound inp wRow hold R) :
    EnclosedLevelOutcome k :=
  .discrepancy ((hold (Classical.choose h).2.1).getD (Classical.choose h).2.2 nilSlot)
    (Classical.choose h).1 inp.r_ref

variable {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {j₀ : ℕ}

/-- Row `a`'s normalized value of a set. -/
noncomputable def share (V : Fin n → CakeValuation) (inp : EnclosedLevelInput n K k) (a : Fin k)
    (S : Set ℝ) : ℝ :=
  inp.mval V a S / inp.mval V a inp.W_slot.toSet

lemma mval_ref (hinp : inp.Valid j₀ V) (S : Set ℝ) :
    inp.mval V inp.r_ref S = (V (inp.buyers inp.r_ref)).val S := by
  simp only [EnclosedLevelInput.mval, EnclosedLevelInput.reader, hinp.ref_rep]

lemma share_ref (hinp : inp.Valid j₀ V) (S : Set ℝ) :
    share V inp inp.r_ref S = (V (inp.buyers inp.r_ref)).val S / inp.vW := by
  unfold share
  rw [mval_ref hinp, mval_ref hinp, hinp.vW_eq]

/-- On a recorded open edge, the recorded gap is the difference of the true normalized values. -/
lemma gapAt_eq (hinp : inp.Valid j₀ V) {wRow : Fin k → ℝ}
    (hw : ∀ a, wRow a = inp.mval V a inp.W_slot.toSet) {hold : Fin k → List CakeSlot}
    {R : HoldReads k} (hR : HoldReads.Valid V inp hold R) {a t : Fin k}
    (hat : (a, t) ∈ inp.G.edges) {i : ℕ} (hi : i < (hold t).length) :
    gapAt inp wRow R a t i =
      share V inp a ((hold t)[i]).toSet - share V inp inp.r_ref ((hold t)[i]).toSet := by
  unfold gapAt
  rw [hR.2 a t hat, hR.1 t, share_ref hinp, hw]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hi,
    Option.map_some, Option.getD_some]
  rfl

lemma getD_eq_getElem' {L : List CakeSlot} {i : ℕ} (hi : i < L.length) :
    L.getD i nilSlot = L[i] := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]

/-- A flagged piece is a valid discrepancy return. -/
lemma discOut_sem {C_w : ℝ} (hinp : inp.Valid j₀ V) {wRow : Fin k → ℝ}
    (hw : ∀ a, wRow a = inp.mval V a inp.W_slot.toSet) {hold : Fin k → List CakeSlot}
    (hsub : ∀ t, ∀ S ∈ hold t, S.toSet ⊆ inp.W_slot.toSet)
    {R : HoldReads k} (hR : HoldReads.Valid V inp hold R) (h : DiscFound inp wRow hold R) :
    (discOut inp wRow hold R h).Sem C_w V inp := by
  obtain ⟨hat, hi, hge⟩ := Classical.choose_spec h
  set e := Classical.choose h with he
  unfold discOut
  rw [← he, getD_eq_getElem' hi]
  refine ⟨hsub _ _ (List.getElem_mem hi), ?_⟩
  rw [discGap_eq]
  rw [gapAt_eq hinp hw hR hat hi] at hge
  exact hge

/-- Without a flagged piece, every open edge sees every piece of its title within `discGap k`
of the reference's normalized value. -/
lemma agree_of_not_disc (hinp : inp.Valid j₀ V) {wRow : Fin k → ℝ}
    (hw : ∀ a, wRow a = inp.mval V a inp.W_slot.toSet) {hold : Fin k → List CakeSlot}
    {R : HoldReads k} (hR : HoldReads.Valid V inp hold R) (h : ¬ DiscFound inp wRow hold R)
    {a t : Fin k} (hat : (a, t) ∈ inp.G.edges) {S : CakeSlot} (hS : S ∈ hold t) :
    |share V inp a S.toSet - share V inp inp.r_ref S.toSet| < OracleLastEnclosed.discGap k := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hS
  rw [← gapAt_eq hinp hw hR hat hi]
  exact lt_of_not_ge fun hge => h ⟨(a, t, i), hat, hi, hge⟩

lemma sum_map_div' {L : List CakeSlot} (f : CakeSlot → ℝ) (c : ℝ) :
    (L.map f).sum / c = (L.map fun S => f S / c).sum := by
  induction L with
  | nil => simp
  | cons S L ih => simp only [List.map_cons, List.sum_cons, add_div, ih]

/-- A sum of pointwise close terms is close. -/
lemma abs_sum_map_sub_le {L : List CakeSlot} {f g : CakeSlot → ℝ} {c : ℝ}
    (h : ∀ S ∈ L, |f S - g S| ≤ c) :
    |(L.map f).sum - (L.map g).sum| ≤ L.length * c := by
  induction L with
  | nil => simp
  | cons S L ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
      have h1 := h S List.mem_cons_self
      have h2 := ih fun S' hS' => h S' (List.mem_cons_of_mem _ hS')
      calc |f S + (L.map f).sum - (g S + (L.map g).sum)|
          = |(f S - g S) + ((L.map f).sum - (L.map g).sum)| := by ring_nf
        _ ≤ |f S - g S| + |(L.map f).sum - (L.map g).sum| := abs_add_le _ _
        _ ≤ c + L.length * c := by linarith
        _ = (L.length + 1) * c := by ring

/-- Without a flagged piece, the normalized value of a whole holding at an open edge is within
`|hold t| discGap k` of the reference's. -/
lemma hold_close (hinp : inp.Valid j₀ V) {wRow : Fin k → ℝ}
    (hw : ∀ a, wRow a = inp.mval V a inp.W_slot.toSet) {hold : Fin k → List CakeSlot}
    (hpw : ∀ t, (hold t).Pairwise fun S T => Disjoint S.toSet T.toSet)
    {R : HoldReads k} (hR : HoldReads.Valid V inp hold R) (h : ¬ DiscFound inp wRow hold R)
    {a t : Fin k} (hat : (a, t) ∈ inp.G.edges) :
    |share V inp a (TK.slotListSet (hold t)) - share V inp inp.r_ref (TK.slotListSet (hold t))| ≤
      (hold t).length * OracleLastEnclosed.discGap k := by
  have hA : share V inp a (TK.slotListSet (hold t)) =
      ((hold t).map fun S => share V inp a S.toSet).sum := by
    unfold share EnclosedLevelInput.mval
    rw [TK.val_slotListSet_eq_sum _ _ (hpw t), sum_map_div']
  have hB : share V inp inp.r_ref (TK.slotListSet (hold t)) =
      ((hold t).map fun S => share V inp inp.r_ref S.toSet).sum := by
    unfold share EnclosedLevelInput.mval
    rw [TK.val_slotListSet_eq_sum _ _ (hpw t), sum_map_div']
  rw [hA, hB]
  exact abs_sum_map_sub_le fun S hS => (agree_of_not_disc hinp hw hR h hat hS).le


/-! ## Part 3: The plain whole-slot exit -/

/-- Each class representative reads the working slot (`numCls` queries). -/
noncomputable def readNormalizers (inp : EnclosedLevelInput n K k) :
    RWTree n (Fin inp.numCls → ℝ) :=
  runFin inp.numCls fun c => evalSlot (inp.buyers (inp.clsRep c)) inp.W_slot

lemma readNormalizers_spec (V : Fin n → CakeValuation) (inp : EnclosedLevelInput n K k) :
    RWTree.Spec V (fun w => ∀ c, w c = (V (inp.buyers (inp.clsRep c))).val inp.W_slot.toSet)
      inp.numCls (readNormalizers inp) := by
  have h := spec_runFin (V := V) inp.numCls
    (fun c x => x = (V (inp.buyers (inp.clsRep c))).val inp.W_slot.toSet) (fun _ => 1)
    (fun c => evalSlot (inp.buyers (inp.clsRep c)) inp.W_slot)
    (fun c => evalSlot_spec V _ _)
  simpa [readNormalizers] using h

/-- Row normalizers from the class normalizers. -/
lemma wRow_eq {w : Fin inp.numCls → ℝ}
    (hw : ∀ c, w c = (V (inp.buyers (inp.clsRep c))).val inp.W_slot.toSet) (a : Fin k) :
    w (inp.cls a) = inp.mval V a inp.W_slot.toSet := hw _

/-- The row-normalized table `A_mod a b / w_a`. -/
noncomputable def normT (inp : EnclosedLevelInput n K k) (wRow : Fin k → ℝ) :
    Fin k → Fin k → ℝ :=
  fun a b => inp.A_mod a b / wRow a

/-- The exact-favorite test of `M` on recorded readings. -/
def ExactFav (inp : EnclosedLevelInput n K k) (M : Fin k ≃ Fin k) (R : HoldReads k) : Prop :=
  ∀ a b, (a, b) ∈ inp.G.edges →
    inp.A_mod a b + (R.row inp a b).sum ≤ inp.A_mod a (M a) + (R.row inp a (M a)).sum

open Classical in
/-- Decision of the plain whole-slot completion. -/
noncomputable def plainDecide (inp : EnclosedLevelInput n K k) (wRow : Fin k → ℝ)
    (g : Fin k → CakeSlot) (R : HoldReads k) : Option (EnclosedLevelOutcome k) :=
  if h : DiscFound inp wRow (fun t => [g t]) R then
    some (discOut inp wRow (fun t => [g t]) R h)
  else if ExactFav inp (optM inp (normT inp wRow)) R then
    some (.completed (fun t => [g t]) (optM inp (normT inp wRow)))
  else none

/-- **Tentative whole-slot plain completion.** The reference cuts `W_slot` into the modeled
grants of the normalized table, and the audience reads them. A flagged piece returns a
discrepancy, an exact favorite returns a completion; otherwise nothing is committed. -/
noncomputable def plainStage (inp : EnclosedLevelInput n K k) (wRow : Fin k → ℝ) :
    RWTree n (Option (EnclosedLevelOutcome k)) :=
  (OracleLastEnclosed.cutGrantSlots (inp.buyers inp.r_ref) (modelTgt inp (normT inp wRow) 1)
      inp.W_slot).bind fun g =>
    (readHold inp (fun t => [g t])).map fun R => plainDecide inp wRow g R

lemma k_cube_tau0_le_one (hk : 1 ≤ k) : (k : ℝ) ^ 3 * tau_0_tol TK.T_trial k ≤ 1 := by
  rw [tau0_eq]
  have h := LastScale.cube_mul_tau0_le hk (by norm_num : 3 ≤ 35)
  have h2 : (1 : ℝ) / 1000 ^ 3 ≤ 1 := by norm_num
  linarith

lemma normT_shortfall (hinp : inp.Valid j₀ V) {wRow : Fin k → ℝ}
    (hw : ∀ a, wRow a = inp.mval V a inp.W_slot.toSet) (a : Fin k) :
    inp.G.rowShortfall (normT inp wRow) inp.M₀ a ≤ tau_0_tol TK.T_trial k := by
  have hpos : 0 < wRow a := by rw [hw]; exact hinp.mval_pos a
  refine rowShortfall_norm_le hpos (tau0_nonneg k) ?_
  rw [hw]
  exact hinp.entrance_shortfall a

/-- A partition of `W_slot` into one slot per title is a slot cover. -/
lemma slotCover_single {g : Fin k → CakeSlot}
    (hg : OracleLastEnclosed.IsGrantPartition inp.W_slot g) :
    SlotCover inp.W_slot (fun t => [g t]) [] := by
  refine ⟨fun _ => List.pairwise_singleton _ _, List.Pairwise.nil, fun b₁ b₂ h => ?_,
    fun b => ?_, ?_⟩
  · simp only [TK.slotListSet_singleton]; exact hg.2.1 h
  · simp
  · simp only [TK.slotListSet_singleton, TK.slotListSet_nil, Set.union_empty]
    exact hg.2.2

theorem plainStage_spec {C_w : ℝ} (hinp : inp.Valid j₀ V) {wRow : Fin k → ℝ}
    (hw : ∀ a, wRow a = inp.mval V a inp.W_slot.toSet) :
    RWTree.Spec V (fun o => ∀ out, o = some out → out.Sem C_w V inp)
      ((k - 1) + (2 * k + inp.activeEdges.card)) (plainStage inp wRow) := by
  classical
  have hk : 1 ≤ k := hinp.two_le_k.trans' (by norm_num)
  obtain ⟨hM, hnn, hsum, -⟩ := modelTgt_props inp (normT inp wRow) hk hinp.matching hinp.vW_pos
    (tau0_nonneg k) (normT_shortfall hinp hw) (k_cube_tau0_le_one hk)
  have hcut := OracleLastEnclosed.cutGrantSlots_spec V (inp.buyers inp.r_ref)
    (modelTgt inp (normT inp wRow) 1) inp.W_slot hk hnn (by rw [hsum, mul_one, hinp.vW_eq])
  refine hcut.bind (q₂ := 2 * k + inp.activeEdges.card) fun g hg => ?_
  have hcost : holdCost inp (fun t => [g t]) ≤ 2 * k + inp.activeEdges.card := by
    have := holdCost_le inp (fun t => [g t]) (L := 1) (fun t => by simp)
    omega
  have hread : RWTree.Spec V (HoldReads.Valid V inp fun t => [g t])
      (2 * k + inp.activeEdges.card) (readHold inp fun t => [g t]) :=
    (readHold_spec V inp (fun t => [g t])).mono_budget hcost
  refine hread.map (f := fun R => plainDecide inp wRow g R)
    (postB := fun o => ∀ out, o = some out → out.Sem C_w V inp) fun R hR => ?_
  intro out hout
  unfold plainDecide at hout
  split_ifs at hout with hd hex
  · cases hout
    exact discOut_sem hinp hw (fun t S hS => by
      rw [List.mem_singleton] at hS; subst hS; exact hg.1.1 t) hR hd
  · cases hout
    refine ⟨slotCover_single hg.1, hM, fun a b hab => ?_⟩
    have h1 := hex a b hab
    rw [hR.2 a b hab, hR.2 a _ (hM a)] at h1
    unfold EnclosedLevelInput.score
    simpa using h1


/-! ## Part 4: Removing sub-slots from a slot -/

/-- The two pieces of `p` left and right of `X`. -/
def cutAround (p X : CakeSlot) : List CakeSlot :=
  [p.prefixAt X.leftEnd, p.suffixAt X.rightEnd]

lemma cutAround_set (p X : CakeSlot) :
    TK.slotListSet (cutAround p X) = p.toSet \ X.toSet := by
  unfold cutAround
  rw [TK.slotListSet_cons, TK.slotListSet_singleton]
  ext x
  simp only [CakeSlot.toSet, CakeSlot.prefixAt, CakeSlot.suffixAt, CakeSlot.clamp,
    Set.mem_union, Set.mem_Ioc, Set.mem_sdiff, not_and, not_le]
  have hX := X.hLe
  have hp := p.hLe
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · refine ⟨⟨h1, h2.trans (max_le hp (min_le_right _ _))⟩, fun h3 => ?_⟩
      exfalso
      have : x ≤ min X.leftEnd p.rightEnd := by
        rcases le_max_iff.mp h2 with h | h
        · linarith
        · exact h
      linarith [min_le_left X.leftEnd p.rightEnd]
    · refine ⟨⟨lt_of_le_of_lt (le_max_left _ _) h1, h2⟩, fun h3 => ?_⟩
      have : min X.rightEnd p.rightEnd < x := lt_of_le_of_lt (le_max_right _ _) h1
      rcases min_lt_iff.mp this with h | h
      · exact h
      · linarith
  · rintro ⟨⟨h1, h2⟩, h3⟩
    by_cases hxl : x ≤ X.leftEnd
    · exact Or.inl ⟨h1, le_max_of_le_right (le_min hxl h2)⟩
    · have hxr : X.rightEnd < x := h3 (lt_of_not_ge hxl)
      exact Or.inr ⟨max_lt h1 (min_lt_iff.mpr (Or.inl hxr)), h2⟩

lemma cutAround_pw (p X : CakeSlot) :
    (cutAround p X).Pairwise fun S T => Disjoint S.toSet T.toSet := by
  unfold cutAround
  refine List.pairwise_pair.mpr ?_
  rw [Set.disjoint_left]
  intro x h1 h2
  simp only [CakeSlot.toSet, CakeSlot.prefixAt, CakeSlot.suffixAt, CakeSlot.clamp,
    Set.mem_Ioc] at h1 h2
  have hX := X.hLe
  have hp := p.hLe
  have a1 : x ≤ max p.leftEnd (min X.leftEnd p.rightEnd) := h1.2
  have a2 : max p.leftEnd (min X.rightEnd p.rightEnd) < x := h2.1
  have a3 : p.leftEnd < x := h1.1
  have a4 : x ≤ p.rightEnd := h2.2
  have b1 : x ≤ min X.leftEnd p.rightEnd := by
    rcases le_max_iff.mp a1 with h | h
    · linarith
    · exact h
  have b2 : min X.rightEnd p.rightEnd < x := lt_of_le_of_lt (le_max_right _ _) a2
  rcases min_lt_iff.mp b2 with h | h
  · linarith [min_le_left X.leftEnd p.rightEnd]
  · linarith

/-- Remove `X` from every slot of a list. -/
def subtractList (L : List CakeSlot) (X : CakeSlot) : List CakeSlot :=
  L.flatMap fun p => cutAround p X

lemma slotListSet_flatMap' (L : List CakeSlot) (f : CakeSlot → List CakeSlot) :
    TK.slotListSet (L.flatMap f) = ⋃ p ∈ L, TK.slotListSet (f p) := by
  induction L with
  | nil => simp
  | cons p L ih =>
      rw [List.flatMap_cons, TK.slotListSet_append, ih]
      ext x; simp

lemma subtractList_set (L : List CakeSlot) (X : CakeSlot) :
    TK.slotListSet (subtractList L X) = TK.slotListSet L \ X.toSet := by
  unfold subtractList
  rw [slotListSet_flatMap']
  simp_rw [cutAround_set]
  ext x
  simp only [TK.slotListSet, Set.mem_iUnion, Set.mem_sdiff, exists_prop]
  constructor
  · rintro ⟨p, hp, hx, hxX⟩; exact ⟨⟨p, hp, hx⟩, hxX⟩
  · rintro ⟨⟨p, hp, hx⟩, hxX⟩; exact ⟨p, hp, hx, hxX⟩

lemma mem_subtractList {L : List CakeSlot} {X S : CakeSlot} (hS : S ∈ subtractList L X) :
    ∃ p ∈ L, S.toSet ⊆ p.toSet \ X.toSet := by
  unfold subtractList at hS
  obtain ⟨p, hp, hSp⟩ := List.mem_flatMap.mp hS
  refine ⟨p, hp, ?_⟩
  rw [← cutAround_set]
  intro x hx
  simp only [TK.slotListSet, Set.mem_iUnion]
  exact ⟨S, hSp, hx⟩

lemma subtractList_pw {L : List CakeSlot} (hL : L.Pairwise fun S T => Disjoint S.toSet T.toSet)
    (X : CakeSlot) :
    (subtractList L X).Pairwise fun S T => Disjoint S.toSet T.toSet := by
  unfold subtractList
  rw [List.pairwise_flatMap]
  refine ⟨fun p _ => cutAround_pw p X, ?_⟩
  refine hL.imp_of_mem fun {p q} _ _ hpq => ?_
  intro S hS T hT
  have h1 : S.toSet ⊆ p.toSet := by
    have := (cutAround_set p X).symm ▸ (show S.toSet ⊆ TK.slotListSet (cutAround p X) from
      fun x hx => by simp only [TK.slotListSet, Set.mem_iUnion]; exact ⟨S, hS, hx⟩)
    exact this.trans Set.sdiff_subset
  have h2 : T.toSet ⊆ q.toSet := by
    have := (cutAround_set q X).symm ▸ (show T.toSet ⊆ TK.slotListSet (cutAround q X) from
      fun x hx => by simp only [TK.slotListSet, Set.mem_iUnion]; exact ⟨T, hT, hx⟩)
    exact this.trans Set.sdiff_subset
  exact hpq.mono h1 h2

lemma subtractList_length (L : List CakeSlot) (X : CakeSlot) :
    (subtractList L X).length = 2 * L.length := by
  unfold subtractList
  induction L with
  | nil => simp
  | cons p L ih =>
      rw [List.flatMap_cons, List.length_append, ih]
      simp [cutAround]
      ring

/-- Remove each slot of `Xs` in turn. -/
def subtractAll (L : List CakeSlot) (Xs : List CakeSlot) : List CakeSlot :=
  Xs.foldl subtractList L

lemma subtractAll_set (L Xs : List CakeSlot) :
    TK.slotListSet (subtractAll L Xs) = TK.slotListSet L \ TK.slotListSet Xs := by
  induction Xs generalizing L with
  | nil => simp [subtractAll]
  | cons X Xs ih =>
      unfold subtractAll at *
      rw [List.foldl_cons, ih, subtractList_set, TK.slotListSet_cons, Set.sdiff_sdiff]

lemma subtractAll_pw {L : List CakeSlot} (hL : L.Pairwise fun S T => Disjoint S.toSet T.toSet)
    (Xs : List CakeSlot) :
    (subtractAll L Xs).Pairwise fun S T => Disjoint S.toSet T.toSet := by
  induction Xs generalizing L with
  | nil => simpa [subtractAll] using hL
  | cons X Xs ih =>
      unfold subtractAll at *
      rw [List.foldl_cons]
      exact ih (subtractList_pw hL X)

lemma subtractAll_length (L Xs : List CakeSlot) :
    (subtractAll L Xs).length = 2 ^ Xs.length * L.length := by
  induction Xs generalizing L with
  | nil => simp [subtractAll]
  | cons X Xs ih =>
      unfold subtractAll at *
      rw [List.foldl_cons, ih, subtractList_length, List.length_cons, pow_succ]
      ring

lemma subtractAll_subset {L Xs : List CakeSlot} {S : CakeSlot} (hS : S ∈ subtractAll L Xs) :
    S.toSet ⊆ TK.slotListSet L \ TK.slotListSet Xs := by
  rw [← subtractAll_set]
  intro x hx
  simp only [TK.slotListSet, Set.mem_iUnion]
  exact ⟨S, hS, hx⟩


/-! ## Part 5: Layout constants -/

/-- Reference share `F = (1000k)^{-3}` of the stock slot, the anchor host and the payment shell.
Each backup has share `F²`, the share of one stock slot of the stock bank. -/
noncomputable def Fs (k : ℕ) : ℝ := stockSlotValF k

/-- Reference share of the base block, which pays the subsidized base grants. -/
noncomputable def betaBase (k : ℕ) : ℝ := 1 - 3 * Fs k - k * Fs k ^ 2

/-- Reference targets of the five consecutive blocks of `W_slot`: stock slot, backups, anchor
host, payment shell, base. -/
noncomputable def topTgt (vW : ℝ) (k : ℕ) : Fin 5 → ℝ :=
  fun i => vW * ![Fs k, k * Fs k ^ 2, Fs k, Fs k, betaBase k] i

/-- `2 y^b ≤ y^a` for `0 < y ≤ 1/1000` and `a < b`. -/
lemma two_pow_le {y : ℝ} (h0 : 0 < y) (h1 : y ≤ 1 / 1000) {a b : ℕ} (hab : a < b) :
    2 * y ^ b ≤ y ^ a := by
  have e : y ^ b = y ^ a * y ^ (b - a) := by rw [← pow_add]; congr 1; omega
  have h2 : y ^ (b - a) ≤ y := pow_le_of_le_one h0.le (by linarith) (by omega)
  have h3 : 0 < y ^ a := pow_pos h0 a
  rw [e]
  nlinarith

/-- `c y^b ≤ y^a` for `0 < y ≤ 1/1000`, `a < b` and `0 ≤ c ≤ 1000`. -/
lemma c_pow_le {y : ℝ} (h0 : 0 < y) (h1 : y ≤ 1 / 1000) {a b : ℕ} (hab : a < b) {c : ℝ}
    (hc0 : 0 ≤ c) (hc : c ≤ 1000) : c * y ^ b ≤ y ^ a := by
  have e : y ^ b = y ^ a * y ^ (b - a) := by rw [← pow_add]; congr 1; omega
  have h2 : y ^ (b - a) ≤ y := pow_le_of_le_one h0.le (by linarith) (by omega)
  have h3 : 0 < y ^ a := pow_pos h0 a
  rw [e]
  have h4 : c * y ^ (b - a) ≤ 1 := by nlinarith
  nlinarith

lemma att_core {y : ℝ} (h0 : 0 < y) (h1 : y ≤ 1 / 1000) {p r : ℕ} (hr : 3 < r) :
    2 * (y ^ p * y ^ r) / y ^ p ≤ y ^ 3 / 16 := by
  have hp : 0 < y ^ p := pow_pos h0 p
  rw [mul_comm (y ^ p), ← mul_assoc, mul_div_assoc, div_self hp.ne', mul_one]
  have := c_pow_le h0 h1 hr (c := 32) (by norm_num) (by norm_num)
  linarith

section Numerics

variable {k : ℕ} (hk : 1 ≤ k)
include hk

lemma y_pos : 0 < (1000 * (k : ℝ))⁻¹ := by
  have : (1 : ℝ) ≤ k := by exact_mod_cast hk
  positivity

lemma y_le : (1000 * (k : ℝ))⁻¹ ≤ 1 / 1000 := by
  have : (1 : ℝ) ≤ k := by exact_mod_cast hk
  rw [inv_le_comm₀ (by positivity) (by norm_num)]
  simp only [one_div, inv_inv]
  linarith

omit hk in
lemma Fs_eq : Fs k = (1000 * (k : ℝ))⁻¹ ^ 3 := by
  unfold Fs; rw [stockSlotValF_eq_inv_cube, inv_pow]

omit hk in
lemma discGap_eq_pow : OracleLastEnclosed.discGap k = (1000 * (k : ℝ))⁻¹ ^ 18000 := by
  unfold OracleLastEnclosed.discGap
  rw [inv_pow]
  rfl

lemma Fs_pos : 0 < Fs k := by rw [Fs_eq]; exact pow_pos (y_pos hk) 3

lemma k_mul_y : (k : ℝ) * (1000 * (k : ℝ))⁻¹ = 1 / 1000 := by
  have : (0 : ℝ) < k := by exact_mod_cast hk
  field_simp

lemma k_mul_Fs_le : (k : ℝ) * Fs k ≤ 1 / 1000 := by
  rw [Fs_eq]
  have h0 := y_pos hk
  have h1 := y_le hk
  have h2 : (1000 * (k : ℝ))⁻¹ ^ 3 ≤ (1000 * (k : ℝ))⁻¹ := pow_le_of_le_one h0.le (by linarith)
    (by norm_num)
  have h3 := k_mul_y hk
  have hk0 : (0 : ℝ) ≤ k := by positivity
  nlinarith [mul_le_mul_of_nonneg_left h2 hk0]

lemma Fs_le : Fs k ≤ 1 / 1000 := by
  have h := k_mul_Fs_le hk
  have hF := Fs_pos hk
  have : (1 : ℝ) ≤ k := by exact_mod_cast hk
  nlinarith

lemma k_cube_Fs : (k : ℝ) ^ 3 * Fs k = 1 / 1000 ^ 3 := by
  rw [Fs_eq, ← mul_pow, k_mul_y hk]; norm_num

lemma betaBase_ge : 1 / 2 ≤ betaBase k := by
  unfold betaBase
  have h1 := Fs_le hk
  have h2 := k_mul_Fs_le hk
  have h0 := Fs_pos hk
  have h3 : (k : ℝ) * Fs k ^ 2 ≤ Fs k / 1000 := by
    rw [sq, ← mul_assoc]; nlinarith
  linarith

lemma tau0_le_Fs : tau_0_tol TK.T_trial k ≤ Fs k := by
  rw [tau0_eq, Fs_eq, one_div, ← inv_pow]
  exact pow_le_pow_of_le_one (y_pos hk).le ((y_le hk).trans (by norm_num)) (by norm_num)

/-- The subsidies of the base block fit: `k³ (τ₀ + 4F) ≤ β`. -/
lemma cube_base_fit : (k : ℝ) ^ 3 * (tau_0_tol TK.T_trial k + 4 * Fs k) ≤ betaBase k := by
  have h1 := tau0_le_Fs hk
  have h2 := k_cube_Fs hk
  have h3 := betaBase_ge hk
  have hk3 : (0 : ℝ) ≤ (k : ℝ) ^ 3 := by positivity
  have : (k : ℝ) ^ 3 * (tau_0_tol TK.T_trial k + 4 * Fs k) ≤ (k : ℝ) ^ 3 * (5 * Fs k) :=
    mul_le_mul_of_nonneg_left (by linarith) hk3
  have h4 : (k : ℝ) ^ 3 * (5 * Fs k) = 5 / 1000 ^ 3 := by rw [mul_left_comm, h2]; ring
  linarith

lemma topTgt_nonneg {vW : ℝ} (hvW : 0 ≤ vW) (i : Fin 5) : 0 ≤ topTgt vW k i := by
  have h0 := (Fs_pos hk).le
  have hb := betaBase_ge hk
  unfold topTgt
  fin_cases i <;> simp <;> positivity

omit hk in
lemma topTgt_sum (vW : ℝ) : ∑ i, topTgt vW k i = vW := by
  rw [Fin.sum_univ_five]
  simp [topTgt, betaBase]
  ring

/-- `2 discGap ≤ F`. -/
lemma two_discGap_le_Fs : 2 * OracleLastEnclosed.discGap k ≤ Fs k := by
  rw [discGap_eq_pow, Fs_eq]
  exact two_pow_le (y_pos hk) (y_le hk) (by norm_num)

/-- A deviation of `δ_raw` in stock-bank units is a deviation of at least `2 discGap` in
working-slot units: `2 discGap ≤ δ_raw F`. -/
lemma two_discGap_le_delta_Fs :
    2 * OracleLastEnclosed.discGap k ≤ OracleLastStep1.lastDelta k * Fs k := by
  have hD : OracleLastStep1.lastDelta k = (1000 * (k : ℝ))⁻¹ ^ (83 * 100) := by
    unfold OracleLastStep1.lastDelta OracleLastStep1.xBase
    rw [← pow_mul]
  rw [discGap_eq_pow, Fs_eq, hD, ← pow_add]
  exact two_pow_le (y_pos hk) (y_le hk) (by norm_num)

lemma delta_le_half_Fs : OracleLastStep1.lastDelta k ≤ Fs k / 2 := by
  have hD : OracleLastStep1.lastDelta k = (1000 * (k : ℝ))⁻¹ ^ (83 * 100) := by
    unfold OracleLastStep1.lastDelta OracleLastStep1.xBase
    rw [← pow_mul]
  rw [hD, Fs_eq]
  have := c_pow_le (y_pos hk) (y_le hk) (a := 3) (b := 83 * 100) (by norm_num) (c := 2)
    (by norm_num) (by norm_num)
  generalize (1000 * (k : ℝ))⁻¹ ^ (83 * 100) = A at this ⊢
  generalize (1000 * (k : ℝ))⁻¹ ^ 3 = B at this ⊢
  linarith

/-- The cutoff attainer's reserve bound `2 δ_raw / q` is at most `F / 16`. -/
lemma att_bound_le : 2 * OracleLastStep1.lastDelta k / OracleLastStep1.lastQ k ≤ Fs k / 16 := by
  have hD : OracleLastStep1.lastDelta k =
      (1000 * (k : ℝ))⁻¹ ^ (83 * 6) * (1000 * (k : ℝ))⁻¹ ^ (83 * 94) := by
    unfold OracleLastStep1.lastDelta OracleLastStep1.xBase
    rw [← pow_mul, ← pow_add]
  have hQ : OracleLastStep1.lastQ k = (1000 * (k : ℝ))⁻¹ ^ (83 * 6) := by
    unfold OracleLastStep1.lastQ OracleLastStep1.xBase
    rw [← pow_mul]
  rw [hD, hQ, Fs_eq]
  exact att_core (y_pos hk) (y_le hk) (by norm_num)

lemma eight_discGap_le_Fs_sq : 8 * OracleLastEnclosed.discGap k ≤ Fs k ^ 2 := by
  rw [discGap_eq_pow, Fs_eq, ← pow_mul]
  exact c_pow_le (y_pos hk) (y_le hk) (by norm_num) (by norm_num) (by norm_num)

end Numerics

/-- A row valuing the reserve at least `F/2` and a cutoff attainer valuing it at most `F/16`
(in stock-bank units) differ by at least `discGap` in working-slot units. -/
lemma excess_transfer {b₀ ba β₀ βa F dG D : ℝ} (hF : 0 < F) (hb₀ : F / 2 ≤ b₀)
    (hba : ba ≤ D) (hD : D ≤ F / 16) (hβ₀ : |β₀ - F| < dG)
    (hβa : |βa - F| < dG) (h2 : 2 * dG ≤ F) (h8 : 8 * dG ≤ F ^ 2) :
    dG ≤ |b₀ * β₀ - ba * βa| := by
  have hβ₀' := (abs_lt.mp hβ₀).1
  have hβa' := (abs_lt.mp hβa).2
  have hdG : 0 ≤ dG := le_trans (abs_nonneg _) hβ₀.le
  have hβ₀l : F / 2 ≤ β₀ := by linarith
  have hβau : βa ≤ 3 * F / 2 := by linarith
  have hβa0 : 0 ≤ βa := by linarith [(abs_lt.mp hβa).1]
  have e1 : F / 2 * (F / 2) ≤ b₀ * β₀ := mul_le_mul hb₀ hβ₀l (by positivity) (by linarith)
  have e2 : ba * βa ≤ F / 16 * (3 * F / 2) := mul_le_mul (hba.trans hD) hβau hβa0 (by positivity)
  refine le_trans ?_ (le_abs_self _)
  nlinarith


/-! ## Part 6: The physical fine layout -/

/-- `f` partitions the slot `S`. -/
def IsPart {ι : Type} (S : CakeSlot) (f : ι → CakeSlot) : Prop :=
  (∀ i, (f i).toSet ⊆ S.toSet) ∧ (Pairwise fun i j => Disjoint (f i).toSet (f j).toSet) ∧
    (⋃ i, (f i).toSet) = S.toSet

lemma isPart_of_consecutive {m : ℕ} {hm : 1 ≤ m} {S : CakeSlot} {f : Fin m → CakeSlot}
    (h : IsConsecutiveShellPartition hm S f) (hU : (⋃ i, (f i).toSet) = S.toSet) : IsPart S f :=
  ⟨h.subset_shell, h.pairwise_disjoint, hU⟩

/-- The pieces of the fine layout: five consecutive blocks of `W_slot` (stock slot, backups,
anchor host, payment shell, base), the backups, the shell grants, the arms `X, Y` and the
reserve `C` inside the stock slot, the depot, and the shell order (depot first). -/
structure Pieces (k : ℕ) where
  top : Fin 5 → CakeSlot
  bk : Fin k → CakeSlot
  shG : Fin k → CakeSlot
  X : CakeSlot
  Y : CakeSlot
  C : Option CakeSlot
  d₀ : Fin k
  ord : Fin k ≃ Fin k

namespace Pieces

variable {k : ℕ} (L : Pieces k)

/-- What is left of the stock slot after removing `X`, `Y` and `C`. -/
def lo : List CakeSlot := subtractAll [L.top 0] ([L.X, L.Y] ++ L.C.toList)

/-- The reserve as a set. -/
def Cset : Set ℝ := TK.slotListSet L.C.toList

open Classical in
/-- Fixed holdings of title `t`: its shell grant, its backup, and at the depot the anchor host,
the rest of the stock slot and the two arms. -/
noncomputable def fixL (t : Fin k) : List CakeSlot :=
  [L.shG (L.ord.symm t)] ++ (if t = L.d₀ then L.top 2 :: L.lo else []) ++ [L.bk t] ++
    (if t = L.d₀ then [L.X, L.Y] else [])

/-- Holdings of title `t` with base grant `bg t`. -/
noncomputable def hold (bg : Fin k → CakeSlot) (t : Fin k) : List CakeSlot := bg t :: L.fixL t

open Classical in
/-- The bases of the exchange layout. -/
noncomputable def base (bg : Fin k → CakeSlot) (t : Fin k) : List CakeSlot :=
  [bg t, L.shG (L.ord.symm t)] ++ (if t = L.d₀ then L.top 2 :: L.lo else [])

/-- The exchange layout: bases, backups, the depot and the arms `X, Y` as whole hosts. -/
noncomputable def hosts (bg : Fin k → CakeSlot) : OracleLastStep2.ExchangeHosts k :=
  ⟨L.base bg, L.bk, L.d₀, [], L.X, [], L.Y⟩

/-- Physical hypotheses of the fixed pieces of a layout of `W`. -/
structure Valid0 (W : CakeSlot) : Prop where
  top : IsPart W L.top
  bk : IsPart (L.top 1) L.bk
  sh : IsPart (L.top 3) L.shG
  X_sub : L.X.toSet ⊆ (L.top 0).toSet
  Y_sub : L.Y.toSet ⊆ (L.top 0).toSet
  C_sub : L.Cset ⊆ (L.top 0).toSet
  XY : Disjoint L.X.toSet L.Y.toSet
  XC : Disjoint L.X.toSet L.Cset
  YC : Disjoint L.Y.toSet L.Cset

/-- Physical hypotheses of a layout of `W` with base grants `bg`. -/
structure Valid (W : CakeSlot) (bg : Fin k → CakeSlot) : Prop extends L.Valid0 W where
  bg : IsPart (L.top 4) bg

variable {L} {W : CakeSlot} {bg : Fin k → CakeSlot}

lemma lo_set : TK.slotListSet L.lo = (L.top 0).toSet \ (L.X.toSet ∪ L.Y.toSet ∪ L.Cset) := by
  unfold lo Cset
  rw [subtractAll_set, TK.slotListSet_singleton, TK.slotListSet_append, TK.slotListSet_cons,
    TK.slotListSet_singleton, Set.union_assoc]

lemma lo_pw : OracleLastStep2.SlotsDisjoint L.lo :=
  subtractAll_pw (List.pairwise_singleton _ _) _

lemma lo_length : L.lo.length ≤ 8 := by
  unfold lo
  rw [subtractAll_length]
  rcases L.C with _ | c <;> simp

lemma lo_sub : TK.slotListSet L.lo ⊆ (L.top 0).toSet := by
  rw [lo_set]; exact Set.sdiff_subset

lemma lo_X : Disjoint (TK.slotListSet L.lo) L.X.toSet := by
  rw [lo_set, Set.disjoint_left]
  intro x hx hX; exact hx.2 (Or.inl (Or.inl hX))

lemma lo_Y : Disjoint (TK.slotListSet L.lo) L.Y.toSet := by
  rw [lo_set, Set.disjoint_left]
  intro x hx hY; exact hx.2 (Or.inl (Or.inr hY))

lemma lo_C : Disjoint (TK.slotListSet L.lo) L.Cset := by
  rw [lo_set, Set.disjoint_left]
  intro x hx hC; exact hx.2 (Or.inr hC)

open Classical in
lemma ite_set (p : Prop) [Decidable p] (A : List CakeSlot) :
    TK.slotListSet (if p then A else []) = if p then TK.slotListSet A else ∅ := by
  split_ifs <;> simp

lemma ite_sub (p : Prop) [Decidable p] {A B : Set ℝ} (h : A ⊆ B) :
    (if p then A else ∅) ⊆ B := by
  split_ifs
  · exact h
  · exact Set.empty_subset _

/-- The depot extras `top 2 :: lo` lie in blocks `0` and `2`. -/
lemma depot_sub : TK.slotListSet (L.top 2 :: L.lo) ⊆ (L.top 2).toSet ∪ (L.top 0).toSet := by
  rw [TK.slotListSet_cons]
  exact Set.union_subset_union le_rfl lo_sub

lemma base_set (bg : Fin k → CakeSlot) (t : Fin k) :
    TK.slotListSet (L.base bg t) = (bg t).toSet ∪ (L.shG (L.ord.symm t)).toSet ∪
      (if t = L.d₀ then TK.slotListSet (L.top 2 :: L.lo) else ∅) := by
  classical
  unfold base
  rw [TK.slotListSet_append, TK.slotListSet_cons, TK.slotListSet_singleton, ite_set,
    Set.union_assoc]

namespace Valid0

variable (hv : L.Valid0 W)
include hv

lemma R_disj {i j : Fin 5} (hij : i ≠ j) : Disjoint (L.top i).toSet (L.top j).toSet :=
  hv.top.2.1 hij

lemma disj_R {A B : Set ℝ} {i j : Fin 5} (hij : i ≠ j) (hA : A ⊆ (L.top i).toSet)
    (hB : B ⊆ (L.top j).toSet) : Disjoint A B :=
  (hv.R_disj hij).mono hA hB

lemma depot_pw : OracleLastStep2.SlotsDisjoint (L.top 2 :: L.lo) :=
  OracleLastStep2.slotsDisjoint_cons lo_pw
    ((hv.R_disj (by decide : (2 : Fin 5) ≠ 0)).mono_right lo_sub)

lemma fixL_pw (t : Fin k) : OracleLastStep2.SlotsDisjoint (L.fixL t) := by
  classical
  unfold fixL
  have hD : TK.slotListSet (if t = L.d₀ then L.top 2 :: L.lo else []) ⊆
      (L.top 2).toSet ∪ (L.top 0).toSet := by
    rw [ite_set]; exact ite_sub _ depot_sub
  have hXY : TK.slotListSet (if t = L.d₀ then [L.X, L.Y] else []) ⊆ L.X.toSet ∪ L.Y.toSet := by
    rw [ite_set]
    refine ite_sub _ ?_
    rw [TK.slotListSet_cons, TK.slotListSet_singleton]
  refine OracleLastStep2.slotsDisjoint_append
    (OracleLastStep2.slotsDisjoint_append
      (OracleLastStep2.slotsDisjoint_append (List.pairwise_singleton _ _) ?_ ?_)
      (List.pairwise_singleton _ _) ?_) ?_ ?_
  · split_ifs
    · exact hv.depot_pw
    · exact List.Pairwise.nil
  · rw [TK.slotListSet_singleton]
    refine Disjoint.mono_right hD (Disjoint.union_right ?_ ?_)
    · exact hv.disj_R (by decide : (3 : Fin 5) ≠ 2) (hv.sh.1 _) le_rfl
    · exact hv.disj_R (by decide : (3 : Fin 5) ≠ 0) (hv.sh.1 _) le_rfl
  · rw [TK.slotListSet_append, TK.slotListSet_singleton, TK.slotListSet_singleton]
    refine Disjoint.union_left ?_ (Disjoint.mono_left hD (Disjoint.union_left ?_ ?_))
    · exact hv.disj_R (by decide : (3 : Fin 5) ≠ 1) (hv.sh.1 _) (hv.bk.1 t)
    · exact hv.disj_R (by decide : (2 : Fin 5) ≠ 1) le_rfl (hv.bk.1 t)
    · exact hv.disj_R (by decide : (0 : Fin 5) ≠ 1) le_rfl (hv.bk.1 t)
  · split_ifs
    · exact List.pairwise_pair.mpr hv.XY
    · exact List.Pairwise.nil
  · rw [TK.slotListSet_append, TK.slotListSet_append, TK.slotListSet_singleton,
      TK.slotListSet_singleton]
    refine Disjoint.mono_right hXY ?_
    have hXY0 : L.X.toSet ∪ L.Y.toSet ⊆ (L.top 0).toSet := Set.union_subset hv.X_sub hv.Y_sub
    refine Disjoint.union_left (Disjoint.union_left ?_ ?_) ?_
    · exact hv.disj_R (by decide : (3 : Fin 5) ≠ 0) (hv.sh.1 _) hXY0
    · rw [ite_set]
      split_ifs
      · rw [TK.slotListSet_cons]
        refine Disjoint.union_left
          (hv.disj_R (by decide : (2 : Fin 5) ≠ 0) le_rfl hXY0) ?_
        exact Disjoint.union_right lo_X lo_Y
      · exact Set.empty_disjoint _
    · exact hv.disj_R (by decide : (1 : Fin 5) ≠ 0) (hv.bk.1 t) hXY0

/-- The fixed holdings avoid the base block. -/
lemma fixL_sub (t : Fin k) :
    TK.slotListSet (L.fixL t) ⊆ W.toSet \ (L.top 4).toSet := by
  classical
  have hR : ∀ i : Fin 5, i ≠ 4 → (L.top i).toSet ⊆ W.toSet \ (L.top 4).toSet := fun i hi =>
    Set.subset_sdiff.mpr ⟨hv.top.1 i, hv.R_disj hi⟩
  unfold fixL
  rw [TK.slotListSet_append, TK.slotListSet_append, TK.slotListSet_append,
    TK.slotListSet_singleton, TK.slotListSet_singleton, ite_set, ite_set]
  refine Set.union_subset (Set.union_subset (Set.union_subset ?_ ?_) ?_) ?_
  · exact (hv.sh.1 _).trans (hR 3 (by decide))
  · refine ite_sub _ (depot_sub.trans (Set.union_subset (hR 2 (by decide)) (hR 0 (by decide))))
  · exact (hv.bk.1 t).trans (hR 1 (by decide))
  · refine ite_sub _ ?_
    rw [TK.slotListSet_cons, TK.slotListSet_singleton]
    exact Set.union_subset (hv.X_sub.trans (hR 0 (by decide))) (hv.Y_sub.trans (hR 0 (by decide)))

end Valid0

namespace Valid

variable (hv : L.Valid W bg)
include hv

lemma R_disj {i j : Fin 5} (hij : i ≠ j) : Disjoint (L.top i).toSet (L.top j).toSet :=
  hv.toValid0.R_disj hij

lemma sub_R (i : Fin 5) : (L.top i).toSet ⊆ W.toSet := hv.top.1 i

lemma depot_pw : OracleLastStep2.SlotsDisjoint (L.top 2 :: L.lo) := hv.toValid0.depot_pw

lemma base_pw (t : Fin k) : OracleLastStep2.SlotsDisjoint (L.base bg t) := by
  classical
  unfold base
  refine OracleLastStep2.slotsDisjoint_append ?_ ?_ ?_
  · refine List.pairwise_pair.mpr ?_
    exact ((hv.R_disj (by decide : (4 : Fin 5) ≠ 3)).mono (hv.bg.1 t) (hv.sh.1 _))
  · split_ifs
    · exact hv.depot_pw
    · exact List.Pairwise.nil
  · rw [TK.slotListSet_cons, TK.slotListSet_singleton, ite_set]
    refine Disjoint.mono_right (ite_sub _ depot_sub) ?_
    refine Disjoint.union_left ?_ ?_
    · exact Disjoint.union_right
        ((hv.R_disj (by decide : (4 : Fin 5) ≠ 2)).mono_left (hv.bg.1 t))
        ((hv.R_disj (by decide : (4 : Fin 5) ≠ 0)).mono_left (hv.bg.1 t))
    · exact Disjoint.union_right
        ((hv.R_disj (by decide : (3 : Fin 5) ≠ 2)).mono_left (hv.sh.1 _))
        ((hv.R_disj (by decide : (3 : Fin 5) ≠ 0)).mono_left (hv.sh.1 _))


lemma disj_R {A B : Set ℝ} {i j : Fin 5} (hij : i ≠ j) (hA : A ⊆ (L.top i).toSet)
    (hB : B ⊆ (L.top j).toSet) : Disjoint A B :=
  (hv.R_disj hij).mono hA hB

lemma base_sub (t : Fin k) : TK.slotListSet (L.base bg t) ⊆
    (L.top 4).toSet ∪ (L.top 3).toSet ∪ ((L.top 2).toSet ∪ (L.top 0).toSet) := by
  classical
  rw [base_set]
  exact Set.union_subset_union (Set.union_subset_union (hv.bg.1 t) (hv.sh.1 _))
    (ite_sub _ depot_sub)

/-- Everything but the backups and the arms avoids block `1`. -/
lemma base_disj_R1 (t : Fin k) : Disjoint (TK.slotListSet (L.base bg t)) (L.top 1).toSet := by
  refine Disjoint.mono_left (hv.base_sub t) ?_
  refine Disjoint.union_left (Disjoint.union_left ?_ ?_) (Disjoint.union_left ?_ ?_) <;>
    exact hv.R_disj (by decide)

lemma base_disj_arm {Z : Set ℝ} (hZ : Z ⊆ (L.top 0).toSet)
    (hlo : Disjoint (TK.slotListSet L.lo) Z) (t : Fin k) :
    Disjoint (TK.slotListSet (L.base bg t)) Z := by
  classical
  rw [base_set]
  refine Disjoint.union_left (Disjoint.union_left ?_ ?_) ?_
  · exact hv.disj_R (by decide : (4 : Fin 5) ≠ 0) (hv.bg.1 t) hZ
  · exact hv.disj_R (by decide : (3 : Fin 5) ≠ 0) (hv.sh.1 _) hZ
  · split_ifs
    · rw [TK.slotListSet_cons]
      exact Disjoint.union_left (hv.disj_R (by decide : (2 : Fin 5) ≠ 0) le_rfl hZ) hlo
    · exact Set.empty_disjoint _

lemma base_cross : Pairwise fun t₁ t₂ : Fin k =>
    Disjoint (TK.slotListSet (L.base bg t₁)) (TK.slotListSet (L.base bg t₂)) := by
  classical
  intro t₁ t₂ hne
  rw [base_set, base_set]
  have hord : L.ord.symm t₁ ≠ L.ord.symm t₂ := fun h => hne (L.ord.symm.injective h)
  have hD : ∀ t, (if t = L.d₀ then TK.slotListSet (L.top 2 :: L.lo) else ∅) ⊆
      (L.top 2).toSet ∪ (L.top 0).toSet := fun t => ite_sub _ depot_sub
  have h4D : ∀ t t', Disjoint (bg t).toSet
      (if t' = L.d₀ then TK.slotListSet (L.top 2 :: L.lo) else ∅) := fun t t' =>
    Disjoint.mono_right (hD t') (Disjoint.union_right
      (hv.disj_R (by decide : (4 : Fin 5) ≠ 2) (hv.bg.1 t) le_rfl)
      (hv.disj_R (by decide : (4 : Fin 5) ≠ 0) (hv.bg.1 t) le_rfl))
  have h3D : ∀ t t', Disjoint (L.shG (L.ord.symm t)).toSet
      (if t' = L.d₀ then TK.slotListSet (L.top 2 :: L.lo) else ∅) := fun t t' =>
    Disjoint.mono_right (hD t') (Disjoint.union_right
      (hv.disj_R (by decide : (3 : Fin 5) ≠ 2) (hv.sh.1 _) le_rfl)
      (hv.disj_R (by decide : (3 : Fin 5) ≠ 0) (hv.sh.1 _) le_rfl))
  refine Disjoint.union_left (Disjoint.union_left ?_ ?_) ?_
  · refine Disjoint.union_right (Disjoint.union_right (hv.bg.2.1 hne) ?_) (h4D _ _)
    exact hv.disj_R (by decide : (4 : Fin 5) ≠ 3) (hv.bg.1 t₁) (hv.sh.1 _)
  · refine Disjoint.union_right (Disjoint.union_right ?_ (hv.sh.2.1 hord)) (h3D _ _)
    exact hv.disj_R (by decide : (3 : Fin 5) ≠ 4) (hv.sh.1 _) (hv.bg.1 t₂)
  · refine Disjoint.union_right (Disjoint.union_right (h4D _ _).symm (h3D _ _).symm) ?_
    by_cases h1 : t₁ = L.d₀
    · have h2 : ¬ t₂ = L.d₀ := fun h2 => hne (h1.trans h2.symm)
      rw [ite_eq_right h2]; exact Set.disjoint_empty _
    · rw [ite_eq_right h1]; exact Set.empty_disjoint _

omit hv in
lemma piece_set (i : Fin k ⊕ Fin 4) :
    TK.slotListSet ((L.hosts bg).piece i) =
      match i with
      | .inl t => (L.bk t).toSet
      | .inr j => ![∅, L.X.toSet, ∅, L.Y.toSet] j := by
  rcases i with t | j
  · simp [OracleLastStep2.ExchangeHosts.piece, hosts]
  · fin_cases j <;> simp [OracleLastStep2.ExchangeHosts.piece, hosts]

omit hv in
lemma piece_pw (i : Fin k ⊕ Fin 4) : OracleLastStep2.SlotsDisjoint ((L.hosts bg).piece i) := by
  rcases i with t | j
  · exact List.pairwise_singleton _ _
  · fin_cases j <;> simp [OracleLastStep2.ExchangeHosts.piece, hosts,
      OracleLastStep2.SlotsDisjoint]

lemma piece_cross : Pairwise fun i₁ i₂ : Fin k ⊕ Fin 4 =>
    Disjoint (TK.slotListSet ((L.hosts bg).piece i₁))
      (TK.slotListSet ((L.hosts bg).piece i₂)) := by
  intro i₁ i₂ hne
  rw [piece_set, piece_set]
  rcases i₁ with t₁ | j₁ <;> rcases i₂ with t₂ | j₂
  · exact hv.bk.2.1 fun h => hne (by rw [h])
  · fin_cases j₂ <;> simp
    · exact hv.disj_R (by decide : (1 : Fin 5) ≠ 0) (hv.bk.1 t₁) hv.X_sub
    · exact hv.disj_R (by decide : (1 : Fin 5) ≠ 0) (hv.bk.1 t₁) hv.Y_sub
  · fin_cases j₁ <;> simp
    · exact hv.disj_R (by decide : (0 : Fin 5) ≠ 1) hv.X_sub (hv.bk.1 t₂)
    · exact hv.disj_R (by decide : (0 : Fin 5) ≠ 1) hv.Y_sub (hv.bk.1 t₂)
  · fin_cases j₁ <;> fin_cases j₂ <;> simp at hne ⊢
    · exact hv.XY
    · exact hv.XY.symm

lemma base_piece (t : Fin k) (i : Fin k ⊕ Fin 4) :
    Disjoint (TK.slotListSet (L.base bg t)) (TK.slotListSet ((L.hosts bg).piece i)) := by
  rw [piece_set]
  rcases i with t' | j
  · exact (hv.base_disj_R1 t).mono_right (hv.bk.1 t')
  · fin_cases j <;> simp
    · exact hv.base_disj_arm hv.X_sub lo_X t
    · exact hv.base_disj_arm hv.Y_sub lo_Y t


lemma C_sub_W : L.Cset ⊆ W.toSet := hv.C_sub.trans (hv.sub_R 0)

lemma piece_sub_W (i : Fin k ⊕ Fin 4) : TK.slotListSet ((L.hosts bg).piece i) ⊆ W.toSet := by
  rw [piece_set]
  rcases i with t | j
  · exact (hv.bk.1 t).trans (hv.sub_R 1)
  · fin_cases j <;> simp
    · exact hv.X_sub.trans (hv.sub_R 0)
    · exact hv.Y_sub.trans (hv.sub_R 0)

lemma piece_disj_C (i : Fin k ⊕ Fin 4) : Disjoint (TK.slotListSet ((L.hosts bg).piece i)) L.Cset := by
  rw [piece_set]
  rcases i with t | j
  · exact hv.disj_R (by decide : (1 : Fin 5) ≠ 0) (hv.bk.1 t) hv.C_sub
  · fin_cases j <;> simp
    · exact hv.XC
    · exact hv.YC

lemma base_sub_W (t : Fin k) : TK.slotListSet (L.base bg t) ⊆ W.toSet := by
  refine (hv.base_sub t).trans ?_
  refine Set.union_subset (Set.union_subset (hv.sub_R 4) (hv.sub_R 3))
    (Set.union_subset (hv.sub_R 2) (hv.sub_R 0))

/-- The bases and the movable pieces cover `W \ C`. -/
lemma cover : (⋃ t, TK.slotListSet (L.base bg t)) ∪
    (⋃ i, TK.slotListSet ((L.hosts bg).piece i)) = W.toSet \ L.Cset := by
  classical
  apply Set.Subset.antisymm
  · refine Set.union_subset (Set.iUnion_subset fun t => ?_) (Set.iUnion_subset fun i => ?_)
    · exact Set.subset_sdiff.mpr ⟨hv.base_sub_W t, hv.base_disj_arm hv.C_sub lo_C t⟩
    · exact Set.subset_sdiff.mpr ⟨hv.piece_sub_W i, hv.piece_disj_C i⟩
  · rintro x ⟨hxW, hxC⟩
    rw [← hv.top.2.2] at hxW
    obtain ⟨i, hxi⟩ := Set.mem_iUnion.mp hxW
    have hbase : ∀ t, x ∈ TK.slotListSet (L.base bg t) →
        x ∈ (⋃ t, TK.slotListSet (L.base bg t)) ∪
          (⋃ i, TK.slotListSet ((L.hosts bg).piece i)) :=
      fun t h => Or.inl (Set.mem_iUnion.mpr ⟨t, h⟩)
    have hpiece : ∀ i, x ∈ TK.slotListSet ((L.hosts bg).piece i) →
        x ∈ (⋃ t, TK.slotListSet (L.base bg t)) ∪
          (⋃ i, TK.slotListSet ((L.hosts bg).piece i)) :=
      fun i h => Or.inr (Set.mem_iUnion.mpr ⟨i, h⟩)
    have hdep : x ∈ TK.slotListSet (L.top 2 :: L.lo) → x ∈ TK.slotListSet (L.base bg L.d₀) := by
      intro h
      rw [base_set, ite_eq_left rfl]
      exact Or.inr h
    fin_cases i
    · by_cases hX : x ∈ L.X.toSet
      · exact hpiece (.inr 1) (by rw [piece_set]; simpa using hX)
      by_cases hY : x ∈ L.Y.toSet
      · exact hpiece (.inr 3) (by rw [piece_set]; simpa using hY)
      refine hbase L.d₀ (hdep ?_)
      rw [TK.slotListSet_cons, lo_set]
      refine Or.inr ⟨hxi, ?_⟩
      rintro ((h | h) | h)
      · exact hX h
      · exact hY h
      · exact hxC h
    · change x ∈ (L.top 1).toSet at hxi
      rw [← hv.bk.2.2] at hxi
      obtain ⟨t, ht⟩ := Set.mem_iUnion.mp hxi
      exact hpiece (.inl t) (by rw [piece_set]; exact ht)
    · refine hbase L.d₀ (hdep ?_)
      rw [TK.slotListSet_cons]
      exact Or.inl hxi
    · change x ∈ (L.top 3).toSet at hxi
      rw [← hv.sh.2.2] at hxi
      obtain ⟨p, hp⟩ := Set.mem_iUnion.mp hxi
      refine hbase (L.ord p) ?_
      rw [base_set, Equiv.symm_apply_apply]
      exact Or.inl (Or.inr hp)
    · change x ∈ (L.top 4).toSet at hxi
      rw [← hv.bg.2.2] at hxi
      obtain ⟨t, ht⟩ := Set.mem_iUnion.mp hxi
      refine hbase t ?_
      rw [base_set]
      exact Or.inl (Or.inl ht)

/-- The exchange layout is physically valid on `W \ C` (the hypothesis of
`OracleLastStep2.exchangeHosts_install`). -/
theorem piecesValid :
    OracleLastStep2.PiecesValid (W.toSet \ L.Cset) (L.hosts bg).base (L.hosts bg).piece where
  base_disj := hv.base_pw
  base_cross := hv.base_cross
  piece_disj := piece_pw
  piece_cross := hv.piece_cross
  base_piece := hv.base_piece
  cover := hv.cover

omit hv in
lemma hold_eq (t : Fin k) :
    L.hold bg t = L.base bg t ++ [L.bk t] ++ (if t = L.d₀ then [L.X, L.Y] else []) := by
  classical
  unfold hold fixL base
  split_ifs <;> simp

lemma hold_pw (t : Fin k) : OracleLastStep2.SlotsDisjoint (L.hold bg t) := by
  classical
  rw [hold_eq]
  have hbk := hv.base_piece t (.inl t)
  rw [piece_set] at hbk
  refine OracleLastStep2.slotsDisjoint_append
    (OracleLastStep2.slotsDisjoint_append (hv.base_pw t) (List.pairwise_singleton _ _)
      (by rw [TK.slotListSet_singleton]; exact hbk)) ?_ ?_
  · split_ifs
    · exact List.pairwise_pair.mpr hv.XY
    · exact List.Pairwise.nil
  · rw [TK.slotListSet_append, TK.slotListSet_singleton]
    split_ifs
    · rw [TK.slotListSet_cons, TK.slotListSet_singleton]
      refine Disjoint.union_left (Disjoint.union_right (hv.base_disj_arm hv.X_sub lo_X t)
        (hv.base_disj_arm hv.Y_sub lo_Y t)) (Disjoint.union_right ?_ ?_)
      · exact hv.disj_R (by decide : (1 : Fin 5) ≠ 0) (hv.bk.1 t) hv.X_sub
      · exact hv.disj_R (by decide : (1 : Fin 5) ≠ 0) (hv.bk.1 t) hv.Y_sub
    · simp

omit hv in
lemma hold_set (t : Fin k) :
    TK.slotListSet (L.hold bg t) =
      TK.slotListSet (OracleLastStep2.ownedHold (L.hosts bg).base (L.hosts bg).piece
        (L.hosts bg).own₀ t) := by
  classical
  rw [OracleLastStep2.slotListSet_ownedHold, hold_eq, TK.slotListSet_append,
    TK.slotListSet_append, TK.slotListSet_singleton, Set.union_assoc]
  congr 1
  ext x
  simp only [Set.mem_union, Set.mem_iUnion, exists_prop]
  constructor
  · rintro (h | h)
    · exact ⟨.inl t, rfl, by rw [piece_set]; exact h⟩
    · split_ifs at h with hd
      · rw [TK.slotListSet_cons, TK.slotListSet_singleton] at h
        rcases h with h | h
        · exact ⟨.inr 1, hd.symm, by rw [piece_set]; simpa using h⟩
        · exact ⟨.inr 3, hd.symm, by rw [piece_set]; simpa using h⟩
      · simp at h
  · rintro ⟨i, hi, hx⟩
    rw [piece_set] at hx
    rcases i with t' | j
    · change t' = t at hi
      subst hi
      exact Or.inl hx
    · change L.d₀ = t at hi
      subst hi
      right
      rw [ite_eq_left rfl, TK.slotListSet_cons, TK.slotListSet_singleton]
      fin_cases j <;> simp at hx ⊢
      · exact Or.inl hx
      · exact Or.inr hx

/-- The holdings and the reserve cover `W` (`EnclosedLevelOutcome` conventions). -/
theorem slotCover : SlotCover W (L.hold bg) L.C.toList where
  grants_pw := hv.hold_pw
  rest_pw := by rcases L.C with _ | c <;> simp
  grants_disj := by
    intro t₁ t₂ hne
    rw [hold_set, hold_set]
    exact OracleLastStep2.ownedHold_cross hv.piecesValid _ hne
  grants_rest_disj := by
    intro t
    rw [hold_set]
    have hsub : TK.slotListSet (OracleLastStep2.ownedHold (L.hosts bg).base (L.hosts bg).piece
        (L.hosts bg).own₀ t) ⊆ W.toSet \ L.Cset := by
      rw [← OracleLastStep2.ownedHold_cover hv.piecesValid (L.hosts bg).own₀]
      exact Set.subset_iUnion (fun t => TK.slotListSet (OracleLastStep2.ownedHold
        (L.hosts bg).base (L.hosts bg).piece (L.hosts bg).own₀ t)) t
    exact Set.disjoint_of_subset_left hsub Set.disjoint_sdiff_left
  cover := by
    simp_rw [hold_set]
    rw [OracleLastStep2.ownedHold_cover hv.piecesValid (L.hosts bg).own₀]
    exact Set.sdiff_union_of_subset hv.C_sub_W

lemma hold_sub (t : Fin k) {S : CakeSlot} (hS : S ∈ L.hold bg t) : S.toSet ⊆ W.toSet := by
  have h := (hv.slotCover.cover ▸ Set.subset_union_left :
    (⋃ b, TK.slotListSet (L.hold bg b)) ⊆ W.toSet)
  refine (Set.subset_iUnion (fun b => TK.slotListSet (L.hold bg b)) t).trans h |>.trans' ?_
  intro x hx
  simp only [TK.slotListSet, Set.mem_iUnion]
  exact ⟨S, hS, hx⟩

end Valid

lemma fixL_length (t : Fin k) : (L.fixL t).length ≤ 13 := by
  classical
  have := L.lo_length
  unfold fixL
  split_ifs
  · simp; omega
  · simp

lemma hold_length (bg : Fin k → CakeSlot) (t : Fin k) : (L.hold bg t).length ≤ 14 := by
  have := L.fixL_length t
  unfold hold
  simp only [List.length_cons]
  omega

end Pieces


/-! ## Part 7: Stock, arms and calibration on the stock slot -/

/-- The stock bank: the stock slot, read by each row's incoming reader. -/
noncomputable def stockBank (inp : EnclosedLevelInput n K k) (stk : CakeSlot) (sv : Fin k → ℝ) :
    EntranceBank n (Fin k) where
  bank := stk
  buyerIdx := inp.reader
  rawBankVal a := if 0 < sv a then sv a else 1
  hRawPos a := by
    split_ifs with h
    · exact h
    · exact one_pos

lemma stockBank_raw {stk : CakeSlot} {sv : Fin k → ℝ} (hpos : ∀ a, 0 < sv a) (a : Fin k) :
    (stockBank inp stk sv).rawBankVal a = sv a := by
  simp [stockBank, hpos a]

lemma stockBank_validFor {stk : CakeSlot} {sv : Fin k → ℝ}
    (hsv : ∀ a, sv a = inp.mval V a stk.toSet) (hpos : ∀ a, 0 < sv a) :
    (stockBank inp stk sv).ValidFor V := by
  intro a
  rw [stockBank_raw hpos, hsv]
  rfl

lemma stockBank_normVal {stk : CakeSlot} {sv : Fin k → ℝ} (hpos : ∀ a, 0 < sv a) (a : Fin k)
    (S : Set ℝ) : (stockBank inp stk sv).normVal V a S = inp.mval V a S / sv a := by
  unfold EntranceBank.normVal
  rw [stockBank_raw hpos]
  rfl

open Classical in
/-- A title with the fewest distinct incoming readers. -/
noncomputable def minClsTitle (inp : EnclosedLevelInput n K k) : Fin k :=
  if h : ∃ d : Fin k, ∀ l, ((inp.G.readers d).image inp.reader).card ≤
      ((inp.G.readers l).image inp.reader).card then Classical.choose h
  else inp.depot

open Classical in
/-- The depot: the inherited private depot, or a title with the fewest incoming readers. -/
noncomputable def depot₀ (inp : EnclosedLevelInput n K k) : Fin k :=
  if inp.IsPrivateTitle inp.depot then inp.depot else minClsTitle inp

/-- Stock parameters with one test pair (`m = 1`). -/
noncomputable def stockP (inp : EnclosedLevelInput n K k) (hk : 1 ≤ k) :
    StockParams (Fin k) (Fin k) :=
  OracleLastStep1.lastStockParams k 1 le_rfl hk inp.G inp.r_ref (depot₀ inp)

lemma card_image_le_one_of_private {t : Fin k} (ht : inp.IsPrivateTitle t) :
    ((inp.G.readers t).image inp.reader).card ≤ 1 := by
  classical
  refine Finset.card_le_one.mpr fun x hx y hy => ?_
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy
  unfold EnclosedLevelInput.reader
  rw [ht a b (BipOpenGraph.mem_readers.mp ha) (BipOpenGraph.mem_readers.mp hb)]

lemma card_image_le_act {t : Fin k} (ht : ¬ inp.IsPrivateTitle t) :
    ((inp.G.readers t).image inp.reader).card ≤
      ∑ a : Fin k, (if (a, t) ∈ inp.activeEdges then 1 else 0) := by
  classical
  refine Finset.card_image_le.trans ?_
  unfold BipOpenGraph.readers
  rw [Finset.card_filter]
  refine le_of_eq (Finset.sum_congr rfl fun a _ => ?_)
  have : (a, t) ∈ inp.G.edges ↔ (a, t) ∈ inp.activeEdges := by
    unfold EnclosedLevelInput.activeEdges
    rw [Finset.mem_filter]
    exact ⟨fun h => ⟨h, ht⟩, fun h => h.1⟩
  simp only [this]

lemma sum_card_image_le :
    ∑ l, ((inp.G.readers l).image inp.reader).card ≤ k + inp.activeEdges.card := by
  classical
  have h1 : ∀ l, ((inp.G.readers l).image inp.reader).card ≤
      1 + ∑ a : Fin k, (if (a, l) ∈ inp.activeEdges then 1 else 0) := by
    intro l
    by_cases hl : inp.IsPrivateTitle l
    · have := card_image_le_one_of_private hl; omega
    · have := card_image_le_act hl; omega
  calc ∑ l, ((inp.G.readers l).image inp.reader).card
      ≤ ∑ l : Fin k, (1 + ∑ a : Fin k, (if (a, l) ∈ inp.activeEdges then 1 else 0)) :=
        Finset.sum_le_sum fun l _ => h1 l
    _ = k + ∑ a : Fin k, ∑ l : Fin k, (if (a, l) ∈ inp.activeEdges then 1 else 0) := by
        rw [Finset.sum_add_distrib, Finset.sum_comm]; simp
    _ = k + inp.activeEdges.card := by rw [OracleLastEnclosed.sum_sum_ite_mem_eq_card]

lemma k_mul_card_depot₀ (hk : 1 ≤ k) :
    k * ((inp.G.readers (depot₀ inp)).image inp.reader).card ≤ 2 * k + inp.activeEdges.card := by
  classical
  unfold depot₀
  split_ifs with hd
  · have := card_image_le_one_of_private hd
    nlinarith
  · have hex : ∃ d : Fin k, ∀ l, ((inp.G.readers d).image inp.reader).card ≤
        ((inp.G.readers l).image inp.reader).card := by
      obtain ⟨d, -, hd⟩ := Finset.exists_min_image Finset.univ
        (fun l => ((inp.G.readers l).image inp.reader).card) ⟨⟨0, hk⟩, Finset.mem_univ _⟩
      exact ⟨d, fun l => hd l (Finset.mem_univ l)⟩
    have hmin := Classical.choose_spec hex
    unfold minClsTitle
    rw [dite_eq_left hex]
    have hsum := sum_card_image_le (inp := inp)
    have : k * ((inp.G.readers (Classical.choose hex)).image inp.reader).card ≤
        ∑ l, ((inp.G.readers l).image inp.reader).card := by
      calc k * ((inp.G.readers (Classical.choose hex)).image inp.reader).card
          = ∑ _l : Fin k, ((inp.G.readers (Classical.choose hex)).image inp.reader).card := by
            simp
        _ ≤ _ := Finset.sum_le_sum fun l _ => hmin l
    omega

/-- Number of queries of the stock preparation. -/
lemma stock_cost_le (hk : 1 ≤ k) (stk : CakeSlot) (sv : Fin k → ℝ) :
    4000 * (stockP inp hk).k * (stockP inp hk).m +
      6 * ∑ j, (Finset.image (stockBank inp stk sv).buyerIdx ((stockP inp hk).G.readers j)).card +
      6 * (stockP inp hk).k *
        (Finset.image (stockBank inp stk sv).buyerIdx
          ((stockP inp hk).G.readers (stockP inp hk).d_dep)).card ≤
      4018 * k + 12 * inp.activeEdges.card := by
  have h1 := sum_card_image_le (inp := inp)
  have h2 := k_mul_card_depot₀ (inp := inp) hk
  change 4000 * k * 1 + 6 * ∑ j, ((inp.G.readers j).image inp.reader).card +
    6 * k * ((inp.G.readers (depot₀ inp)).image inp.reader).card ≤ _
  nlinarith

/-- A deviation of more than `δ_raw` in stock-bank units is a deviation of at least `discGap`
in working-slot units, once the stock slot's own share is within `discGap` of `F`. -/
lemma disc_transfer {nb nr βb F dG δ : ℝ} (hnb0 : 0 ≤ nb) (hnb1 : nb ≤ 1)
    (hβ : |βb - F| < dG) (hδ : δ < |nb - nr|) (hF : 0 ≤ F) (h2 : 2 * dG ≤ δ * F) :
    dG ≤ |nb * βb - nr * F| := by
  have e : nb * βb - nr * F = (nb - nr) * F + nb * (βb - F) := by ring
  rw [e]
  have h3 : δ * F ≤ |nb - nr| * F := mul_le_mul_of_nonneg_right hδ.le hF
  have h4 : |nb * (βb - F)| ≤ |βb - F| := by
    rw [abs_mul, abs_of_nonneg hnb0]
    exact mul_le_of_le_one_left (abs_nonneg _) hnb1
  have h5 := abs_sub_abs_le_abs_sub ((nb - nr) * F) (-(nb * (βb - F)))
  rw [abs_neg, sub_neg_eq_add, abs_mul, abs_of_nonneg hF] at h5
  linarith

/-- The arms and the reserve of the prepared stock: its first test pair and its cutoff prefix,
or two empty arms and no reserve for equal stock. -/
noncomputable def armsOf {P : StockParams (Fin k) (Fin k)} (S : PreparedStock P) :
    CakeSlot × CakeSlot × Option CakeSlot :=
  open Classical in
  if h : S.kind ≠ .equal ∧ 0 < S.numForeground then
    (S.fgLeft ⟨0, h.2⟩, S.fgRight ⟨0, h.2⟩, some S.C0)
  else (nilSlot, nilSlot, none)

lemma nilSlot_toSet : nilSlot.toSet = ∅ := by
  simp [nilSlot, CakeSlot.toSet]

section Arms

variable {B : EntranceBank n (Fin k)} {P : StockParams (Fin k) (Fin k)} {S : PreparedStock P}
  (hS : PreparedStockValid B V P S)
include hS

lemma C0_sub_Wc : S.C0.toSet ⊆ S.Wc.toSet := by
  rw [hS.hC0Def]; exact CakeSlot.prefixAt_subset _ _

lemma armsOf_facts :
    (armsOf S).1.toSet ⊆ B.bank.toSet ∧ (armsOf S).2.1.toSet ⊆ B.bank.toSet ∧
      TK.slotListSet (armsOf S).2.2.toList ⊆ B.bank.toSet ∧
      Disjoint (armsOf S).1.toSet (armsOf S).2.1.toSet ∧
      Disjoint (armsOf S).1.toSet (TK.slotListSet (armsOf S).2.2.toList) ∧
      Disjoint (armsOf S).2.1.toSet (TK.slotListSet (armsOf S).2.2.toList) := by
  classical
  unfold armsOf
  split_ifs with h
  · simp only [Option.toList_some, TK.slotListSet_singleton]
    have hC := (C0_sub_Wc hS).trans hS.hWcSub
    have hWX := (hS.hDisjWcAll.2.2.2 ⟨0, h.2⟩).1
    have hWY := (hS.hDisjWcAll.2.2.2 ⟨0, h.2⟩).2
    exact ⟨(hS.hFgSub _).1, (hS.hFgSub _).2, hC, hS.hDisjFgLR _ _,
      (hWX.mono_left (C0_sub_Wc hS)).symm, (hWY.mono_left (C0_sub_Wc hS)).symm⟩
  · simp [nilSlot_toSet]

lemma armsOf_ref :
    (V (B.buyerIdx P.r_ref)).val (armsOf S).1.toSet =
      (V (B.buyerIdx P.r_ref)).val (armsOf S).2.1.toSet := by
  classical
  unfold armsOf
  split_ifs with h
  · obtain ⟨h1, h2⟩ := hS.hFgRef ⟨0, h.2⟩
    unfold EntranceBank.normVal at h1 h2
    have hpos := B.hRawPos P.r_ref
    have := h1.trans h2.symm
    field_simp at this
    exact this
  · rfl

omit hS in
lemma armsOf_equal (h : S.kind = .equal) :
    (armsOf S).1 = nilSlot ∧ (armsOf S).2.1 = nilSlot ∧ (armsOf S).2.2 = none := by
  classical
  unfold armsOf
  rw [dite_eq_right (fun h' => h'.1 h)]
  exact ⟨rfl, rfl, rfl⟩

lemma armsOf_ne (h : S.kind ≠ .equal) :
    ∃ h0 : 0 < S.numForeground, (armsOf S).1 = S.fgLeft ⟨0, h0⟩ ∧
      (armsOf S).2.1 = S.fgRight ⟨0, h0⟩ ∧ (armsOf S).2.2 = some S.C0 := by
  classical
  have h0 : 0 < S.numForeground := by
    rw [(hS.hNonemptyCutoff h).2.2.1]; exact P.hm1
  refine ⟨h0, ?_⟩
  unfold armsOf
  rw [dite_eq_left ⟨h, h0⟩]
  exact ⟨rfl, rfl, rfl⟩

end Arms


/-! ### Calibration (Lemma C.3) and the global readings of the arms -/

/-- Facts of the calibration prefix `Z` of the calibration host of fine stock (Lemma C.3), in
stock-bank units, with reserve values `bVal`. -/
def CalFacts (V : Fin n → CakeValuation) (B : EntranceBank n (Fin k))
    {P : StockParams (Fin k) (Fin k)} (S : PreparedStock P) (r : Fin k)
    (res : CalibrationPrefixResult (Fin k)) : Prop :=
  res.Z.toSet ⊆ S.specialSlots.calHostZ.toSet ∧
  (∀ i, res.zVal i = B.normVal V i res.Z.toSet) ∧
  B.normVal V res.attainer res.Z.toSet = S.bVal res.attainer ∧
  (∀ i, S.bVal i ≤ B.normVal V i res.Z.toSet) ∧
  0 < B.normVal V r res.Z.toSet ∧
  (res.passed = true → ∀ i, B.normVal V i res.Z.toSet ≤ 2 * S.bVal i) ∧
  (res.passed = false → ∃ w, 2 * S.bVal w < B.normVal V w res.Z.toSet)

open Classical in
/-- For fine stock with a reserve positive in every row: read the calibration host and, when
every reserve mark fits on it, cut the calibration prefix of Lemma C.3. -/
noncomputable def calStage (B : EntranceBank n (Fin k)) {P : StockParams (Fin k) (Fin k)}
    (S : PreparedStock P) (r : Fin k) :
    RWTree n ((Fin k → ℝ) × Option (CalibrationPrefixResult (Fin k))) :=
  if S.kind = .fine ∧ ∀ i, 0 < S.bVal i then
    (B.evalSlotOnFinset S.specialSlots.calHostZ Finset.univ).bind fun zHost =>
      if ∀ i, S.bVal i ≤ zHost i then
        (cutCalibrationPrefixTree B Finset.univ r (Finset.mem_univ r) S.specialSlots.calHostZ
          zHost S.bVal).map fun res => (zHost, some res)
      else .pure (zHost, none)
  else .pure (fun _ => 0, none)

/-- What the calibration stage guarantees. -/
def CalPost (V : Fin n → CakeValuation) (B : EntranceBank n (Fin k))
    {P : StockParams (Fin k) (Fin k)} (S : PreparedStock P) (r : Fin k)
    (out : (Fin k → ℝ) × Option (CalibrationPrefixResult (Fin k))) : Prop :=
  (S.kind = .fine → (∀ i, 0 < S.bVal i) →
    ∀ i, out.1 i = B.normVal V i S.specialSlots.calHostZ.toSet) ∧
  (∀ res, out.2 = some res → S.kind = .fine ∧ CalFacts V B S r res) ∧
  (S.kind = .fine → (∀ i, 0 < S.bVal i) →
    (∀ i, S.bVal i ≤ B.normVal V i S.specialSlots.calHostZ.toSet) → out.2.isSome)

lemma calStage_spec (V : Fin n → CakeValuation) (B : EntranceBank n (Fin k))
    {P : StockParams (Fin k) (Fin k)} (S : PreparedStock P) (r : Fin k) :
    RWTree.Spec V (CalPost V B S r) (3 * k) (calStage B S r) := by
  classical
  unfold calStage
  split_ifs with hfine
  · have hz := (B.spec_evalSlotOnFinset V S.specialSlots.calHostZ Finset.univ)
    rw [Finset.card_univ, Fintype.card_fin] at hz
    refine (hz.bind (q₂ := 2 * k) fun zHost hzH => ?_).mono_budget (by omega)
    have hzH' : ∀ i, zHost i = B.normVal V i S.specialSlots.calHostZ.toSet :=
      fun i => hzH i (Finset.mem_univ i)
    split_ifs with hfit
    · have hc := spec_cutCalibrationPrefixTree B V (Fintype.card_fin k) Finset.univ r
        (Finset.mem_univ r) S.specialSlots.calHostZ zHost S.bVal
        (fun i _ => hfine.2 i) (fun i _ => ⟨hzH' i, hfit i⟩)
      refine hc.map fun res hres => ?_
      obtain ⟨h1, h2, -, h4, h5, h6, h7, h8⟩ := hres
      refine ⟨fun _ _ => hzH', fun res' hres' => ?_, fun _ _ _ => rfl⟩
      simp only [Option.some.injEq] at hres'
      subst hres'
      refine ⟨hfine.1, h1, h2, h4, fun i => h5 i (Finset.mem_univ i), h6,
        fun hp i => (h7 hp i (Finset.mem_univ i)).2, fun hp => ?_⟩
      obtain ⟨w, -, hw⟩ := h8 hp
      exact ⟨w, hw⟩
    · refine .pure ⟨fun _ _ => hzH', fun res h => (by simp at h), fun _ _ hfit' => ?_⟩
      exact absurd (fun i => (hzH' i).symm ▸ hfit' i) hfit
  · refine .pure ⟨fun h1 h2 => absurd ⟨h1, h2⟩ hfine, fun res h => (by simp at h),
      fun h1 h2 _ => absurd ⟨h1, h2⟩ hfine⟩

/-- The arms and the reserve, read by every class representative. -/
def armList (X Y : CakeSlot) (C : Option CakeSlot) : List CakeSlot := [X, Y, C.getD nilSlot]

/-- Every class representative reads the list `A` (`numCls * |A|` queries). -/
noncomputable def readArms (inp : EnclosedLevelInput n K k) (A : List CakeSlot) :
    RWTree n (Fin inp.numCls → List ℝ) :=
  runFin inp.numCls fun c => readList (inp.buyers (inp.clsRep c)) A

lemma readArms_spec (V : Fin n → CakeValuation) (inp : EnclosedLevelInput n K k)
    (A : List CakeSlot) :
    RWTree.Spec V (fun Lr => ∀ c, Lr c = A.map fun S => (V (inp.buyers (inp.clsRep c))).val S.toSet)
      (inp.numCls * A.length) (readArms inp A) := by
  have h := spec_runFin (V := V) inp.numCls
    (fun c xs => xs = A.map fun S => (V (inp.buyers (inp.clsRep c))).val S.toSet)
    (fun _ => A.length) _ (fun c => readList_spec V _ A)
  simpa [readArms] using h

/-- Some class representative sees a piece of `A` at a normalized value at least `discGap` away
from the reference's. -/
def ArmDisc (inp : EnclosedLevelInput n K k) (w : Fin inp.numCls → ℝ) (A : List CakeSlot)
    (Lr : Fin inp.numCls → List ℝ) : Prop :=
  ∃ e : Fin inp.numCls × ℕ, e.2 < A.length ∧
    OracleLastEnclosed.discGap k ≤ |(Lr e.1).getD e.2 0 / w e.1 -
      (Lr (inp.cls inp.r_ref)).getD e.2 0 / w (inp.cls inp.r_ref)|

noncomputable def armDiscOut (inp : EnclosedLevelInput n K k) (w : Fin inp.numCls → ℝ)
    (A : List CakeSlot) (Lr : Fin inp.numCls → List ℝ) (h : ArmDisc inp w A Lr) :
    EnclosedLevelOutcome k :=
  .discrepancy (A.getD (Classical.choose h).2 nilSlot) (inp.clsRep (Classical.choose h).1)
    inp.r_ref

lemma mval_rep (hinp : inp.Valid j₀ V) (c : Fin inp.numCls) (S : Set ℝ) :
    inp.mval V (inp.clsRep c) S = (V (inp.buyers (inp.clsRep c))).val S := by
  simp only [EnclosedLevelInput.mval, EnclosedLevelInput.reader, hinp.rep_cls]

lemma share_rep (hinp : inp.Valid j₀ V) (a : Fin k) (S : Set ℝ) :
    share V inp (inp.clsRep (inp.cls a)) S = share V inp a S := by
  unfold share EnclosedLevelInput.mval EnclosedLevelInput.reader
  rw [hinp.rep_cls]

/-- On the class readings, the normalized value of a piece is its share. -/
lemma arm_getD (hinp : inp.Valid j₀ V) {w : Fin inp.numCls → ℝ}
    (hw : ∀ c, w c = (V (inp.buyers (inp.clsRep c))).val inp.W_slot.toSet) {A : List CakeSlot}
    {Lr : Fin inp.numCls → List ℝ}
    (hL : ∀ c, Lr c = A.map fun S => (V (inp.buyers (inp.clsRep c))).val S.toSet)
    (c : Fin inp.numCls) {i : ℕ} (hi : i < A.length) :
    (Lr c).getD i 0 / w c = share V inp (inp.clsRep c) (A[i]).toSet := by
  unfold share
  rw [hL c, hw c, mval_rep hinp, mval_rep hinp]
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]

lemma rep_ref (hinp : inp.Valid j₀ V) : inp.clsRep (inp.cls inp.r_ref) = inp.r_ref :=
  hinp.ref_rep

lemma armDiscOut_sem {C_w : ℝ} (hinp : inp.Valid j₀ V) {w : Fin inp.numCls → ℝ}
    (hw : ∀ c, w c = (V (inp.buyers (inp.clsRep c))).val inp.W_slot.toSet) {A : List CakeSlot}
    (hA : ∀ S ∈ A, S.toSet ⊆ inp.W_slot.toSet) {Lr : Fin inp.numCls → List ℝ}
    (hL : ∀ c, Lr c = A.map fun S => (V (inp.buyers (inp.clsRep c))).val S.toSet)
    (h : ArmDisc inp w A Lr) : (armDiscOut inp w A Lr h).Sem C_w V inp := by
  obtain ⟨hi, hge⟩ := Classical.choose_spec h
  set e := Classical.choose h with he
  unfold armDiscOut
  rw [← he, getD_eq_getElem' hi]
  refine ⟨hA _ (List.getElem_mem hi), ?_⟩
  rw [discGap_eq]
  rw [arm_getD hinp hw hL _ hi, arm_getD hinp hw hL _ hi, rep_ref hinp] at hge
  exact hge

lemma arm_agree (hinp : inp.Valid j₀ V) {w : Fin inp.numCls → ℝ}
    (hw : ∀ c, w c = (V (inp.buyers (inp.clsRep c))).val inp.W_slot.toSet) {A : List CakeSlot}
    {Lr : Fin inp.numCls → List ℝ}
    (hL : ∀ c, Lr c = A.map fun S => (V (inp.buyers (inp.clsRep c))).val S.toSet)
    (h : ¬ ArmDisc inp w A Lr) (a : Fin k) {S : CakeSlot} (hS : S ∈ A) :
    |share V inp a S.toSet - share V inp inp.r_ref S.toSet| < OracleLastEnclosed.discGap k := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hS
  have := lt_of_not_ge fun hge => h ⟨(inp.cls a, i), hi, hge⟩
  rwa [arm_getD hinp hw hL _ hi, arm_getD hinp hw hL _ hi, rep_ref hinp, share_rep hinp] at this

/-! ## Part 8: The fine state and the final layout stage -/

/-- The verified state that stage 1 hands to stage 2: the pieces of the fine layout (five
reference-cut blocks of `W_slot`: stock slot, backups, anchor host, payment shell, base), the
prepared stock with one test pair and its calibration, the base grants of the completed modeled
allocation `own₀`, an optimal matching `M₁` of it, and its readings. -/
structure EncFineState (n K k : ℕ) where
  /-- Recorded value `σ_a(W_slot)` of each row. -/
  wRow : Fin k → ℝ
  pieces : Pieces k
  /-- Recorded value `σ_a(stock slot)` of each row. -/
  stockVal : Fin k → ℝ
  P : StockParams (Fin k) (Fin k)
  stock : PreparedStock P
  /-- Recorded calibration host values (fine stock only). -/
  zHost : Fin k → ℝ
  /-- The Lemma C.3 calibration prefix (fine stock whose reserve marks fit). -/
  cal : Option (CalibrationPrefixResult (Fin k))
  baseGrants : Fin k → CakeSlot
  M₁ : Fin k ≃ Fin k
  /-- Recorded open table `A_mod a t + σ_a(hold t)`. -/
  A₁ : Fin k → Fin k → ℝ
  /-- Row `a`'s recorded values of `[X, Y, C]`. -/
  armRead : Fin k → List ℝ

namespace EncFineState

variable {n K k : ℕ} (st : EncFineState n K k)

/-- Holdings at `own₀`. -/
noncomputable def hold : Fin k → List CakeSlot := st.pieces.hold st.baseGrants
/-- The exchange layout (`OracleLastStep2.ExchangeHosts`) with arms `X = P₀`, `Y = Q₀`. -/
noncomputable def Hs : OracleLastStep2.ExchangeHosts k := st.pieces.hosts st.baseGrants
/-- The payment shell. -/
def shell : CakeSlot := st.pieces.top 3
/-- The consecutive shell grants, indexed by position (`titleOrder 0` is the depot). -/
def shellGrants : Fin k → CakeSlot := st.pieces.shG
/-- The anchor host, parked at the depot. -/
def anchorHost : CakeSlot := st.pieces.top 2
/-- The calibrated reserve `C` (`none` for equal stock). -/
def C_opt : Option CakeSlot := st.pieces.C
/-- The stock slot. -/
def stockSlot : CakeSlot := st.pieces.top 0
/-- Shell positions to titles. -/
def titleOrder : Fin k ≃ Fin k := st.pieces.ord
/-- The stock bank. -/
noncomputable def bank (inp : EnclosedLevelInput n K k) : EntranceBank n (Fin k) :=
  stockBank inp st.stockSlot st.stockVal

/-- Validity of the state handed to stage 2. -/
structure Valid (V : Fin n → CakeValuation) (inp : EnclosedLevelInput n K k) : Prop where
  one_le_k : 1 ≤ k
  wRow_eq : ∀ a, st.wRow a = inp.mval V a inp.W_slot.toSet
  depot_eq : st.pieces.d₀ = depot₀ inp
  ord_zero : st.pieces.ord ⟨0, one_le_k⟩ = st.pieces.d₀
  /-- The pieces partition `W_slot` (blocks, backups, shell grants, base grants, arms). -/
  layout : st.pieces.Valid inp.W_slot st.baseGrants
  top_ref : ∀ i, (V (inp.buyers inp.r_ref)).val (st.pieces.top i).toSet = topTgt inp.vW k i
  bk_part : IsConsecutiveShellPartition one_le_k (st.pieces.top 1) st.pieces.bk
  bk_ref : ∀ t, (V (inp.buyers inp.r_ref)).val (st.pieces.bk t).toSet = inp.vW * Fs k ^ 2
  shell_part : IsConsecutiveShellPartition one_le_k st.shell st.shellGrants
  shell_ref : ∀ p, (V (inp.buyers inp.r_ref)).val (st.shellGrants p).toSet = inp.vW * Fs k / k
  /-- The stock slot's share is within `discGap` of `F` in every row. -/
  stockVal_eq : ∀ a, st.stockVal a = inp.mval V a st.stockSlot.toSet
  stockVal_share : ∀ a, |st.stockVal a / inp.mval V a inp.W_slot.toSet - Fs k| ≤
    OracleLastEnclosed.discGap k
  P_eq : st.P = stockP inp one_le_k
  stock_valid : PreparedStockValid (st.bank inp) V st.P st.stock
  arms : (st.pieces.X, st.pieces.Y, st.pieces.C) = armsOf st.stock
  cal : CalPost V (st.bank inp) st.stock inp.r_ref (st.zHost, st.cal)
  /-- Fine stock with a reserve positive in every row is calibrated. -/
  cal_some : st.stock.kind = .fine → (∀ i, 0 < st.stock.bVal i) → st.cal.isSome
  armRead_eq : ∀ a, st.armRead a =
    (armList st.pieces.X st.pieces.Y st.pieces.C).map fun S => inp.mval V a S.toSet
  arm_agree : ∀ a, ∀ S ∈ armList st.pieces.X st.pieces.Y st.pieces.C,
    |share V inp a S.toSet - share V inp inp.r_ref S.toSet| ≤ OracleLastEnclosed.discGap k
  matching : inp.G.IsPerfectMatching st.M₁
  A₁_eq : ∀ a t, (a, t) ∈ inp.G.edges → st.A₁ a t = inp.score V st.hold a t
  /-- Every piece read on an open edge agrees with the reference within `discGap`. -/
  agree : ∀ a t, (a, t) ∈ inp.G.edges → ∀ S ∈ st.hold t,
    |share V inp a S.toSet - share V inp inp.r_ref S.toSet| ≤ OracleLastEnclosed.discGap k
  /-- `M₁` is an exact favorite of the modeled table (reference shares of the holdings). -/
  model : ∀ a b, (a, b) ∈ inp.G.edges →
    inp.A_mod a b / inp.mval V a inp.W_slot.toSet +
        (V (inp.buyers inp.r_ref)).val (TK.slotListSet (st.hold b)) / inp.vW ≤
      inp.A_mod a (st.M₁ a) / inp.mval V a inp.W_slot.toSet +
        (V (inp.buyers inp.r_ref)).val (TK.slotListSet (st.hold (st.M₁ a))) / inp.vW
  /-- Row shortfalls of the incoming table are `O(discGap)`. -/
  shortfall : ∀ a, inp.G.rowShortfall st.A₁ st.M₁ a ≤
    28 * OracleLastEnclosed.discGap k * inp.mval V a inp.W_slot.toSet

variable {st} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k}

theorem Valid.slotCover (h : st.Valid V inp) :
    SlotCover inp.W_slot st.hold st.C_opt.toList :=
  h.layout.slotCover

theorem Valid.piecesValid (h : st.Valid V inp) :
    OracleLastStep2.PiecesValid (inp.W_slot.toSet \ TK.slotListSet st.C_opt.toList)
      st.Hs.base st.Hs.piece :=
  h.layout.piecesValid

theorem hold_set_owned (t : Fin k) :
    TK.slotListSet (st.hold t) =
      TK.slotListSet (OracleLastStep2.ownedHold st.Hs.base st.Hs.piece st.Hs.own₀ t) :=
  Pieces.Valid.hold_set t

theorem Valid.shell_grant_mem (t : Fin k) :
    st.shellGrants (st.titleOrder.symm t) ∈ st.Hs.base t := by
  simp [shellGrants, titleOrder, Hs, Pieces.hosts, Pieces.base]

theorem Valid.anchor_mem : st.anchorHost ∈ st.Hs.base st.Hs.d := by
  simp [anchorHost, Hs, Pieces.hosts, Pieces.base]

end EncFineState

/-- Outcome of stage 1: a verified return, or the verified fine state. -/
inductive EncStep1Outcome (n K k : ℕ)
  | done (out : OracleDenseTypes.EnclosedLevelOutcome k)
  | fine (st : EncFineState n K k)

/-- Postcondition of stage 1. -/
def EncStep1Outcome.Post {n K k : ℕ} (C_w : ℝ) (V : Fin n → CakeValuation)
    (inp : EnclosedLevelInput n K k) : EncStep1Outcome n K k → Prop
  | .done out => out.Sem C_w V inp
  | .fine st => st.Valid V inp

/-- The pieces of the layout from the cut blocks and the prepared stock. -/
noncomputable def mkPieces (inp : EnclosedLevelInput n K k) (hk : 1 ≤ k) (top : Fin 5 → CakeSlot)
    (bk shG : Fin k → CakeSlot) {P : StockParams (Fin k) (Fin k)} (S : PreparedStock P) :
    Pieces k :=
  ⟨top, bk, shG, (armsOf S).1, (armsOf S).2.1, (armsOf S).2.2, depot₀ inp,
    Equiv.swap ⟨0, hk⟩ (depot₀ inp)⟩

/-- The modeled table of the base block: normalized scores plus the reference shares of the
fixed holdings `fr`. -/
noncomputable def baseT (inp : EnclosedLevelInput n K k) (wRow : Fin k → ℝ) (fr : Fin k → List ℝ) :
    Fin k → Fin k → ℝ :=
  fun a b => inp.A_mod a b / wRow a + (fr b).sum / inp.vW

open Classical in
/-- **The final layout stage.** The reference reads the fixed holdings, cuts the base block into
subsidized base grants that make `optM` an exact modeled favorite, and the audience reads every
piece of every holding. A flagged piece returns a discrepancy; otherwise the fine state. -/
noncomputable def layoutStage (inp : EnclosedLevelInput n K k) (hk : 1 ≤ k)
    (w : Fin inp.numCls → ℝ) (top : Fin 5 → CakeSlot) (bk shG : Fin k → CakeSlot) (sv : Fin k → ℝ)
    (S : PreparedStock (stockP inp hk))
    (zc : (Fin k → ℝ) × Option (CalibrationPrefixResult (Fin k)))
    (Lr : Fin inp.numCls → List ℝ) : RWTree n (EncStep1Outcome n K k) :=
  (runFin k fun t => readList (inp.buyers inp.r_ref) ((mkPieces inp hk top bk shG S).fixL t)).bind
    fun fr =>
    (OracleLastEnclosed.cutGrantSlots (inp.buyers inp.r_ref)
        (modelTgt inp (baseT inp (fun a => w (inp.cls a)) fr) (betaBase k)) (top 4)).bind fun bg =>
      (readHold inp ((mkPieces inp hk top bk shG S).hold bg)).map fun R =>
        if hD : DiscFound inp (fun a => w (inp.cls a)) ((mkPieces inp hk top bk shG S).hold bg) R
        then .done (discOut inp (fun a => w (inp.cls a)) _ R hD)
        else .fine
          { wRow := fun a => w (inp.cls a)
            pieces := mkPieces inp hk top bk shG S
            stockVal := sv
            P := stockP inp hk
            stock := S
            zHost := zc.1
            cal := zc.2
            baseGrants := bg
            M₁ := optM inp (baseT inp (fun a => w (inp.cls a)) fr)
            A₁ := fun a t => inp.A_mod a t + (R.row inp a t).sum
            armRead := fun a => Lr (inp.cls a) }


/-- An incoming table within `c` of the modeled one, row by row, has shortfall at most `2 c m`. -/
lemma shortfall_of_close {G : BipOpenGraph (Fin k) (Fin k)} {A₁ A : Fin k → Fin k → ℝ}
    {M : Fin k ≃ Fin k} {a : Fin k} {m : ℝ} (hm : 0 < m) {sa sr : Fin k → ℝ} {c : ℝ}
    (hc : 0 ≤ c)
    (hA₁ : ∀ t, (a, t) ∈ G.edges → A₁ a t = A a t + m * sa t)
    (hclose : ∀ t, (a, t) ∈ G.edges → |sa t - sr t| ≤ c)
    (hmodel : ∀ t, (a, t) ∈ G.edges → A a t / m + sr t ≤ A a (M a) / m + sr (M a))
    (hMa : (a, M a) ∈ G.edges) :
    G.rowShortfall A₁ M a ≤ 2 * c * m := by
  refine OracleLastStep1.rowShortfall_le_of_forall (by positivity) fun l hl => ?_
  rw [hA₁ l hl, hA₁ _ hMa]
  have h1 := (abs_le.mp (hclose l hl)).2
  have h2 := (abs_le.mp (hclose _ hMa)).1
  have h3 := hmodel l hl
  have h4 : A a l + m * sr l ≤ A a (M a) + m * sr (M a) := by
    have := mul_le_mul_of_nonneg_left h3 hm.le
    rw [mul_add, mul_add, mul_div_cancel₀ _ hm.ne', mul_div_cancel₀ _ hm.ne'] at this
    exact this
  nlinarith

lemma fixed_le (hinp : inp.Valid j₀ V) (hk : 1 ≤ k) {L : Pieces k} (hv0 : L.Valid0 inp.W_slot)
    (htop4 : (V (inp.buyers inp.r_ref)).val (L.top 4).toSet = topTgt inp.vW k 4) (t : Fin k) :
    (V (inp.buyers inp.r_ref)).val (TK.slotListSet (L.fixL t)) ≤ 4 * Fs k * inp.vW := by
  have hsub := hv0.fixL_sub t
  have h4W : (L.top 4).toSet ⊆ inp.W_slot.toSet := hv0.top.1 4
  have hsplit : (V (inp.buyers inp.r_ref)).val inp.W_slot.toSet =
      (V (inp.buyers inp.r_ref)).val (inp.W_slot.toSet \ (L.top 4).toSet) +
        (V (inp.buyers inp.r_ref)).val (L.top 4).toSet := by
    rw [← (V _).val_union_disjoint Set.disjoint_sdiff_left (L.top 4).measurableSet,
      Set.sdiff_union_of_subset h4W]
  have hmono := (V (inp.buyers inp.r_ref)).val_mono hsub
  rw [← hinp.vW_eq, htop4] at hsplit
  have hb : topTgt inp.vW k 4 = inp.vW * betaBase k := by simp [topTgt]
  rw [hb] at hsplit
  have hkF := k_mul_Fs_le hk
  have hF := Fs_pos hk
  have hvW := hinp.vW_pos
  have h3 : (k : ℝ) * Fs k ^ 2 ≤ Fs k := by
    rw [sq, ← mul_assoc]; nlinarith
  unfold betaBase at hsplit
  nlinarith

theorem layoutStage_spec {C_w : ℝ} (hinp : inp.Valid j₀ V) (hk : 1 ≤ k)
    {w : Fin inp.numCls → ℝ}
    (hw : ∀ c, w c = (V (inp.buyers (inp.clsRep c))).val inp.W_slot.toSet)
    {top : Fin 5 → CakeSlot}
    (htop : IsConsecutiveShellPartition (by norm_num : 1 ≤ 5) inp.W_slot top ∧
      (⋃ i, (top i).toSet) = inp.W_slot.toSet ∧
      ∀ i, (V (inp.buyers inp.r_ref)).val (top i).toSet = topTgt inp.vW k i)
    {bk : Fin k → CakeSlot}
    (hbk : IsConsecutiveShellPartition hk (top 1) bk ∧ (⋃ i, (bk i).toSet) = (top 1).toSet ∧
      ∀ t, (V (inp.buyers inp.r_ref)).val (bk t).toSet = inp.vW * Fs k ^ 2)
    {shG : Fin k → CakeSlot}
    (hsh : IsConsecutiveShellPartition hk (top 3) shG ∧ (⋃ i, (shG i).toSet) = (top 3).toSet ∧
      ∀ t, (V (inp.buyers inp.r_ref)).val (shG t).toSet = inp.vW * Fs k / k)
    {sv : Fin k → ℝ} (hsv : ∀ a, sv a = inp.mval V a (top 0).toSet)
    (hsvs : ∀ a, |sv a / inp.mval V a inp.W_slot.toSet - Fs k| < OracleLastEnclosed.discGap k)
    {S : PreparedStock (stockP inp hk)}
    (hS : PreparedStockValid (stockBank inp (top 0) sv) V (stockP inp hk) S)
    {zc : (Fin k → ℝ) × Option (CalibrationPrefixResult (Fin k))}
    (hzc : CalPost V (stockBank inp (top 0) sv) S inp.r_ref zc)
    {Lr : Fin inp.numCls → List ℝ}
    (hLr : ∀ c, Lr c = (armList (armsOf S).1 (armsOf S).2.1 (armsOf S).2.2).map
      fun T => (V (inp.buyers (inp.clsRep c))).val T.toSet)
    (hnA : ¬ ArmDisc inp w (armList (armsOf S).1 (armsOf S).2.1 (armsOf S).2.2) Lr)
    (hnE : ¬ (S.kind = .fine ∧ (∀ i, 0 < S.bVal i) ∧ ∃ i, zc.1 i < S.bVal i)) :
    RWTree.Spec V (EncStep1Outcome.Post C_w V inp) (42 * k + 14 * inp.activeEdges.card)
      (layoutStage inp hk w top bk shG sv S zc Lr) := by
  classical
  set L := mkPieces inp hk top bk shG S with hL
  have hwRow : ∀ a, (fun a => w (inp.cls a)) a = inp.mval V a inp.W_slot.toSet := wRow_eq hw
  obtain ⟨hX, hY, hC, hXY, hXC, hYC⟩ := armsOf_facts hS
  have hv0 : L.Valid0 inp.W_slot :=
    { top := isPart_of_consecutive htop.1 htop.2.1
      bk := isPart_of_consecutive hbk.1 hbk.2.1
      sh := isPart_of_consecutive hsh.1 hsh.2.1
      X_sub := hX
      Y_sub := hY
      C_sub := hC
      XY := hXY
      XC := hXC
      YC := hYC }
  have hfr := spec_runFin (V := V) k
    (fun t xs => xs = (L.fixL t).map fun T => (V (inp.buyers inp.r_ref)).val T.toSet)
    (fun t => (L.fixL t).length) _ (fun t => readList_spec V _ _)
  have hfixlen : ∑ t, (L.fixL t).length ≤ 13 * k := by
    calc ∑ t, (L.fixL t).length ≤ ∑ _t : Fin k, 13 := Finset.sum_le_sum fun t _ => L.fixL_length t
      _ = 13 * k := by simp [mul_comm]
  refine (hfr.bind (q₂ := (k - 1) + (2 * (k * 14) + 14 * inp.activeEdges.card))
    fun fr hfr' => ?_).mono_budget (by omega)
  have hfr_sum : ∀ t, (fr t).sum = (V (inp.buyers inp.r_ref)).val (TK.slotListSet (L.fixL t)) :=
    fun t => by rw [hfr' t, TK.val_slotListSet_eq_sum _ _ (hv0.fixL_pw t)]
  have hfr_nn : ∀ t, 0 ≤ (fr t).sum := fun t => by rw [hfr_sum]; exact (V _).val_nonneg _
  have hfr_le : ∀ t, (fr t).sum ≤ 4 * Fs k * inp.vW := fun t => by
    rw [hfr_sum]; exact fixed_le hinp hk hv0 (htop.2.2 4) t
  have hvW := hinp.vW_pos
  have hτ := tau0_nonneg k
  have hF := Fs_pos hk
  have hshortT : ∀ a, inp.G.rowShortfall (baseT inp (fun a => w (inp.cls a)) fr) inp.M₀ a ≤
      tau_0_tol TK.T_trial k + 4 * Fs k := by
    intro a
    refine OracleLastStep1.rowShortfall_le_of_forall (by positivity) fun l hl => ?_
    have hm : 0 < inp.mval V a inp.W_slot.toSet := hinp.mval_pos a
    have h1 := inp.G.sub_le_rowShortfall inp.A_mod inp.M₀ hl
    have h2 := hinp.entrance_shortfall a
    have h3 : (inp.A_mod a l - inp.A_mod a (inp.M₀ a)) / inp.mval V a inp.W_slot.toSet ≤
        tau_0_tol TK.T_trial k := by
      rw [div_le_iff₀ hm]; linarith
    have h4 : ((fr l).sum - (fr (inp.M₀ a)).sum) / inp.vW ≤ 4 * Fs k := by
      rw [div_le_iff₀ hvW]; nlinarith [hfr_le l, hfr_nn (inp.M₀ a)]
    unfold baseT
    rw [hwRow a]
    have e : inp.A_mod a l / inp.mval V a inp.W_slot.toSet + (fr l).sum / inp.vW -
        (inp.A_mod a (inp.M₀ a) / inp.mval V a inp.W_slot.toSet + (fr (inp.M₀ a)).sum / inp.vW) =
        (inp.A_mod a l - inp.A_mod a (inp.M₀ a)) / inp.mval V a inp.W_slot.toSet +
          ((fr l).sum - (fr (inp.M₀ a)).sum) / inp.vW := by ring
    rw [e]
    linarith
  obtain ⟨hM, hnn, hsum, hfav⟩ := modelTgt_props inp (baseT inp (fun a => w (inp.cls a)) fr) hk
    hinp.matching hvW (by positivity) hshortT (cube_base_fit hk)
  have hcut := OracleLastEnclosed.cutGrantSlots_spec V (inp.buyers inp.r_ref)
    (modelTgt inp (baseT inp (fun a => w (inp.cls a)) fr) (betaBase k)) (top 4) hk hnn
    (by rw [hsum, htop.2.2 4]; simp [topTgt])
  refine hcut.bind (q₂ := 2 * (k * 14) + 14 * inp.activeEdges.card) fun bg hbg => ?_
  have hv : L.Valid inp.W_slot bg := { toValid0 := hv0, bg := hbg.1 }
  have hread : RWTree.Spec V (HoldReads.Valid V inp (L.hold bg))
      (2 * (k * 14) + 14 * inp.activeEdges.card) (readHold inp (L.hold bg)) :=
    (readHold_spec V inp (L.hold bg)).mono_budget
      (holdCost_le inp (L.hold bg) (L := 14) fun t => L.hold_length bg t)
  refine hread.map (postB := EncStep1Outcome.Post C_w V inp) fun R hR => ?_
  split_ifs with hD
  · exact discOut_sem (C_w := C_w) hinp hwRow (fun t S hS => hv.hold_sub t hS) hR hD
  -- the reference value of a holding: its base grant plus its fixed holdings
  have hrv : ∀ t, (V (inp.buyers inp.r_ref)).val (TK.slotListSet (L.hold bg t)) =
      modelTgt inp (baseT inp (fun a => w (inp.cls a)) fr) (betaBase k) t + (fr t).sum := by
    intro t
    rw [TK.val_slotListSet_eq_sum _ _ (hv.hold_pw t), hfr' t]
    unfold Pieces.hold
    rw [List.map_cons, List.sum_cons, hbg.2 t]
  have hmodel : ∀ a b, (a, b) ∈ inp.G.edges →
      inp.A_mod a b / inp.mval V a inp.W_slot.toSet +
          (V (inp.buyers inp.r_ref)).val (TK.slotListSet (L.hold bg b)) / inp.vW ≤
        inp.A_mod a (optM inp (baseT inp (fun a => w (inp.cls a)) fr) a) /
            inp.mval V a inp.W_slot.toSet +
          (V (inp.buyers inp.r_ref)).val (TK.slotListSet (L.hold bg
            (optM inp (baseT inp (fun a => w (inp.cls a)) fr) a))) / inp.vW := by
    intro a b hab
    have h := hfav a b hab
    have hwR : w (inp.cls a) = inp.mval V a inp.W_slot.toSet := wRow_eq hw a
    simp only [baseT, hwR] at h
    rw [hrv, hrv, add_div, add_div]
    linarith
  have hscore : ∀ a t, (a, t) ∈ inp.G.edges →
      inp.A_mod a t + (R.row inp a t).sum = inp.score V (L.hold bg) a t := by
    intro a t hat
    rw [hR.2 a t hat]
    unfold EnclosedLevelInput.score EnclosedLevelInput.mval
    rw [TK.val_slotListSet_eq_sum _ _ (hv.hold_pw t)]
  have hdG := (OracleLastEnclosed.discGap_pos hk).le
  refine
    { one_le_k := hk
      wRow_eq := hwRow
      depot_eq := rfl
      ord_zero := Equiv.swap_apply_left _ _
      layout := hv
      top_ref := htop.2.2
      bk_part := hbk.1
      bk_ref := hbk.2.2
      shell_part := hsh.1
      shell_ref := hsh.2.2
      stockVal_eq := hsv
      stockVal_share := fun a => (hsvs a).le
      P_eq := rfl
      stock_valid := hS
      arms := rfl
      cal := hzc
      cal_some := fun hf hpos => hzc.2.2 hf hpos fun i => by
        rw [← hzc.1 hf hpos i]
        exact le_of_not_gt fun hlt => hnE ⟨hf, hpos, i, hlt⟩
      armRead_eq := fun a => hLr (inp.cls a)
      arm_agree := fun a T hT => (arm_agree hinp hw hLr hnA a hT).le
      matching := hM
      A₁_eq := hscore
      agree := fun a t hat T hT => (agree_of_not_disc hinp hwRow hR hD hat hT).le
      model := hmodel
      shortfall := fun a => ?_ }
  have hm : 0 < inp.mval V a inp.W_slot.toSet := hinp.mval_pos a
  have h := shortfall_of_close (G := inp.G) (A := inp.A_mod)
    (A₁ := fun a t => inp.A_mod a t + (R.row inp a t).sum)
    (M := optM inp (baseT inp (fun a => w (inp.cls a)) fr)) (a := a) hm
    (sa := fun t => share V inp a (TK.slotListSet (L.hold bg t)))
    (sr := fun t => (V (inp.buyers inp.r_ref)).val (TK.slotListSet (L.hold bg t)) / inp.vW)
    (c := 14 * OracleLastEnclosed.discGap k) (by positivity)
    (fun t hat => by
      show inp.A_mod a t + (R.row inp a t).sum = _
      rw [hscore a t hat]
      unfold EnclosedLevelInput.score share
      rw [mul_div_cancel₀ _ hm.ne'])
    (fun t hat => by
      have h1 := hold_close hinp hwRow hv.hold_pw hR hD hat
      rw [share_ref hinp] at h1
      refine h1.trans ?_
      have : ((L.hold bg t).length : ℝ) ≤ 14 := by exact_mod_cast L.hold_length bg t
      nlinarith)
    (fun t hat => hmodel a t hat) (hM a)
  calc _ ≤ 2 * (14 * OracleLastEnclosed.discGap k) * inp.mval V a inp.W_slot.toSet := h
    _ = 28 * OracleLastEnclosed.discGap k * inp.mval V a inp.W_slot.toSet := by ring


/-! ## Part 9: The stock stage, the block cuts and the whole stage -/

open Classical in
/-- A cutoff attainer: a row whose reserve value is positive and at most `2 δ_raw / q`. -/
noncomputable def attOf (inp : EnclosedLevelInput n K k) (hk : 1 ≤ k)
    (S : PreparedStock (stockP inp hk)) : Fin k :=
  if h : ∃ i, 0 < S.bVal i ∧ S.bVal i ≤ 2 * (stockP inp hk).δ_raw / (stockP inp hk).q then
    Classical.choose h
  else inp.r_ref

lemma attOf_spec {hk : 1 ≤ k} {B : EntranceBank n (Fin k)} {S : PreparedStock (stockP inp hk)}
    (hS : PreparedStockValid B V (stockP inp hk) S) (hne : S.kind ≠ .equal) :
    0 < S.bVal (attOf inp hk S) ∧
      S.bVal (attOf inp hk S) ≤ 2 * (stockP inp hk).δ_raw / (stockP inp hk).q := by
  classical
  have h := (hS.hNonemptyCutoff hne).2.2.2
  unfold attOf
  rw [dite_eq_left h]
  exact Classical.choose_spec h

open Classical in
/-- Read the stock slot in every class, prepare the stock (`m = 1`), read the arms and the
reserve in every class, calibrate fine stock, and lay out the rest. -/
noncomputable def stockStage (inp : EnclosedLevelInput n K k) (hk : 1 ≤ k)
    (w : Fin inp.numCls → ℝ) (top : Fin 5 → CakeSlot) (bk shG : Fin k → CakeSlot) :
    RWTree n (EncStep1Outcome n K k) :=
  (runFin inp.numCls fun c => evalSlot (inp.buyers (inp.clsRep c)) (top 0)).bind fun svC =>
    if hS : ∃ c, OracleLastEnclosed.discGap k ≤ |svC c / w c - Fs k| then
      .pure (.done (.discrepancy (top 0) (inp.clsRep (Classical.choose hS)) inp.r_ref))
    else
      (TK.prepareStockMemo (stockBank inp (top 0) fun a => svC (inp.cls a))
          (stockP inp hk)).bind fun so =>
        match so with
        | .inl Wd => .pure (.done (.discrepancy Wd.slot Wd.discrepantBuyer inp.r_ref))
        | .inr S =>
          (readArms inp (armList (armsOf S).1 (armsOf S).2.1 (armsOf S).2.2)).bind fun Lr =>
            if hA : ArmDisc inp w (armList (armsOf S).1 (armsOf S).2.1 (armsOf S).2.2) Lr then
              .pure (.done (armDiscOut inp w _ Lr hA))
            else
              (calStage (stockBank inp (top 0) fun a => svC (inp.cls a)) S inp.r_ref).bind
                fun zc =>
                  if hE : S.kind = .fine ∧ (∀ i, 0 < S.bVal i) ∧ ∃ i, zc.1 i < S.bVal i then
                    .pure (.done (.discrepancy S.C0 (Classical.choose hE.2.2) (attOf inp hk S)))
                  else layoutStage inp hk w top bk shG (fun a => svC (inp.cls a)) S zc Lr

lemma numCls_le (hinp : inp.Valid j₀ V) : inp.numCls ≤ k := by
  have hinj : Function.Injective inp.clsRep := fun c₁ c₂ h12 => by
    rw [← hinp.rep_cls c₁, ← hinp.rep_cls c₂, h12]
  simpa using Fintype.card_le_of_injective _ hinj

theorem stockStage_spec {C_w : ℝ} (hinp : inp.Valid j₀ V) (hk : 1 ≤ k)
    {w : Fin inp.numCls → ℝ}
    (hw : ∀ c, w c = (V (inp.buyers (inp.clsRep c))).val inp.W_slot.toSet)
    {top : Fin 5 → CakeSlot}
    (htop : IsConsecutiveShellPartition (by norm_num : 1 ≤ 5) inp.W_slot top ∧
      (⋃ i, (top i).toSet) = inp.W_slot.toSet ∧
      ∀ i, (V (inp.buyers inp.r_ref)).val (top i).toSet = topTgt inp.vW k i)
    {bk : Fin k → CakeSlot}
    (hbk : IsConsecutiveShellPartition hk (top 1) bk ∧ (⋃ i, (bk i).toSet) = (top 1).toSet ∧
      ∀ t, (V (inp.buyers inp.r_ref)).val (bk t).toSet = inp.vW * Fs k ^ 2)
    {shG : Fin k → CakeSlot}
    (hsh : IsConsecutiveShellPartition hk (top 3) shG ∧ (⋃ i, (shG i).toSet) = (top 3).toSet ∧
      ∀ t, (V (inp.buyers inp.r_ref)).val (shG t).toSet = inp.vW * Fs k / k) :
    RWTree.Spec V (EncStep1Outcome.Post C_w V inp) (4067 * k + 26 * inp.activeEdges.card)
      (stockStage inp hk w top bk shG) := by
  classical
  have hcls := numCls_le hinp
  have hdG := OracleLastEnclosed.discGap_pos hk
  have h2dG := two_discGap_le_Fs hk
  have hvW := hinp.vW_pos
  have h0W : (top 0).toSet ⊆ inp.W_slot.toSet := htop.1.subset_shell 0
  have hshare0 : share V inp inp.r_ref (top 0).toSet = Fs k := by
    rw [share_ref hinp, htop.2.2 0]
    simp [topTgt]
    field_simp
  have hrd := spec_runFin (V := V) inp.numCls
    (fun c x => x = (V (inp.buyers (inp.clsRep c))).val (top 0).toSet) (fun _ => 1)
    (fun c => evalSlot (inp.buyers (inp.clsRep c)) (top 0)) (fun c => evalSlot_spec V _ _)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at hrd
  unfold stockStage
  refine (hrd.bind (q₂ := 4018 * k + 12 * inp.activeEdges.card +
    (inp.numCls * 3 + (3 * k + (42 * k + 14 * inp.activeEdges.card)))) fun svC hsvC => ?_).mono_budget
    (by omega)
  split_ifs with hS
  · -- the stock slot already separates a class from the reference
    refine .pure ⟨h0W, ?_⟩
    have hc' := Classical.choose_spec hS
    rw [discGap_eq]
    unfold share at hshare0
    rw [hshare0, mval_rep hinp, mval_rep hinp, ← hsvC, ← hw]
    exact hc'
  push Not at hS
  set sv : Fin k → ℝ := fun a => svC (inp.cls a) with hsvdef
  have hsv : ∀ a, sv a = inp.mval V a (top 0).toSet := fun a => hsvC (inp.cls a)
  have hsvs : ∀ a, |sv a / inp.mval V a inp.W_slot.toSet - Fs k| < OracleLastEnclosed.discGap k :=
    fun a => by rw [← wRow_eq hw a]; exact hS (inp.cls a)
  have hsvpos : ∀ a, 0 < sv a := by
    intro a
    have hm := hinp.mval_pos a
    have h1 := (abs_lt.mp (hsvs a)).1
    have h2 : 0 < sv a / inp.mval V a inp.W_slot.toSet := by linarith
    exact (div_pos_iff_of_pos_right hm).mp h2
  have hV := stockBank_validFor (inp := inp) (stk := top 0) hsv hsvpos
  have hstock := TK.prepareStockMemo_spec (stockBank inp (top 0) sv) hV (stockP inp hk)
  refine (hstock.mono_budget (stock_cost_le hk (top 0) sv)).bind fun so hso => ?_
  rcases so with Wd | S
  · -- a stock slot failed its test: a discrepancy on the working slot
    obtain ⟨hsub, -, -, -, hδ⟩ := hso
    refine .pure ⟨hsub.trans h0W, ?_⟩
    rw [discGap_eq]
    set b := Wd.discrepantBuyer
    have hnb : (stockBank inp (top 0) sv).normVal V b Wd.slot.toSet =
        inp.mval V b Wd.slot.toSet / sv b := stockBank_normVal hsvpos b _
    have hnr : (stockBank inp (top 0) sv).normVal V inp.r_ref Wd.slot.toSet =
        inp.mval V inp.r_ref Wd.slot.toSet / sv inp.r_ref := stockBank_normVal hsvpos _ _
    have hnb1 : (stockBank inp (top 0) sv).normVal V b Wd.slot.toSet ≤ 1 := by
      have := (stockBank inp (top 0) sv).normVal_mono V b hsub
      rwa [(stockBank inp (top 0) sv).normVal_bank hV b] at this
    have hnb0 := (stockBank inp (top 0) sv).normVal_nonneg V b Wd.slot.toSet
    have hsvr : sv inp.r_ref = Fs k * inp.mval V inp.r_ref inp.W_slot.toSet := by
      rw [hsv, mval_ref hinp, mval_ref hinp, htop.2.2 0, ← hinp.vW_eq]
      simp [topTgt]; ring
    have hT := disc_transfer hnb0 hnb1 (hsvs b) hδ (Fs_pos hk).le
      (two_discGap_le_delta_Fs hk)
    have hrr : (stockP inp hk).r_ref = inp.r_ref := rfl
    rw [hrr, hnb, hnr] at hT
    have hm := hinp.mval_pos b
    have hmr := hinp.mval_pos inp.r_ref
    have e1 : inp.mval V b Wd.slot.toSet / sv b * (sv b / inp.mval V b inp.W_slot.toSet) =
        inp.mval V b Wd.slot.toSet / inp.mval V b inp.W_slot.toSet := by
      field_simp [(hsvpos b).ne']
    have e2 : inp.mval V inp.r_ref Wd.slot.toSet / sv inp.r_ref * Fs k =
        inp.mval V inp.r_ref Wd.slot.toSet / inp.mval V inp.r_ref inp.W_slot.toSet := by
      rw [hsvr]; field_simp [(Fs_pos hk).ne']
    rw [e1, e2] at hT
    exact hT
  · -- prepared stock
    set A := armList (armsOf S).1 (armsOf S).2.1 (armsOf S).2.2 with hA
    have hArd := readArms_spec V inp A
    have hAlen : A.length = 3 := rfl
    rw [hAlen] at hArd
    refine hArd.bind (q₂ := 3 * k + (42 * k + 14 * inp.activeEdges.card)) fun Lr hLr => ?_
    split_ifs with hAD
    · obtain ⟨hX, hY, hC, -⟩ := armsOf_facts hso
      refine .pure (armDiscOut_sem (C_w := C_w) hinp hw (fun T hT => ?_) hLr hAD)
      simp only [hA, armList, List.mem_cons, List.not_mem_nil, or_false] at hT
      rcases hT with rfl | rfl | rfl
      · exact hX.trans h0W
      · exact hY.trans h0W
      · rcases hc : (armsOf S).2.2 with _ | c
        · simp [nilSlot_toSet]
        · rw [hc] at hC
          simp only [Option.toList_some, TK.slotListSet_singleton] at hC
          simpa using hC.trans h0W
    · refine (calStage_spec V (stockBank inp (top 0) sv) S inp.r_ref).bind fun zc hzc => ?_
      split_ifs with hE
      · -- excess reserve: some row values the reserve above its calibration host
        have hfine := hE.1
        have hpos := hE.2.1
        set i₀ := Classical.choose hE.2.2
        have hi₀ : zc.1 i₀ < S.bVal i₀ := Classical.choose_spec hE.2.2
        set att := attOf inp hk S
        have hne : S.kind ≠ .equal := by rw [hfine]; decide
        obtain ⟨-, hatt⟩ := attOf_spec hso hne
        have hz := hzc.1 hfine hpos i₀
        obtain ⟨h8, h8'⟩ := hso.hSpecialFromPublic
        have hpub := hso.hPubFTest ⟨7, by omega⟩ i₀
        have hcal : S.specialSlots.calHostZ = S.publicStock ⟨7, by omega⟩ := h8' 7
        rw [← hcal] at hpub
        have hF : (stockP inp hk).F = Fs k := rfl
        have hδ : (stockP inp hk).δ_raw = OracleLastStep1.lastDelta k := rfl
        have hq : (stockP inp hk).q = OracleLastStep1.lastQ k := rfl
        rw [hF, hδ] at hpub
        rw [hδ, hq] at hatt
        have hdh := delta_le_half_Fs hk
        have hb₀ : Fs k / 2 ≤ S.bVal i₀ := by
          have := (abs_le.mp hpub).1
          rw [hz] at hi₀
          linarith
        have hC0W : S.C0.toSet ⊆ inp.W_slot.toSet :=
          ((C0_sub_Wc hso).trans hso.hWcSub).trans h0W
        refine .pure ⟨hC0W, ?_⟩
        rw [discGap_eq]
        have hshare : ∀ i, inp.mval V i S.C0.toSet / inp.mval V i inp.W_slot.toSet =
            S.bVal i * (sv i / inp.mval V i inp.W_slot.toSet) := by
          intro i
          rw [hso.hbVal i, stockBank_normVal hsvpos]
          field_simp [(hsvpos i).ne']
        rw [hshare, hshare]
        exact excess_transfer (Fs_pos hk) hb₀ (hatt.trans (att_bound_le hk)) le_rfl
          (hsvs i₀) (hsvs att) h2dG (eight_discGap_le_Fs_sq hk)
      · exact layoutStage_spec hinp hk hw htop hbk hsh hsv hsvs hso hzc hLr hAD hE

/-- Cut the five blocks, the backups and the shell grants, then run the stock stage. -/
noncomputable def fineTree (inp : EnclosedLevelInput n K k) (hk : 1 ≤ k)
    (w : Fin inp.numCls → ℝ) : RWTree n (EncStep1Outcome n K k) :=
  (TK.cutConsecutiveSubslots (inp.buyers inp.r_ref) 5 (by norm_num) inp.W_slot
      (topTgt inp.vW k)).bind fun top =>
    (TK.cutConsecutiveSubslots (inp.buyers inp.r_ref) k hk (top 1)
        (fun _ => inp.vW * Fs k ^ 2)).bind fun bk =>
      (TK.cutConsecutiveSubslots (inp.buyers inp.r_ref) k hk (top 3)
          (fun _ => inp.vW * Fs k / k)).bind fun shG =>
        stockStage inp hk w top bk shG

theorem fineTree_spec {C_w : ℝ} (hinp : inp.Valid j₀ V) (hk : 1 ≤ k)
    {w : Fin inp.numCls → ℝ}
    (hw : ∀ c, w c = (V (inp.buyers (inp.clsRep c))).val inp.W_slot.toSet) :
    RWTree.Spec V (EncStep1Outcome.Post C_w V inp) (4072 * k + 26 * inp.activeEdges.card)
      (fineTree inp hk w) := by
  have hvW := hinp.vW_pos
  have hF := Fs_pos hk
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  have htop := TK.cutConsecutiveSubslots_spec V (inp.buyers inp.r_ref) 5 (by norm_num)
    inp.W_slot (topTgt inp.vW k) (topTgt_nonneg hk hvW.le)
    (by rw [topTgt_sum, hinp.vW_eq])
  unfold fineTree
  refine (htop.bind (q₂ := (k - 1) + ((k - 1) + (4067 * k + 26 * inp.activeEdges.card)))
    fun top htop' => ?_).mono_budget (by omega)
  have hbk := TK.cutConsecutiveSubslots_spec V (inp.buyers inp.r_ref) k hk (top 1)
    (fun _ => inp.vW * Fs k ^ 2) (fun _ => by positivity)
    (by rw [htop'.2.2 1]; simp [topTgt]; ring)
  refine hbk.bind fun bk hbk' => ?_
  have hsh := TK.cutConsecutiveSubslots_spec V (inp.buyers inp.r_ref) k hk (top 3)
    (fun _ => inp.vW * Fs k / k) (fun _ => by positivity)
    (by rw [htop'.2.2 3]; simp [topTgt]; field_simp)
  refine hsh.bind fun shG hsh' => ?_
  exact stockStage_spec hinp hk hw htop' hbk' hsh'

/-- Stage 1: normalizers, the plain whole-slot exit, then the fine layout. -/
noncomputable def mainTree (inp : EnclosedLevelInput n K k) (hk : 1 ≤ k) :
    RWTree n (EncStep1Outcome n K k) :=
  (readNormalizers inp).bind fun w =>
    (plainStage inp fun a => w (inp.cls a)).bind fun o =>
      match o with
      | some out => .pure (.done out)
      | none => fineTree inp hk w

theorem mainTree_spec {C_w : ℝ} (hinp : inp.Valid j₀ V) (hk : 1 ≤ k) :
    RWTree.Spec V (EncStep1Outcome.Post C_w V inp) (4100 * k + 30 * inp.activeEdges.card)
      (mainTree inp hk) := by
  have hcls := numCls_le hinp
  unfold mainTree
  refine ((readNormalizers_spec V inp).bind
    (q₂ := ((k - 1) + (2 * k + inp.activeEdges.card)) +
      (4072 * k + 26 * inp.activeEdges.card)) fun w hw => ?_).mono_budget (by omega)
  refine (plainStage_spec (C_w := C_w) hinp (wRow_eq hw)).bind fun o ho => ?_
  rcases o with _ | out
  · exact fineTree_spec hinp hk hw
  · exact .pure (ho out rfl)


/-! ## Part 10: The exported stage -/

/-- Weight constant of stage 1: its queries fit in half of `levelWorkBudget C_w K (H + 1)`. -/
noncomputable def C_w_enc1 : ℝ := 50000

theorem C_w_enc1_pos : 0 < C_w_enc1 := by
  unfold C_w_enc1; norm_num

/-- **Stage 1 of the enclosed last scale** (`j = H + 1`). Cheap exits on `W_slot` (plain
whole-slot completion, discrepancies of the plain grants, of the stock slot, of the stock and of
the arms), stock preparation with one test pair, Lemma C.3 calibration, and the fine layout. -/
noncomputable def runEncBotStep1 {n K k : ℕ} (inp : OracleDenseTypes.EnclosedLevelInput n K k) :
    RWTree n (EncStep1Outcome n K k) :=
  if hk : 1 ≤ k then mainTree inp hk
  else .pure (.done (.completed (fun _ => []) (Equiv.refl _)))

lemma budget_le (hinp : inp.Valid j₀ V) (hj : inp.j = GlobalComplexity.levelsH K + 1)
    {C_w : ℝ} (hCw : C_w_enc1 ≤ C_w) :
    ((4100 * k + 30 * inp.activeEdges.card : ℕ) : ℝ) ≤
      (1 / 2 : ℝ) * OracleDenseTypes.levelWorkBudget C_w K inp.j := by
  have hA := hinp.audience
  rw [hj, Nat.add_sub_cancel] at hA
  rw [hj, levelWorkBudget_eq_budgetA, Nat.add_sub_cancel]
  set H := GlobalComplexity.levelsH K
  have hT : (GlobalComplexity.scaleT H : ℝ) ≤ K := by
    exact_mod_cast OracleLastEnclosed.scaleT_levelsH_le_of_large hinp.K_cutoff
  have hk2 := hinp.two_le_k
  have hkK : (k : ℝ) ≤ K := by exact_mod_cast hinp.k_le
  have hk1 : (2 : ℝ) ≤ k := by exact_mod_cast hk2
  have hTpos : (0 : ℝ) < GlobalComplexity.scaleT H := by
    unfold GlobalComplexity.scaleT; positivity
  have hAK : (K : ℝ) ≤ GlobalComplexity.budgetA K H := by
    unfold GlobalComplexity.budgetA
    rw [le_div_iff₀ hTpos]
    nlinarith
  have h128 : (1 : ℝ) ≤ (128 : ℝ) ^ H := one_le_pow₀ (by norm_num)
  have hBpos : 0 ≤ GlobalComplexity.budgetA K H := by linarith
  unfold C_aud at hA
  unfold C_w_enc1 at hCw
  push_cast
  have h1 : C_w * (128 : ℝ) ^ H * GlobalComplexity.budgetA K H ≥
      50000 * GlobalComplexity.budgetA K H := by
    have : (50000 : ℝ) ≤ C_w * (128 : ℝ) ^ H := by nlinarith
    nlinarith
  nlinarith

/-- **Specification of stage 1.** Every run uses at most half of the level budget, and returns
either a valid `EnclosedLevelOutcome` or a valid fine state for stage 2. -/
theorem runEncBotStep1_spec {n K k : ℕ} {C_w : ℝ} (hCw : C_w_enc1 ≤ C_w)
    (V : Fin n → CakeValuation) (j₀ : ℕ)
    (inp : OracleDenseTypes.EnclosedLevelInput n K k)
    (hj : inp.j = GlobalComplexity.levelsH K + 1)
    (hinp : inp.Valid j₀ V) :
    SpecDep V (fun res q =>
      (q : ℝ) ≤ (1 / 2 : ℝ) * OracleDenseTypes.levelWorkBudget C_w K inp.j ∧
      match res with
      | .done out => out.Sem C_w V inp
      | .fine st => st.Valid V inp)
      (runEncBotStep1 inp) := by
  have hk : 1 ≤ k := hinp.two_le_k.trans' (by norm_num)
  unfold runEncBotStep1
  rw [dite_eq_left hk]
  have hb := budget_le hinp hj hCw
  refine (SpecDep.of_spec (mainTree_spec (C_w := C_w) hinp hk)).mono fun res q ⟨hpost, hq⟩ => ?_
  refine ⟨(Nat.cast_le.mpr hq).trans hb, ?_⟩
  rcases res with out | st
  · exact hpost
  · exact hpost

end LeanCubic.UpperBound.OracleEncBotStep1
