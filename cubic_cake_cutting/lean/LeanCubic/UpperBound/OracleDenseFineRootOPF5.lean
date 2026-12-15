import LeanCubic.UpperBound.OracleDenseFineRootOP
import LeanCubic.UpperBound.OracleDenseFinePayExits
import LeanCubic.UpperBound.OracleDenseSmallEPayExits
import LeanCubic.UpperBound.OracleDenseEqualCompComplete

/-!
# The one-piece tail at the fine root, without callbacks

`OracleDenseFineRootOP` left Section F.5 on the state of the one-piece trial open
(`OPF5Runner`), since the trial places other pieces than the ready hand-off. This module runs the
refinement of the matched entries, the children, the audit core and the fine runner of
`OracleDenseFinePayExits` on the trial itself, and supplies the funded exit with every fact it
needs. So, the one-piece tail at the root needs no callback (`runRootOPComplete_spec`).

## What the module proves

1. *A ready hand-off that places backups* (Parts 1 and 2). The trial meets the facts of
   `PrelimV2Ready.Valid`, except that every head also holds its backup and the leftover is the
   trial's (`PrelimV2Ready.ValidOP`). The stages of the fine runner hold under these facts.
2. *The audit core on the trial* (Part 3). The level's own pieces still fit the allowance of the
   extended invariant (`ownPieces_layoutOP`), and the audit core meets its specification
   (`runDenseF1CoreOP_spec`).
3. *The trial as a ready hand-off* (Parts 4 and 5). The trial is a ready hand-off of version 2
   (`rOP`) with `ValidOP` (`rOP_valid`), and after the refinement of the matched entries its state
   has no compression error at the root (`rootOPTrial_specOP`, `zOKO_of_post`).
4. *The exits* (Parts 6 and 7). The funded exit pays the one-piece placement from the anchor
   alone, and it receives every fact of `OPExitCtx` from the context of the fine runner
   (`opExitCtx_of`). It fits `4/64` of the level budget (`opExit_spec`). The calibrated exit is
   out of reach (`opCal_absurd`).
5. *The complete tail* (Part 8). The tail fits `26/64` of the level budget for
   `C_w ≥ 6 · 10^10` (`runRootOPComplete_spec`).

## Where this departs from the prompt

* *The budget of the funded exit.* `OracleDenseFineRootOP.runOPPubExit_spec` gives `5/64`, and
  rescaling `C_w` does not give `4/64`: `AuditPost` is not monotone in `C_w`, since the charge of a
  continuation must reach `trialW C_w`. So, we restate the exit with its count at `4/64` for
  `C_w ≥ 10^6` (`costNarrow_pub_le4`, `runOPPubExit_spec4`).
* *The room of the account on the anchor.* `OracleDenseSmallEPayExits.anchRoom_of` asks for a
  reserve of at most `8 N^{-800}` times the anchor. The funding test of the fine runner gives
  only the bank ratio, about `N^{-498}`, which suffices (`anchRoomOP`).
* *The signatures of the two exits.* `opCal_absurd` takes `hfine` and no facts of the trial, and
  `opExit_spec` takes neither `hroot`, `hbig` nor the vanishing compression error.
* *Names.* The class-size invariant is `OracleDenseH1Recut.ClassSizeInv`, and the level budget is
  `OracleDenseTypes.levelWorkBudget`.
-/

namespace LeanCubic.UpperBound.OracleDenseFineRootOPF5

open LeanCubic.UpperBound
open LeanCubic.UpperBound.TrialToolkit
open LeanCubic.UpperBound.OracleDenseTypes
open LeanCubic.UpperBound.OracleDenseH1Recut
open LeanCubic.UpperBound.OracleDenseBlockPrelim
open LeanCubic.UpperBound.OracleDensePrelimV2
open Set MeasureTheory
open scoped BigOperators

/-! ## Part 1: A ready hand-off that places backups at the heads

The one-piece trial places the pieces of `OracleDensePrelimV2`, and in addition one public backup
at every head of `J` other than `h₀`. Its leftover at the depot is the stock's leftover without
these backups. We want the probe and Section F.5 of `OracleDenseFinePayExits` on the trial, and they
read a ready hand-off of version 2 only through the facts of `PrelimV2Ready.Valid`. So, we record
the trial as a ready hand-off of version 2 (`rOP`) and state the facts that the trial gives in the
same form (`PrelimV2Ready.ValidOP`). Three facts change: each title also holds its backups
(`pubOf`), the leftover at the depot is that of the trial (`LayOKX` has no fact on the leftover),
and the leftover has at most `614 m + 24` slots. -/

section ValidOPDefs

open OracleDenseC2Prelim

variable {n K k : ℕ}

/-- **The backups that title `t` holds** beyond the pieces of the layout data: what layout `0`
places after the pieces of `placedL`. -/
noncomputable def pubOf (r : PrelimV2Ready n K k) (t : Fin k) : List CakeSlot :=
  ((r.st.layout 0).placed t).drop (placedL r.lay 0 t).length

/-- What the cuts and the stock give about a layout's data, without the leftover at the depot. -/
structure LayOKX {P : StockParams (Fin k) (Fin k)} (L : LayV2 k P) (B : EntranceBank n (Fin k))
    (V : Fin n → CakeValuation) (ne : Bool) : Prop where
  hk : 1 ≤ k
  stock : PreparedStockValid B V P L.S
  adj : LocAdj L.S
  sgT : ∀ a t, (L.sg a t).toSet ⊆ (atom L.S (.sp (tI a))).toSet
  sgD : ∀ a, Pairwise fun t t' : Fin k => Disjoint (L.sg a t).toSet (L.sg a t').toSet
  sgU : ∀ a, ⋃ t, (L.sg a t).toSet = (atom L.S (.sp (tI a))).toSet
  baseS : ∀ t, (L.base t).toSet ⊆ (atom L.S .baseR).toSet
  baseD : Pairwise fun t t' : Fin k => Disjoint (L.base t).toSet (L.base t').toSet
  baseU : ⋃ t, (L.base t).toSet = (atom L.S .baseR).toSet
  ne_eq : ne = false → L.S.C0.toSet = ∅

/-- The layout data with the stock's whole leftover at the depot meet `LayOKV2`. -/
lemma LayOKX.toV2 {P : StockParams (Fin k) (Fin k)} {L : LayV2 k P} {B : EntranceBank n (Fin k)}
    {V : Fin n → CakeValuation} {ne : Bool} (h : LayOKX L B V ne) :
    LayOKV2 (OracleDenseFineRootOP.lay0 L B.bank) B V ne where
  hk := h.hk
  stock := h.stock
  adj := h.adj
  sgT := h.sgT
  sgD := h.sgD
  sgU := h.sgU
  baseS := h.baseS
  baseD := h.baseD
  baseU := h.baseU
  dep := by simp [OracleDenseFineRootOP.lay0, List.map_map, Function.comp_def]
  ne_eq := h.ne_eq

open OracleDensePrelim OracleDensePrelimFull OracleDenseStockPrelim in
/-- **What the one-piece trial guarantees, in the form of `PrelimV2Ready.Valid`.** The fields are
those of `PrelimV2Ready.Valid` with the same names, except that every title also holds its
backups `pubOf r t` (`placed_eq`), the layout data say nothing about the leftover (`lay_ok`), the
leftover has at most `614 m + 24` slots (`depT_len`), and the forcing-loss pruning is not
recorded. The backups are at most `10 m`, they lie in the stock's public part outside every
indexed piece, and they are nonempty in the reference row. -/
structure _root_.LeanCubic.UpperBound.OracleDensePrelimV2.PrelimV2Ready.ValidOP (j₀ : ℕ)
    (V : Fin n → CakeValuation) (inp : EnclosedLevelInput n K k) (r : PrelimV2Ready n K k) :
    Prop where
  st_valid : r.st.Valid j₀ V inp
  ext_valid : OracleDenseAuditG3.DenseAuditExtValid j₀ V inp r.st r.ext
  meta_valid : r.«meta».Valid inp
  P_m : r.P.m = GlobalComplexity.stockM K inp.j
  P_m_le : 1 ≤ r.P.m ∧ r.P.m ≤ k
  P_frame : r.P.G = inp.G ∧ r.P.r_ref = inp.r_ref ∧ r.P.d_dep = depot₀ inp
  P_prec : r.P.q = qS k ∧ r.P.η = ηS k ∧ r.P.δ_raw = δS k
  P_k : r.P.k = k
  pos_eq : ∀ t, ((stockPos r.P t : Fin r.P.k) : ℕ) = (stockOrder k t : ℕ)
  sv_eq : ∀ i, r.full.sv i = inp.mval V i inp.W_slot.toSet
  stock_valid : PreparedStockValid (c2Bank inp r.full.sv) V r.P r.lay.S
  loc_adj : LocAdj r.lay.S
  lay_ok : LayOKX r.lay (c2Bank inp r.full.sv) V (neOf r.lay.S)
  lay_d : r.lay.d = depot₀ inp
  lay_F : r.lay.F = Fm k
  placed_eq : ∀ a t, (r.st.layout a).placed t = placedL r.lay a t ++ pubOf r t
  W_slot : ∀ a, (r.st.layout a).child.W_slot = atom r.lay.S (.sp (wI a))
  shells : ∀ a, (r.st.layout a).shellGrants = r.lay.sg a ∧
    ∀ hk : 1 ≤ k, IsConsecutiveShellPartition hk (atom r.lay.S (.sp (tI a)))
      fun i => r.lay.sg a (shellTitle (depot₀ inp) i)
  shell_val : ∀ a t, (V (refBuyer inp)).val (r.lay.sg a t).toSet = Fm k / k * inp.vW
  base_raw : ∀ hk : 1 ≤ k, IsConsecutiveShellPartition hk (atom r.lay.S .baseR)
    fun p => r.lay.base ((stockOrder k).symm p)
  anchor : r.st.anchorHost = atom r.lay.S (.sp 6)
  reserve_eq : ∀ a, (r.st.layout a).reserve =
    if r.lay.S.kind = .equal then [] else [r.lay.S.C0]
  reserve_small : ∀ i, r.lay.S.bVal i ≤ τR k
  c0_eq : ∀ i, r.st.c0 i = r.lay.S.bVal i * inp.mval V i inp.W_slot.toSet
  fgRead_eq : ∀ i s, r.fgRead i s =
    (inp.mval V i (r.lay.S.fgLeft s).toSet, inp.mval V i (r.lay.S.fgRight s).toSet)
  cal_fine : r.lay.S.kind = .fine →
    CalOK (c2Bank inp r.full.sv) V (calPart inp r.lay.S) r.lay.S.specialSlots.calHostZ
      r.lay.S.bVal (r.zHost, r.cal)
  cal_none : r.lay.S.kind ≠ .fine → r.cal = none
  ext_stock : r.ext.stockKind = g3Kind r.lay.S.kind ∧ r.ext.faces = armPairs r.lay.S ∧
    r.ext.calibPrefix = r.cal.map (·.Z) ∧ (∀ a, r.ext.anchorTitle a = depot₀ inp) ∧
    r.ext.K_tax = OracleDenseF1Transfer.KtaxF k
  full_core : ∃ c, C2Core j₀ V inp r.full c
  fit : FitV2 inp r.full.sv
  bErr_strict : ∀ i, OracleDenseF1Transfer.KtaxF k * r.st.bErr i ≤
    OracleDenseAuditF5.Fm k * inp.mval V i inp.W_slot.toSet / (200 * k)
  cap_eq : ∀ a i, r.ext.commonCap a i = inp.G.openRowMax (inp.score V (r.st.layout a).placed) i
  matched_free : ∀ a i, r.ext.debits a i (r.full.M i) = []
  entry_matching : ∀ a, r.ext.entryMatching a = r.full.M
  /-- **The leftover has `O(m)` slots**, now at most `614 m + 24`. -/
  depT_len : r.lay.depT.length ≤ 614 * r.P.m + 24
  /-- **The backups**: at most `10 m` in all. -/
  pub_len : ∑ t, (pubOf r t).length ≤ 10 * r.P.m
  /-- Every backup lies in the bank, outside every indexed piece of the stock. -/
  pub_atom : ∀ t, ∀ T ∈ pubOf r t, ∀ x : AIdx k r.lay.S.numForeground,
    Disjoint T.toSet (atom r.lay.S x).toSet

end ValidOPDefs

section ValidOPFacts

open OracleDenseC2Prelim OracleDensePrelim

variable {n K k : ℕ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {j₀ : ℕ}
  {r : PrelimV2Ready n K k}

/-- Every title holds its two home backups. -/
theorem _root_.LeanCubic.UpperBound.OracleDensePrelimV2.PrelimV2Ready.ValidOP.homes
    (hr : r.ValidOP j₀ V inp) (a : Fin 2) (t : Fin k) (b : Fin 2) :
    r.lay.S.homeBackup (t, b) ∈ (r.st.layout a).placed t := by
  rw [hr.placed_eq]
  exact List.mem_append_left _ (held_mem_placed (L := r.lay) (x := .home t b) rfl)

/-- **Every arm sits at its site**, in both layouts. -/
theorem _root_.LeanCubic.UpperBound.OracleDensePrelimV2.PrelimV2Ready.ValidOP.arms_at_sites
    (hr : r.ValidOP j₀ V inp) (a : Fin 2) (s : Fin r.lay.S.numForeground) (b : Fin 2) :
    atom r.lay.S (.arm s b) ∈ (r.st.layout a).placed (r.lay.site s b) := by
  rw [hr.placed_eq]
  exact List.mem_append_left _ (held_mem_placed (L := r.lay) (x := .arm s b) rfl)

/-- The depot holds the leftover, the other working slot and shell, and the anchor host. -/
theorem _root_.LeanCubic.UpperBound.OracleDensePrelimV2.PrelimV2Ready.ValidOP.parked
    (hr : r.ValidOP j₀ V inp) (a : Fin 2) :
    (∀ T ∈ r.lay.depT.map Prod.fst, T ∈ (r.st.layout a).placed (depot₀ inp)) ∧
    atom r.lay.S (.sp (wO a)) ∈ (r.st.layout a).placed (depot₀ inp) ∧
    atom r.lay.S (.sp (tO a)) ∈ (r.st.layout a).placed (depot₀ inp) ∧
    atom r.lay.S (.sp 6) ∈ (r.st.layout a).placed (depot₀ inp) := by
  rw [hr.placed_eq, ← hr.lay_d]
  exact ⟨fun T hT => List.mem_append_left _ (dep_mem_placed a hT),
    List.mem_append_left _ (held_mem_placed (hold_wO r.lay a)),
    List.mem_append_left _ (held_mem_placed (hold_tO r.lay a)),
    List.mem_append_left _ (held_mem_placed (hold_sp6 r.lay a))⟩

/-- Every shell grant is worth `F / k` of the working slot to the reference buyer. -/
theorem _root_.LeanCubic.UpperBound.OracleDensePrelimV2.PrelimV2Ready.ValidOP.shell_ref
    (hinp : inp.Valid j₀ V) (hr : r.ValidOP j₀ V inp) (a : Fin 2) (t : Fin k) :
    inp.mval V inp.r_ref ((r.st.layout a).shellGrants t).toSet = Fm k / k * inp.vW := by
  rw [(hr.shells a).1, ref_mval hinp]
  exact hr.shell_val a t

/-- Every row has an entry title without debit. -/
theorem _root_.LeanCubic.UpperBound.OracleDensePrelimV2.PrelimV2Ready.ValidOP.c2_free
    (hr : r.ValidOP j₀ V inp) (a : Fin 2) (i : Fin k) :
    ∃ x₀, (i, x₀) ∈ inp.G.edges ∧ r.ext.debits a i x₀ = [] := by
  refine ⟨r.full.M i, ?_, hr.matched_free a i⟩
  have hm := (hr.ext_valid.entry_account a).matching i
  have e : (OracleDenseAuditG3.entryAccount inp r.st r.ext a).M_acct = r.full.M := by
    show r.ext.entryMatching a = r.full.M
    exact hr.entry_matching a
  rw [e] at hm
  exact hm

/-- The audit extension records the anchor's multiplier `K_tax = N^{1245}`. -/
theorem _root_.LeanCubic.UpperBound.OracleDensePrelimV2.PrelimV2Ready.ValidOP.K_tax
    (hr : r.ValidOP j₀ V inp) : r.ext.K_tax = OracleDenseF1Transfer.KtaxF k :=
  hr.ext_stock.2.2.2.2

end ValidOPFacts


/-! ### The pieces of a layout beyond its shell grant and anchor host

As in `OracleDenseF5Recut.restPl` and `OracleDenseF5Recut.Xret`, now with the backups of each
title. -/

section RestOP

open OracleDenseC2Prelim
open LeanCubic.UpperBound.OracleDenseF5Recut (ex5)

variable {n K k : ℕ}

/-- The pieces of layout `a` at title `l` other than its shell grant and the anchor host. -/
noncomputable def restPl (inp : EnclosedLevelInput n K k) (r : PrelimV2Ready n K k) (a : Fin 2)
    (l : Fin k) : List CakeSlot :=
  [r.lay.base l] ++ ([atom r.lay.S (.home l 0), atom r.lay.S (.home l 1)] ++
    ((armsAt r.lay l).map (atom r.lay.S) ++
      ((if l = depot₀ inp then (ex5 r.lay.S.numForeground a).map (atom r.lay.S) ++
        r.lay.depT.map Prod.fst else []) ++ pubOf r l)))

/-- The further pieces of a division of the retained account. -/
noncomputable def Xret (inp : EnclosedLevelInput n K k) (r : PrelimV2Ready n K k) (a : Fin 2)
    (Fs : Fin k → CakeSlot) (suf : CakeSlot) (l : Fin k) : List CakeSlot :=
  (if l = depot₀ inp then [Fs l, suf] else []) ++
    ((if OracleDensePrelimV2.UnpromT r.lay.S l then []
      else [atom r.lay.S (.home l 0), atom r.lay.S (.home l 1)]) ++
      ((armsAt r.lay l).map (atom r.lay.S) ++
        ((if l = depot₀ inp then (ex5 r.lay.S.numForeground a).map (atom r.lay.S) ++
          r.lay.depT.map Prod.fst else []) ++ pubOf r l)))

end RestOP

/-! ## Part 2: The stages of the fine runner on a hand-off that places backups

The probe and Section F.5 of `OracleDenseFinePayExits` read a ready hand-off only through the facts
of `PrelimV2Ready.Valid`. We restate their lemmas for `PrelimV2Ready.ValidOP`, with the same names
and proofs, from `OracleDenseF5Recut`, `OracleDenseF5ProbeBridge`, `OracleDenseFinePayExits`,
`OracleDenseSmallEPay` and `OracleDenseFineRootTail`. The comment before each lemma names its
source. Three kinds of proof change. Those that list or count the pieces of a title now include
the backups (`pubOf`, through `restPl` and `Xret`), so their counts grow by `20 m`. Those that use
the layout data go through `LayOKX.toV2`. And the calibrated exit of `FineCb.Valid` also receives
that every auxiliary demand is at most the exit's demand, which the one-piece tail needs
(`opCal_absurd`). Two lemmas on `SamePhys` get the suffix `OP`, since their names are taken. -/

section
open LeanCubic.UpperBound.OracleDenseF5Recut
open LeanCubic.UpperBound
open LeanCubic.UpperBound.TrialToolkit
open LeanCubic.UpperBound.OracleDenseTypes
open LeanCubic.UpperBound.OracleDenseAuditF5
open LeanCubic.UpperBound.OracleDenseAuditG3
open LeanCubic.UpperBound.OracleDenseG3Restore
open LeanCubic.UpperBound.OracleDenseG3F5Bridge
open LeanCubic.UpperBound.OracleDenseH1Recut
open LeanCubic.UpperBound.OracleDenseBlockPrelim
open LeanCubic.UpperBound.OracleDenseF1Transfer
open LeanCubic.UpperBound.OracleDenseF1Complete
open LeanCubic.UpperBound.OracleDensePrelimV2
open LeanCubic.UpperBound.OracleDenseC2Prelim (atom wI tI wO tO depot₀ AIdx c2Bank)
open Set MeasureTheory
open scoped BigOperators

open LeanCubic.UpperBound.OracleDenseC2Prelim (c2Bank_normVal yp_def qS ηS δS)

variable {n K k : ℕ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {j₀ : ℕ}
  {r : PrelimV2Ready n K k}


-- [OracleDenseF5Recut 357]
lemma v2_sv_pos (hinp : inp.Valid j₀ V) (hr : r.ValidOP j₀ V inp) (a : Fin k) : 0 < r.full.sv a := by
  rw [hr.sv_eq]; exact hinp.mval_pos a

-- [OracleDenseF5Recut 360]
lemma v2_normVal (hinp : inp.Valid j₀ V) (hr : r.ValidOP j₀ V inp) (a : Fin k) (S : Set ℝ) :
    (c2Bank inp r.full.sv).normVal V a S = inp.mval V a S / inp.mval V a inp.W_slot.toSet :=
  c2Bank_normVal hr.sv_eq (v2_sv_pos hinp hr) a S

-- [OracleDenseF5Recut 365]
/-- The reference value `F` of the stock is `F = N^{-3}`. -/
lemma v2_F (hr : r.ValidOP j₀ V inp) : r.P.F = Fm k := by
  unfold StockParams.F
  rw [hr.P_k, OracleDenseC2Prelim.stockF_eq, AF5_Fm_eq]

-- [OracleDenseF5Recut 370]
/-- **Home backups are interchangeable with the public stock** in the ready hand-off. -/
theorem v2_home_interchange (hinp : inp.Valid j₀ V) (hr : r.ValidOP j₀ V inp) (jb : Fin k × Fin 2)
    (rr : Fin r.lay.S.publicStockCount) (i : Fin k)
    (hi : (i, jb.1) ∈ inp.G.edges ∨ (i, depot₀ inp) ∈ inp.G.edges) :
    |inp.mval V i (r.lay.S.publicStock rr).toSet - inp.mval V i (r.lay.S.homeBackup jb).toSet|
      ≤ 5 * r.P.e0 r.lay.S.kind * inp.mval V i r.lay.S.C0.toSet := by
  have hS := hr.stock_valid
  have hnv := fun a S => v2_normVal (V := V) (inp := inp) hinp hr a S
  have hmem : i ∈ r.P.G.readers jb.1 ∪ r.P.G.readers r.P.d_dep := by
    rw [hr.P_frame.1, hr.P_frame.2.2, Finset.mem_union, inp.G.mem_readers, inp.G.mem_readers]
    exact hi
  have h := (hS.hHomeBackupBound jb i hmem).2 rr
  rw [hnv, hnv, hS.hbVal, hnv] at h
  have hw := hinp.mval_pos i
  set w := inp.mval V i inp.W_slot.toSet
  rw [abs_sub_comm]
  have e : inp.mval V i (r.lay.S.homeBackup jb).toSet / w -
      inp.mval V i (r.lay.S.publicStock rr).toSet / w =
      (inp.mval V i (r.lay.S.homeBackup jb).toSet -
        inp.mval V i (r.lay.S.publicStock rr).toSet) / w := by ring
  rw [e, abs_div, abs_of_pos hw, div_le_iff₀ hw] at h
  have e2 : 5 * r.P.e0 r.lay.S.kind * (inp.mval V i r.lay.S.C0.toSet / w) * w =
      5 * r.P.e0 r.lay.S.kind * inp.mval V i r.lay.S.C0.toSet := by
    field_simp
  linarith

-- [OracleDenseF5Recut 396]
/-- The reserve of both layouts is the same. -/
lemma v2_layReserve (hr : r.ValidOP j₀ V inp) (a : Fin 2) :
    layReserve r.st a = layReserve r.st 0 := by
  unfold layReserve; rw [hr.reserve_eq a, hr.reserve_eq 0]

-- [OracleDenseF5Recut 401]
/-- **The interchange error fits a quarter of the reserve allowance** of `F5Hyp.short_src`. -/
theorem v2_interchange_fits (hinp : inp.Valid j₀ V) (hr : r.ValidOP j₀ V inp) (a : Fin 2)
    (i : Fin k) :
    4 * (5 * r.P.e0 r.lay.S.kind * inp.mval V i r.lay.S.C0.toSet) ≤
      a_tol TK.A_trial k inp.j / k * (θf k / 4 * inp.mval V i (optSet (layReserve r.st a))) := by
  have hk : 1 ≤ k := le_trans (by norm_num) hinp.two_le_k
  have hc := mval_nonneg (V := V) (inp := inp) i r.lay.S.C0.toSet
  have hα : 0 ≤ a_tol TK.A_trial k inp.j / k := by
    have : 0 ≤ a_tol TK.A_trial k inp.j := a_tol_nonneg hk _ _
    positivity
  have hθ := (θf_pos hk).le
  unfold layReserve
  rw [hr.reserve_eq a]
  cases hkind : r.lay.S.kind with
  | equal =>
      simp only [StockParams.e0, mul_zero, zero_mul]
      simp only [ite_true, List.head?_nil]
      have := mval_nonneg (V := V) (inp := inp) i (optSet none)
      positivity
  | comparable =>
      simp only [StockParams.e0, reduceCtorEq, ite_false, List.head?_cons, optSet_some]
      have hq : r.P.q = ypow k 498 := by
        rw [hr.P_prec.1]; unfold qS; rw [yp_def, ypow_def]
      rw [hq]
      have ha := OracleDensePrelimFull.a_tol_div_ge_of_valid hinp
      rw [ypow_def] at ha
      have e : ypow k 498 = ypow k 105 * ypow k 393 := ypow_add' k (by norm_num)
      have e2 : ypow k 105 = ypow k 22 * ypow k 83 := ypow_add' k (by norm_num)
      have h393 : ypow k 393 ≤ 1 / 1000 := (ypow_anti hk (by norm_num)).trans (ypow_one_le hk)
      have hp105 := (ypow_pos hk 105).le
      have hp22 := (ypow_pos hk 22).le
      have hp83 := (ypow_pos hk 83).le
      have h1 : 20 * ypow k 498 ≤ ypow k 22 * (ypow k 83 / 4) := by
        rw [e, e2]; nlinarith
      have h2 : ypow k 22 * (ypow k 83 / 4) ≤ a_tol TK.A_trial k inp.j / k * (θf k / 4) := by
        unfold θf
        exact mul_le_mul_of_nonneg_right ha (by positivity)
      nlinarith
  | fine =>
      simp only [StockParams.e0, reduceCtorEq, ite_false, List.head?_cons, optSet_some]
      have hη : r.P.η = ypow k 1411 := by
        rw [hr.P_prec.2.1]; unfold ηS; rw [yp_def, ypow_def]
      rw [hη]
      have ha := OracleDensePrelimFull.a_tol_div_ge_of_valid hinp
      rw [ypow_def] at ha
      have e : ypow k 1411 = ypow k 105 * ypow k 1306 := ypow_add' k (by norm_num)
      have e2 : ypow k 105 = ypow k 22 * ypow k 83 := ypow_add' k (by norm_num)
      have h1306 : ypow k 1306 ≤ 1 / 1000 := (ypow_anti hk (by norm_num)).trans (ypow_one_le hk)
      have hp105 := (ypow_pos hk 105).le
      have hp22 := (ypow_pos hk 22).le
      have hp83 := (ypow_pos hk 83).le
      have h1 : 20 * ypow k 1411 ≤ ypow k 22 * (ypow k 83 / 4) := by
        rw [e, e2]; nlinarith
      have h2 : ypow k 22 * (ypow k 83 / 4) ≤ a_tol TK.A_trial k inp.j / k * (θf k / 4) := by
        unfold θf
        exact mul_le_mul_of_nonneg_right ha (by positivity)
      nlinarith

-- [OracleDenseF5Recut 459]
/-- A piece of reference value `F` is nonempty. -/
lemma v2_nonempty_of_ref (hinp : inp.Valid j₀ V) (hr : r.ValidOP j₀ V inp) {S : CakeSlot}
    (h : (c2Bank inp r.full.sv).normVal V r.P.r_ref S.toSet = r.P.F) : S.toSet.Nonempty := by
  rw [v2_normVal hinp hr] at h
  have hF := r.P.hF_pos
  have : 0 < inp.mval V r.P.r_ref S.toSet := by
    by_contra hle
    push Not at hle
    have h0 : inp.mval V r.P.r_ref S.toSet = 0 := le_antisymm hle (mval_nonneg _ _)
    rw [h0, zero_div] at h
    linarith
  exact nonempty_of_pos this

-- [OracleDenseF5Recut 472]
/-- The special slot `i` is the public stock piece `i`. -/
lemma v2_special (hr : r.ValidOP j₀ V inp) :
    ∃ h8 : 8 ≤ r.lay.S.publicStockCount, ∀ i : Fin 8,
      atom r.lay.S (.sp i) = r.lay.S.publicStock ⟨i.val, Nat.lt_of_lt_of_le i.isLt h8⟩ := by
  obtain ⟨h8, hsp⟩ := hr.stock_valid.hSpecialFromPublic
  exact ⟨h8, fun i => hsp i⟩

-- [OracleDenseF5Recut 479]
/-- Every special slot is nonempty, and two different special slots are disjoint. -/
lemma v2_special_facts (hinp : inp.Valid j₀ V) (hr : r.ValidOP j₀ V inp) :
    (∀ i : Fin 8, (atom r.lay.S (.sp i)).toSet.Nonempty) ∧
    (∀ i i' : Fin 8, i ≠ i' → Disjoint (atom r.lay.S (.sp i)).toSet (atom r.lay.S (.sp i')).toSet) ∧
    (∀ (i : Fin 8) (jb : Fin k × Fin 2),
      Disjoint (atom r.lay.S (.sp i)).toSet (r.lay.S.homeBackup jb).toSet) := by
  have hS := hr.stock_valid
  obtain ⟨h8, hsp⟩ := v2_special hr
  refine ⟨fun i => ?_, fun i i' hne => ?_, fun i jb => ?_⟩
  · rw [hsp i]; exact v2_nonempty_of_ref hinp hr (hS.hPubRef _)
  · rw [hsp i, hsp i']
    refine hS.hDisjPub ?_
    intro h
    exact hne (Fin.ext (by simpa using congrArg Fin.val h))
  · rw [hsp i]; exact hS.hDisjPubHome _ jb

-- [OracleDenseF5Recut 495]
/-- Every home backup is nonempty. -/
lemma v2_home_nonempty (hinp : inp.Valid j₀ V) (hr : r.ValidOP j₀ V inp) (jb : Fin k × Fin 2) :
    (r.lay.S.homeBackup jb).toSet.Nonempty :=
  v2_nonempty_of_ref hinp hr (hr.stock_valid.hHomeRef jb)

-- [OracleDenseF5Recut 502]
/-- **The source layout meets `SwapHyp`**, and the hosts are interchangeable with every backup. -/
theorem v2_swapHyp (hinp : inp.Valid j₀ V) (hr : r.ValidOP j₀ V inp) (src : Fin 2)
    (cg : Fin k → List CakeSlot) :
    SwapHyp r.st.anchorHost (atom r.lay.S (.sp (tI src.rev))) (homeB r 0) (homeB r 1)
      (depot₀ inp) (intactGrants r.st src cg) ∧
    (∀ i l, (i, l) ∈ inp.G.edges ∨ (i, depot₀ inp) ∈ inp.G.edges →
      |inp.mval V i r.st.anchorHost.toSet - inp.mval V i (homeB r 0 l).toSet| ≤
        5 * r.P.e0 r.lay.S.kind * inp.mval V i r.lay.S.C0.toSet) ∧
    (∀ i l, (i, l) ∈ inp.G.edges ∨ (i, depot₀ inp) ∈ inp.G.edges →
      |inp.mval V i (atom r.lay.S (.sp (tI src.rev))).toSet - inp.mval V i (homeB r 1 l).toSet| ≤
        5 * r.P.e0 r.lay.S.kind * inp.mval V i r.lay.S.C0.toSet) := by
  obtain ⟨hne, hdisj, hdh⟩ := v2_special_facts hinp hr
  obtain ⟨h8, hsp⟩ := v2_special hr
  have hA : r.st.anchorHost = atom r.lay.S (.sp 6) := hr.anchor
  have hmem : ∀ {S : CakeSlot} {l : Fin k}, S ∈ (r.st.layout src).placed l →
      S ∈ intactGrants r.st src cg l := fun h => List.mem_append_left _ h
  have hpark := hr.parked src
  have hT : atom r.lay.S (.sp (tO src)) = atom r.lay.S (.sp (tI src.rev)) := by rw [OracleDenseC2Prelim.tO_eq]
  have hAT : (6 : Fin 8) ≠ tI src.rev := fun h => tI_ne_six src.rev h.symm
  refine ⟨⟨hmem (hA ▸ hpark.2.2.2), hmem (hT ▸ hpark.2.2.1),
    fun l => hmem (hr.homes src l 0), fun l => hmem (hr.homes src l 1),
    ?_, fun l => ?_, fun l => ?_, fun l => ?_, fun l => ?_, fun l l' => ?_, ?_, ?_⟩, ?_, ?_⟩
  · rw [hA]; exact ne_of_disj (hdisj _ _ hAT) (hne 6)
  · rw [hA]; exact ne_of_disj (hdh 6 (l, 0)) (hne 6)
  · rw [hA]; exact ne_of_disj (hdh 6 (l, 1)) (hne 6)
  · exact ne_of_disj (hdh _ (l, 0)) (hne _)
  · exact ne_of_disj (hdh _ (l, 1)) (hne _)
  · exact ne_of_disj (hr.stock_valid.hDisjHome (by simp)) (v2_home_nonempty hinp hr (l, 0))
  · rw [hA]; exact hne 6
  · exact hne _
  · intro i l hi
    rw [hA, hsp 6]; exact v2_home_interchange hinp hr (l, 0) _ i hi
  · intro i l hi
    rw [hsp]; exact v2_home_interchange hinp hr (l, 1) _ i hi

-- [OracleDenseF5Recut 537]
/-- **Every row values the anchor host at `99/100` of `F` of the working slot, at least.** -/
theorem v2_anchor_val (hinp : inp.Valid j₀ V) (hr : r.ValidOP j₀ V inp) (i : Fin k) :
    99 / 100 * (Fm k * inp.mval V i inp.W_slot.toSet) ≤ inp.mval V i r.st.anchorHost.toSet := by
  have hk : 1 ≤ k := le_trans (by norm_num) hinp.two_le_k
  obtain ⟨h8, hsp⟩ := v2_special hr
  have e := hsp 6
  rw [← hr.anchor] at e
  have h := hr.stock_valid.hPubFTest ⟨(6 : Fin 8).val, Nat.lt_of_lt_of_le (Fin.isLt _) h8⟩ i
  rw [← e, v2_normVal hinp hr, v2_F hr, hr.P_prec.2.2] at h
  have hδ := OracleDenseC2Prelim.δS_τR_le hk
  have hτ := (OracleDenseC2Prelim.τR_pos hk).le
  rw [← AF5_Fm_eq] at hδ
  have hw := hinp.mval_pos i
  have h1 := (abs_le.mp h).1
  have h2 : Fm k - δS k ≤ inp.mval V i r.st.anchorHost.toSet / inp.mval V i inp.W_slot.toSet := by
    linarith
  rw [le_div_iff₀ hw] at h2
  have hF := (Fm_pos hk).le
  nlinarith

end

section
open LeanCubic.UpperBound.OracleDenseF5Recut
open LeanCubic.UpperBound
open LeanCubic.UpperBound.TrialToolkit
open LeanCubic.UpperBound.OracleDenseTypes
open LeanCubic.UpperBound.OracleDenseAuditF5
open LeanCubic.UpperBound.OracleDenseAuditG3
open LeanCubic.UpperBound.OracleDenseG3Restore
open LeanCubic.UpperBound.OracleDenseG3F5Bridge
open LeanCubic.UpperBound.OracleDenseH1Recut
open LeanCubic.UpperBound.OracleDenseBlockPrelim
open LeanCubic.UpperBound.OracleDenseF1Transfer
open LeanCubic.UpperBound.OracleDenseF1Complete
open LeanCubic.UpperBound.OracleDensePrelimV2
open LeanCubic.UpperBound.OracleDenseC2Prelim (atom wI tI wO tO depot₀ AIdx c2Bank)
open Set MeasureTheory
open scoped BigOperators

open Classical

variable {n K k : ℕ} {C_w : ℝ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k}
  {j₀ : ℕ}


-- [OracleDenseF5Recut 576]
/-- What the hand-off of Section F.5 knows about the preliminary stage and the two layout
records. -/
structure RecutCtx (C_w : ℝ) (j₀ : ℕ) (V : Fin n → CakeValuation) (inp : EnclosedLevelInput n K k)
    (r : PrelimV2Ready n K k) (steps : Fin 2 → List (ChildStep n K k))
    (recut : Fin 2 → Fin k → List CakeSlot) : Prop where
  hCw : 0 ≤ C_w
  inp_valid : inp.Valid j₀ V
  dense : inp.j ≤ GlobalComplexity.levelsH K
  ready : r.ValidOP j₀ V inp
  record : ∀ a, LayoutRecord.Valid C_w j₀ V inp (r.st.layout a).child (steps a)
  cover : ∀ a t, (steps a).getLast? = some t →
    SetCover (r.st.layout a).child.W_slot.toSet (recut a) (outRest t.input.W_slot t.out)

end

section
open LeanCubic.UpperBound.OracleDenseF5Recut
open LeanCubic.UpperBound
open LeanCubic.UpperBound.TrialToolkit
open LeanCubic.UpperBound.OracleDenseTypes
open LeanCubic.UpperBound.OracleDenseAuditF5
open LeanCubic.UpperBound.OracleDenseAuditG3
open LeanCubic.UpperBound.OracleDenseG3Restore
open LeanCubic.UpperBound.OracleDenseG3F5Bridge
open LeanCubic.UpperBound.OracleDenseH1Recut
open LeanCubic.UpperBound.OracleDenseBlockPrelim
open LeanCubic.UpperBound.OracleDenseF1Transfer
open LeanCubic.UpperBound.OracleDenseF1Complete
open LeanCubic.UpperBound.OracleDensePrelimV2
open LeanCubic.UpperBound.OracleDenseC2Prelim (atom wI tI wO tO depot₀ AIdx c2Bank)
open Set MeasureTheory
open scoped BigOperators

open Classical

variable {n K k : ℕ} {C_w : ℝ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k}
  {j₀ : ℕ}

variable {r : PrelimV2Ready n K k} {steps : Fin 2 → List (ChildStep n K k)}
  {recut : Fin 2 → Fin k → List CakeSlot}


-- [OracleDenseF5Recut 590]
lemma RecutCtx.reserve_le (hc : RecutCtx C_w j₀ V inp r steps recut) (a : Fin 2) :
    (r.st.layout a).reserve.length ≤ 1 := by
  rw [hc.ready.reserve_eq a]; split_ifs <;> simp

-- [OracleDenseF5Recut 594]
lemma RecutCtx.last (hc : RecutCtx C_w j₀ V inp r steps recut) (a : Fin 2) :
    ∃ t, (steps a).getLast? = some t := by
  obtain ⟨s, rest, hsteps, -⟩ := (hc.record a).head
  rw [hsteps, List.getLast?_eq_some_getLast (List.cons_ne_nil _ _)]
  exact ⟨_, rfl⟩

-- [OracleDenseF5Recut 601]
/-- The last child's facts on the recut grants of layout `a`. -/
lemma RecutCtx.lastFacts (hc : RecutCtx C_w j₀ V inp r steps recut) (a : Fin 2)
    {t : ChildStep n K k} (ht : (steps a).getLast? = some t) :
    SlotCover inp.W_slot (intactGrants r.st a (recut a))
        ((OracleDenseHandOff.lastHeld t).map TK.WeightedSlot.slot ++ (layReserve r.st a).toList) ∧
      HeldOK K inp.j (OracleDenseHandOff.lastHeld t) ∧
      inp.G.IsPerfectMatching (OracleDenseHandOff.lastMatch t) :=
  last_child_facts hc.hCw hc.inp_valid hc.ready.st_valid hc.ready.ext_valid a (hc.reserve_le a)
    (hc.record a) ht (hc.cover a t ht)

-- [OracleDenseF5Recut 611]
/-- The anchor host lies whole at the depot, and it is not a shell grant. -/
lemma anchor_facts_v2 (hinp : inp.Valid j₀ V) (hr : r.ValidOP j₀ V inp) (a : Fin 2) :
    r.st.anchorHost ∈ (r.st.layout a).placed (depot₀ inp) ∧
    ∀ l, r.st.anchorHost ≠ (r.st.layout a).shellGrants l := by
  obtain ⟨hne, hdisj, -⟩ := v2_special_facts hinp hr
  have hA : r.st.anchorHost = atom r.lay.S (.sp 6) := hr.anchor
  refine ⟨hA ▸ (hr.parked a).2.2.2, fun l => ?_⟩
  have hsub : ((r.st.layout a).shellGrants l).toSet ⊆ (atom r.lay.S (.sp (tI a))).toSet := by
    rw [(hr.shells a).1]; exact hr.lay_ok.sgT a l
  have hd : Disjoint r.st.anchorHost.toSet ((r.st.layout a).shellGrants l).toSet := by
    rw [hA]; exact (hdisj 6 (tI a) (fun h => tI_ne_six a h.symm)).mono_right hsub
  exact ne_of_disj hd (hA ▸ hne 6)

-- [OracleDenseF5Recut 624]
/-- **The retained grants are the intact grants, reordered.** -/
lemma retGrants_perm (hinp : inp.Valid j₀ V) (hr : r.ValidOP j₀ V inp) {hk : 1 ≤ k} (dst : Fin 2)
    (hP : IsConsecutiveShellPartition hk (atom r.lay.S (.sp (tI dst))) (shellByPos inp r.st dst))
    (sR sS c0 dem : Fin k → ℝ) (l : Fin k) :
    (intactGrants r.st dst (recut dst) l).Perm
      ((mkF5Data inp r hk dst steps recut hP sR sS c0 dem).retGrants
        (mkF5Data inp r hk dst steps recut hP sR sS c0 dem).shellGrants
        [(mkF5Data inp r hk dst steps recut hP sR sS c0 dem).anchorHost] l) := by
  set d := mkF5Data inp r hk dst steps recut hP sR sS c0 dem
  have hS : d.shellGrants (d.titleOrder.symm l) = (r.st.layout dst).shellGrants l := by
    show shellByPos inp r.st dst ((shellTitle (depot₀ inp)).symm l) = _
    unfold shellByPos; rw [Equiv.apply_symm_apply]
  have hz : (d.titleOrder.symm l).val = 0 ↔ l = depot₀ inp := by
    rw [d.pos_zero_iff]
    show l = shellTitle (depot₀ inp) ⟨0, hk⟩ ↔ _
    rw [shellTitle_zero hk]
  have hsg : (r.st.layout dst).shellGrants l ∈ (r.st.layout dst).placed l :=
    hr.st_valid.shell_placed dst l
  obtain ⟨hAd, hAne⟩ := anchor_facts_v2 hinp hr dst
  unfold F5Data.retGrants F5Data.shellPart
  rw [hS]
  change (intactGrants r.st dst (recut dst) l).Perm (((r.st.layout dst).shellGrants l ::
    if (d.titleOrder.symm l).val = 0 then [r.st.anchorHost] else []) ++
    retBase inp r.st dst (recut dst) l)
  unfold retBase intactGrants
  by_cases hl : l = depot₀ inp
  · have h0 : (d.titleOrder.symm l).val = 0 := hz.mpr hl
    rw [ite_eq_left h0, ite_eq_left hl]
    subst hl
    have h1 := List.perm_cons_erase hsg
    have hA1 : r.st.anchorHost ∈ ((r.st.layout dst).placed (depot₀ inp)).erase
        ((r.st.layout dst).shellGrants (depot₀ inp)) :=
      (List.mem_erase_of_ne (hAne _)).mpr hAd
    have h2 := List.perm_cons_erase hA1
    have h3 := h1.trans (h2.cons _)
    simpa using h3.append_right (recut dst (depot₀ inp))
  · have h0 : ¬ (d.titleOrder.symm l).val = 0 := fun h => hl (hz.mp h)
    rw [ite_eq_right h0, ite_eq_right hl]
    simpa using (List.perm_cons_erase hsg).append_right (recut dst l)

-- [OracleDenseF5Recut 676]
/-- The last child's tolerance is at most an eighth of `a_j / k`. -/
lemma lastTol_le (hinp : inp.Valid j₀ V) (hdense : inp.j ≤ GlobalComplexity.levelsH K)
    (t : ChildStep n K k) :
    OracleDenseHandOff.lastTol K k inp.j t ≤ a_tol TK.A_trial k inp.j / k / 8 := by
  have hlev := childLevel hinp hdense
  have hk : 1 ≤ k := hlev.hk
  have e : a_tol TK.A_trial k (inp.j + 1) / k = a_tol TK.A_trial k inp.j / k / 8 := by
    rw [a_tol_succ]; ring
  have ha : 0 ≤ a_tol TK.A_trial k inp.j / k / 8 := by
    have := a_tol_nonneg hk TK.A_trial inp.j; positivity
  unfold OracleDenseHandOff.lastTol
  split
  · rw [← e]; exact hlev.u_le_a
  · rw [← e]; exact hlev.u_le_a
  · rw [e]
  · exact ha

end

section
open LeanCubic.UpperBound.OracleDenseF5Recut
open LeanCubic.UpperBound
open LeanCubic.UpperBound.TrialToolkit
open LeanCubic.UpperBound.OracleDenseTypes
open LeanCubic.UpperBound.OracleDenseAuditF5
open LeanCubic.UpperBound.OracleDenseAuditG3
open LeanCubic.UpperBound.OracleDenseG3Restore
open LeanCubic.UpperBound.OracleDenseG3F5Bridge
open LeanCubic.UpperBound.OracleDenseH1Recut
open LeanCubic.UpperBound.OracleDenseBlockPrelim
open LeanCubic.UpperBound.OracleDenseF1Transfer
open LeanCubic.UpperBound.OracleDenseF1Complete
open LeanCubic.UpperBound.OracleDensePrelimV2
open LeanCubic.UpperBound.OracleDenseC2Prelim (atom wI tI wO tO depot₀ AIdx c2Bank)
open Set MeasureTheory
open scoped BigOperators

open Classical

variable {n K k : ℕ} {C_w : ℝ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k}
  {j₀ : ℕ} {r : PrelimV2Ready n K k} {steps : Fin 2 → List (ChildStep n K k)}
  {recut : Fin 2 → Fin k → List CakeSlot}


-- [OracleDenseF5Recut 1727]
/-- The shells of the retained layout are the consecutive cut of `T_dst`. -/
lemma shellByPos_part (hr : r.ValidOP j₀ V inp) (hk : 1 ≤ k) (a : Fin 2) :
    IsConsecutiveShellPartition hk (atom r.lay.S (.sp (tI a))) (shellByPos inp r.st a) := by
  have h := (hr.shells a).2 hk
  have e : shellByPos inp r.st a = fun i => r.lay.sg a (shellTitle (depot₀ inp) i) := by
    funext i; unfold shellByPos; rw [(hr.shells a).1]
  rw [e]; exact h

end

section
open LeanCubic.UpperBound.OracleDenseF5Recut
open LeanCubic.UpperBound
open LeanCubic.UpperBound.TrialToolkit
open LeanCubic.UpperBound.OracleDenseTypes
open LeanCubic.UpperBound.OracleDenseAuditF5
open LeanCubic.UpperBound.OracleDenseAuditG3
open LeanCubic.UpperBound.OracleDenseG3Restore
open LeanCubic.UpperBound.OracleDenseG3F5Bridge
open LeanCubic.UpperBound.OracleDenseH1Recut
open LeanCubic.UpperBound.OracleDenseBlockPrelim
open LeanCubic.UpperBound.OracleDenseF1Transfer
open LeanCubic.UpperBound.OracleDenseF1Complete
open LeanCubic.UpperBound.OracleDensePrelimV2
open LeanCubic.UpperBound.OracleDenseC2Prelim (atom wI tI wO tO depot₀ AIdx c2Bank)
open Set MeasureTheory
open scoped BigOperators

variable {n K k : ℕ} {C_w : ℝ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k}
  {j₀ : ℕ} {r : PrelimV2Ready n K k}


-- [OracleDenseF5Recut 1991]
/-- **The extended invariant from a decomposition.** If the grants `g` of layout `a`'s working slot
hold, title by title and up to order, the family pieces of a block-ordered shape (with any
consecutive shell cut and at most two broken home pairs), further pieces `X` with at most
`1500 m + 400` in total, and the recut grants of the layout's record, then `g` satisfies the
extended fragmentation invariant at level `j`. -/
theorem frag_of_decomp (hinp : inp.Valid j₀ V) (hdense : inp.j ≤ GlobalComplexity.levelsH K)
    (hr : r.ValidOP j₀ V inp) (a : Fin 2) {steps : List (ChildStep n K k)}
    (hrec : LayoutRecord.Valid C_w j₀ V inp (r.st.layout a).child steps)
    (hshrink : ∀ t ∈ steps, (inp.G.numEdges : ℝ) - (t.input.G.numEdges : ℝ) ≤
      GlobalComplexity.budgetA K (GlobalComplexity.levelsH K))
    (hco : ∀ x y, inp.reader x = inp.reader y →
      (r.st.layout a).child.reader x = (r.st.layout a).child.reader y)
    {β : Type*} [DecidableEq β] (blk : Fin k → β)
    (hstepFrag : ∀ t ∈ steps, DenseOutFrag2 K (inp.j + 1) t.input.G t.input.reader
      (refineBlk inp.G (r.st.layout a).child.reader blk) t.out)
    {recut : Fin k → List CakeSlot}
    (hpost : RecutPost V (r.st.layout a).child.G (r.st.layout a).child.reader blk
      (listGrants steps) recut)
    (hB : (Finset.univ.image blk).card ≤ Bmax K) (hc : ContigBlk (blk ∘ (stockOrder k).symm))
    (hk : 1 ≤ k) {Ts : CakeSlot} {Fs : Fin k → CakeSlot}
    (hFs : IsConsecutiveShellPartition hk Ts fun i => Fs (shellTitle r.lay.d i))
    (Eh : Finset (Fin k)) (hEh : Eh.card ≤ 2) (X : Fin k → List CakeSlot)
    (hX : ∑ l, (X l).length ≤ 1500 * GlobalComplexity.stockM K inp.j + 400)
    {g : Fin k → List CakeSlot} (hpw : GrantsPW g)
    (hg : ∀ l, (g l).Perm (famOf r.lay Fs Eh l ++ X l ++ recut l)) :
    DenseGrantsFrag2 K inp.j inp.G inp.reader blk g := by
  obtain ⟨s, rest, hsteps, -⟩ := hrec.head
  subst hsteps
  have hst := hr.st_valid
  set pl : Fin k → List CakeSlot := fun l => famOf r.lay Fs Eh l ++ X l with hpl
  have hperm : ∀ l, (g l).Perm (pl l ++ (recut l ++ [])) := by
    intro l; simpa [hpl, List.append_assoc] using hg l
  have hpw' : GrantsPW fun l => pl l ++ (recut l ++ []) := hpw.perm hperm
  have hpwpl : GrantsPW pl := by
    have := hpw'.split.1
    exact this
  obtain ⟨hruns, hlen⟩ := shapeRuns (blk := blk) hk hr.lay_ok.toV2 hr.P_k hr.pos_eq (hr.base_raw hk) hFs
    hc Eh X (g := pl) (fun l => List.Perm.refl _) hpwpl
  have hm := hr.P_m
  have hX' : ownX K inp.j = 2000 * GlobalComplexity.stockM K inp.j + 500 := by
    unfold ownX; rw [min_eq_left hdense]
  have hfrag := denseGrantsFrag2_of_layout hinp hdense (hst.child_valid a) (hst.child_j a)
    (hst.child_frame a).2.2.2 hco hrec hshrink blk hstepFrag hpost pl (fun _ => []) hpw'
    (fun l => (X l).length) (fun l => by
      have := hlen l
      simp only [List.length_nil, add_zero]
      unfold P0; omega)
    (by rw [hX']; omega)
    (by
      have e : (fun l => pl l ++ ([] : List CakeSlot)) = pl := funext fun l => List.append_nil _
      rw [e]
      unfold ownRuns
      rw [hX', ← hm]
      have hB3 : 3 * (Finset.univ.image blk).card ≤ 16 * (Bmax K + 1) := by
        have := Nat.mul_le_mul_left 3 hB
        generalize Bmax K = Bm at this ⊢
        omega
      rw [hm] at hruns
      generalize Bmax K = Bm at hB3 ⊢
      omega)
  exact frag2_perm hfrag hperm

end

section
open LeanCubic.UpperBound.OracleDenseF5Recut
open LeanCubic.UpperBound
open LeanCubic.UpperBound.TrialToolkit
open LeanCubic.UpperBound.OracleDenseTypes
open LeanCubic.UpperBound.OracleDenseAuditF5
open LeanCubic.UpperBound.OracleDenseAuditG3
open LeanCubic.UpperBound.OracleDenseG3Restore
open LeanCubic.UpperBound.OracleDenseG3F5Bridge
open LeanCubic.UpperBound.OracleDenseH1Recut
open LeanCubic.UpperBound.OracleDenseBlockPrelim
open LeanCubic.UpperBound.OracleDenseF1Transfer
open LeanCubic.UpperBound.OracleDenseF1Complete
open LeanCubic.UpperBound.OracleDensePrelimV2
open LeanCubic.UpperBound.OracleDenseC2Prelim (atom wI tI wO tO depot₀ AIdx c2Bank)
open Set MeasureTheory
open scoped BigOperators

open Classical

variable {n K k : ℕ} {C_w : ℝ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k}
  {j₀ : ℕ} {r : PrelimV2Ready n K k}


-- [OracleDenseF5Recut 2076]
/-- The pieces of layout `a` at title `l`: the shell grant, at the depot the anchor host, and the
rest. -/
lemma placed_perm (hr : r.ValidOP j₀ V inp) (a : Fin 2) (l : Fin k) :
    ((r.st.layout a).placed l).Perm
      (((r.st.layout a).shellGrants l :: if l = depot₀ inp then [r.st.anchorHost] else []) ++
        restPl inp r a l) := by
  rw [hr.placed_eq, placedL_eq, (hr.shells a).1, hr.anchor]
  unfold restPl heldAt
  rw [hr.lay_d]
  rw [← Multiset.coe_eq_coe]
  by_cases hl : l = depot₀ inp
  · simp only [hl, ↓reduceIte, List.map_append, List.map_cons, List.map_nil, extraV2, ex5,
      ← Multiset.coe_add, ← Multiset.cons_coe, ← Multiset.singleton_add, Multiset.coe_nil,
      add_zero, List.cons_append, List.nil_append]
    abel
  · simp only [hl, ↓reduceIte, List.map_cons, List.append_nil, ← Multiset.coe_add,
      ← Multiset.cons_coe, ← Multiset.singleton_add, List.cons_append, List.nil_append]
    abel

-- [OracleDenseF5Recut 2094]
/-- The intact grants are the shell grant, at the depot the anchor host, and the retained base. -/
lemma intact_perm_retBase (hinp : inp.Valid j₀ V) (hr : r.ValidOP j₀ V inp) (a : Fin 2)
    (cg : Fin k → List CakeSlot) (l : Fin k) :
    (intactGrants r.st a cg l).Perm
      (((r.st.layout a).shellGrants l :: if l = depot₀ inp then [r.st.anchorHost] else []) ++
        retBase inp r.st a cg l) := by
  have hsg : (r.st.layout a).shellGrants l ∈ (r.st.layout a).placed l :=
    hr.st_valid.shell_placed a l
  obtain ⟨hAd, hAne⟩ := anchor_facts_v2 hinp hr a
  unfold retBase intactGrants
  by_cases hl : l = depot₀ inp
  · rw [ite_eq_left hl, ite_eq_left hl]
    subst hl
    have h1 := List.perm_cons_erase hsg
    have hA1 : r.st.anchorHost ∈ ((r.st.layout a).placed (depot₀ inp)).erase
        ((r.st.layout a).shellGrants (depot₀ inp)) :=
      (List.mem_erase_of_ne (hAne _)).mpr hAd
    have h2 := List.perm_cons_erase hA1
    have h3 := h1.trans (h2.cons _)
    simpa using h3.append_right (cg (depot₀ inp))
  · rw [ite_eq_right hl, ite_eq_right hl]
    simpa using (List.perm_cons_erase hsg).append_right (cg l)

-- [OracleDenseF5Recut 2117]
/-- The retained base is the rest of the layout's pieces and the recut grants. -/
lemma retBase_perm (hinp : inp.Valid j₀ V) (hr : r.ValidOP j₀ V inp) (a : Fin 2)
    (cg : Fin k → List CakeSlot) (l : Fin k) :
    (retBase inp r.st a cg l).Perm (restPl inp r a l ++ cg l) := by
  have h1 := intact_perm_retBase (cg := cg) hinp hr a l
  have h2 : (intactGrants r.st a cg l).Perm
      ((((r.st.layout a).shellGrants l :: if l = depot₀ inp then [r.st.anchorHost] else []) ++
        restPl inp r a l) ++ cg l) := (placed_perm hr a l).append_right (cg l)
  rw [List.append_assoc] at h2
  exact (List.perm_append_left_iff _).mp (h1.symm.trans h2)

-- [OracleDenseF5Recut 2140]
/-- **A division of the retained account decomposes**: up to order, title `l` holds its family
pieces with the rebalanced shell grants, the further pieces `Xret`, and its recut grants. -/
lemma rebGrants_perm (hinp : inp.Valid j₀ V) (hr : r.ValidOP j₀ V inp) {hk : 1 ≤ k} {dst : Fin 2}
    {steps : Fin 2 → List (ChildStep n K k)} {recut : Fin 2 → Fin k → List CakeSlot}
    {hP : IsConsecutiveShellPartition hk (atom r.lay.S (.sp (tI dst))) (shellByPos inp r.st dst)}
    {sR sS c0 dem : Fin k → ℝ} (G' : Fin k → CakeSlot) (xR : ℝ) (l : Fin k) :
    ((mkF5Data inp r hk dst steps recut hP sR sS c0 dem).rebGrants G' xR l).Perm
      (famOf r.lay (fun t => G' ((shellTitle (depot₀ inp)).symm t)) ∅ l ++
        Xret inp r dst (fun t => G' ((shellTitle (depot₀ inp)).symm t))
          (r.st.anchorHost.suffixAt xR) l ++ recut dst l) := by
  set d := mkF5Data inp r hk dst steps recut hP sR sS c0 dem
  have hz : (d.titleOrder.symm l).val = 0 ↔ l = depot₀ inp := by
    rw [d.pos_zero_iff]
    show l = shellTitle (depot₀ inp) ⟨0, hk⟩ ↔ _
    rw [shellTitle_zero hk]
  have e1 : d.rebGrants G' xR l = (G' ((shellTitle (depot₀ inp)).symm l) ::
      (if l = depot₀ inp then [r.st.anchorHost.suffixAt xR] else [])) ++
      retBase inp r.st dst (recut dst) l := by
    unfold F5Data.rebGrants F5Data.retGrants F5Data.shellPart
    by_cases hl : l = depot₀ inp
    · rw [ite_eq_left (hz.mpr hl), ite_eq_left hl]; rfl
    · rw [ite_eq_right (fun h => hl (hz.mp h)), ite_eq_right hl]; rfl
  rw [e1]
  refine ((retBase_perm hinp hr dst (recut dst) l).append_left _).trans ?_
  rw [← List.append_assoc]
  refine List.Perm.append_right _ ?_
  unfold famOf Xret restPl
  rw [hr.lay_d]
  rw [← Multiset.coe_eq_coe]
  by_cases hl : l = depot₀ inp
  · subst hl
    by_cases hu : UnpromT r.lay.S (depot₀ inp) <;>
      simp only [hu, ↓reduceIte, Finset.notMem_empty, not_false_eq_true, and_true,
        List.cons_append, List.nil_append, List.append_nil,
        ← Multiset.cons_coe, ← Multiset.singleton_add, ← Multiset.coe_add] <;> abel
  · by_cases hu : UnpromT r.lay.S l <;>
      simp only [hl, hu, ↓reduceIte, Finset.notMem_empty, not_false_eq_true, and_true,
        List.cons_append, List.nil_append, List.append_nil,
        ← Multiset.cons_coe, ← Multiset.singleton_add] <;> abel

-- [OracleDenseF5Recut 2179]
/-- The further pieces of a division of the retained account are few. -/
lemma sum_Xret_le (hr : r.ValidOP j₀ V inp) (a : Fin 2) (Fs : Fin k → CakeSlot) (suf : CakeSlot) :
    ∑ l, (Xret inp r a Fs suf l).length ≤ 1026 * r.P.m + 31 := by
  classical
  have hS := hr.stock_valid
  have hprom := card_promTitles_le hS
  have hnf := OracleDenseC2Prelim.nf_le_m hS
  have hdep := hr.depT_len
  have hpub := hr.pub_len
  have e : ∀ l, (Xret inp r a Fs suf l).length =
      (if l = depot₀ inp then 7 + r.lay.depT.length else 0) +
        (if UnpromT r.lay.S l then 0 else 2) + nArmOf r.lay.site r.lay.d l +
          (pubOf r l).length := by
    intro l
    unfold Xret
    rw [← length_armsAt]
    by_cases hl : l = depot₀ inp
    · subst hl
      by_cases hu : UnpromT r.lay.S (depot₀ inp) <;> simp [hu, ex5] <;> omega
    · by_cases hu : UnpromT r.lay.S l
      · simp [hl, hu]
      · simp [hl, hu]; omega
  simp only [e, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have h2 : ∑ l : Fin k, (if UnpromT r.lay.S l then 0 else 2) = 2 * (promTitles r.lay.S).card := by
    rw [Finset.card_eq_sum_ones, Finset.mul_sum]
    unfold promTitles
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun l _ => ?_
    split_ifs <;> simp_all
  rw [h2, sum_nArmOf]
  omega

end

section
open LeanCubic.UpperBound.OracleDenseF5Recut
open LeanCubic.UpperBound
open LeanCubic.UpperBound.TrialToolkit
open LeanCubic.UpperBound.OracleDenseTypes
open LeanCubic.UpperBound.OracleDenseAuditF5
open LeanCubic.UpperBound.OracleDenseAuditG3
open LeanCubic.UpperBound.OracleDenseG3Restore
open LeanCubic.UpperBound.OracleDenseG3F5Bridge
open LeanCubic.UpperBound.OracleDenseH1Recut
open LeanCubic.UpperBound.OracleDenseBlockPrelim
open LeanCubic.UpperBound.OracleDenseF1Transfer
open LeanCubic.UpperBound.OracleDenseF1Complete
open LeanCubic.UpperBound.OracleDensePrelimV2
open LeanCubic.UpperBound.OracleDenseC2Prelim (atom wI tI wO tO depot₀ AIdx c2Bank)
open Set MeasureTheory
open scoped BigOperators

open Classical

variable {n K k : ℕ} {C_w : ℝ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k}
  {j₀ : ℕ} {r : PrelimV2Ready n K k} {steps : Fin 2 → List (ChildStep n K k)}
  {recut : Fin 2 → Fin k → List CakeSlot}


-- [OracleDenseF5Recut 2283]
/-- Where the family pieces and the recut grants of layout `a` lie. -/
lemma famOf_recut_where (hr : r.ValidOP j₀ V inp) (hc : RecutCtx C_w j₀ V inp r steps recut)
    (a : Fin 2) (Eh : Finset (Fin k)) (l : Fin k) {y : CakeSlot}
    (hy : y ∈ famOf r.lay (r.lay.sg a) Eh l ++ recut a l) :
    y.toSet ⊆ (atom r.lay.S .baseR).toSet ∨ y.toSet ⊆ (atom r.lay.S (.sp (tI a))).toSet ∨
      (l ∉ Eh ∧ (y = atom r.lay.S (.home l 0) ∨ y = atom r.lay.S (.home l 1))) ∨
      y.toSet ⊆ (atom r.lay.S (.sp (wI a))).toSet := by
  rcases List.mem_append.mp hy with hy | hy
  · unfold famOf at hy
    simp only [List.mem_append, List.mem_singleton] at hy
    rcases hy with rfl | hy | hy
    · exact Or.inl (hr.lay_ok.baseS l)
    · split_ifs at hy
      · simp at hy
      · rw [List.mem_singleton] at hy; subst hy; exact Or.inr (Or.inl (hr.lay_ok.sgT a l))
    · split_ifs at hy with hu
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
        exact Or.inr (Or.inr (Or.inl ⟨hu.2, hy⟩))
      · simp at hy
  · obtain ⟨t, ht⟩ := hc.last a
    have hsub := (hc.cover a t ht).grant_subset l
    rw [hr.W_slot a] at hsub
    exact Or.inr (Or.inr (Or.inr ((OracleDenseAuditG3.subset_slotListSet hy).trans hsub)))

-- [OracleDenseF5Recut 2312]
/-- A special slot other than the source layout's working slot and shell avoids its family pieces
and recut grants. -/
lemma special_not_mem (hinp : inp.Valid j₀ V) (hr : r.ValidOP j₀ V inp)
    (hc : RecutCtx C_w j₀ V inp r steps recut) (a : Fin 2) (Eh : Finset (Fin k)) (l : Fin k)
    {i : Fin 8} (hiT : i ≠ tI a) (hiW : i ≠ wI a) :
    atom r.lay.S (.sp i) ∉ ((famOf r.lay (r.lay.sg a) Eh l ++ recut a l : List CakeSlot) :
      Multiset CakeSlot) := by
  obtain ⟨hne, hdisj, hdh⟩ := v2_special_facts hinp hr
  obtain ⟨h8, hsp⟩ := v2_special hr
  refine not_mem_of_disj (hne i) fun y hy => ?_
  rcases famOf_recut_where hr hc a Eh l hy with h | h | ⟨-, rfl | rfl⟩ | h
  · rw [hsp i]; exact (hr.stock_valid.hDisjBaseAll.1 _).symm.mono_right h
  · exact (hdisj i (tI a) hiT).mono_right h
  · exact hdh i (l, 0)
  · exact hdh i (l, 1)
  · exact (hdisj i (wI a) hiW).mono_right h

-- [OracleDenseF5Recut 2328]
/-- A home backup of a broken pair avoids the family pieces and recut grants of its title. -/
lemma home_not_mem (hinp : inp.Valid j₀ V) (hr : r.ValidOP j₀ V inp)
    (hc : RecutCtx C_w j₀ V inp r steps recut) (a : Fin 2) {Eh : Finset (Fin k)} {l : Fin k}
    (hl : l ∈ Eh) (b : Fin 2) :
    atom r.lay.S (.home l b) ∉ ((famOf r.lay (r.lay.sg a) Eh l ++ recut a l : List CakeSlot) :
      Multiset CakeSlot) := by
  obtain ⟨-, -, hdh⟩ := v2_special_facts hinp hr
  refine not_mem_of_disj (v2_home_nonempty hinp hr (l, b)) fun y hy => ?_
  rcases famOf_recut_where hr hc a Eh l hy with h | h | ⟨hn, -⟩ | h
  · exact (hr.stock_valid.hDisjBaseAll.2.1 (l, b)).symm.mono_right h
  · exact (hdh (tI a) (l, b)).symm.mono_right h
  · exact absurd hl hn
  · exact (hdh (wI a) (l, b)).symm.mono_right h

-- [OracleDenseF5Recut 2352]
/-- The family pieces of a title are among the layout's pieces. -/
lemma famOf_le_placed (hr : r.ValidOP j₀ V inp) (a : Fin 2) (Eh : Finset (Fin k)) (l : Fin k) :
    (famOf r.lay (r.lay.sg a) Eh l : Multiset CakeSlot) ≤
      ((r.st.layout a).placed l : Multiset CakeSlot) := by
  have hp := placed_perm hr a l
  rw [← Multiset.coe_eq_coe] at hp
  rw [hp, Multiset.le_iff_exists_add]
  refine ⟨((if l = depot₀ inp then [r.lay.sg a l] else []) ++
    ((if l = depot₀ inp then [r.st.anchorHost] else []) ++
      ((if UnpromT r.lay.S l ∧ l ∉ Eh then [] else
        [atom r.lay.S (.home l 0), atom r.lay.S (.home l 1)]) ++
      ((armsAt r.lay l).map (atom r.lay.S) ++
        ((if l = depot₀ inp then (ex5 r.lay.S.numForeground a).map (atom r.lay.S) ++
          r.lay.depT.map Prod.fst else []) ++ pubOf r l))))), ?_⟩
  unfold famOf restPl
  rw [hr.lay_d, (hr.shells a).1]
  by_cases hl : l = depot₀ inp
  · subst hl
    by_cases hu : UnpromT r.lay.S (depot₀ inp) ∧ depot₀ inp ∉ Eh
    · rw [ite_eq_left hu, ite_eq_left hu]
      simp only [ite_true, List.cons_append, List.nil_append]
      simp only [← Multiset.cons_coe, ← Multiset.singleton_add, ← Multiset.coe_add]
      abel
    · rw [ite_eq_right hu, ite_eq_right hu]
      simp only [ite_true, List.cons_append, List.nil_append]
      simp only [← Multiset.cons_coe, ← Multiset.singleton_add, ← Multiset.coe_add]
      abel
  · by_cases hu : UnpromT r.lay.S l ∧ l ∉ Eh
    · rw [ite_eq_left hu, ite_eq_left hu]
      simp only [hl, ite_false, List.cons_append, List.nil_append]
      simp only [← Multiset.cons_coe, ← Multiset.singleton_add, ← Multiset.coe_add]
      abel
    · rw [ite_eq_right hu, ite_eq_right hu]
      simp only [hl, ite_false, List.cons_append, List.nil_append, List.append_nil]
      simp only [← Multiset.cons_coe, ← Multiset.singleton_add, ← Multiset.coe_add]
      abel

-- [OracleDenseF5Recut 2399]
/-- The four moves of the source layout, counted as multisets. -/
lemma swap_add (hinp : inp.Valid j₀ V) (hr : r.ValidOP j₀ V inp) (src : Fin 2)
    (cg : Fin k → List CakeSlot) (lR lQ l : Fin k) :
    ∃ m a : Multiset CakeSlot,
      (swapGrants r.st.anchorHost (atom r.lay.S (.sp (tI src.rev))) (homeB r 0) (homeB r 1)
          (depot₀ inp) (intactGrants r.st src cg) lR lQ l : Multiset CakeSlot) + m =
        (intactGrants r.st src cg l : Multiset CakeSlot) + a ∧
      (∀ x ∈ m, x = r.st.anchorHost ∨ x = atom r.lay.S (.sp (tI src.rev)) ∨
        (l = lR ∧ x = homeB r 0 lR) ∨ (l = lQ ∧ x = homeB r 1 lQ)) ∧
      Multiset.card m = (if depot₀ inp ≠ lR ∧ l = depot₀ inp then 1 else 0) +
        (if depot₀ inp ≠ lQ ∧ l = depot₀ inp then 1 else 0) +
        (if lR ≠ depot₀ inp ∧ l = lR then 1 else 0) + (if lQ ≠ depot₀ inp ∧ l = lQ then 1 else 0) ∧
      Multiset.card a = (if depot₀ inp ≠ lR ∧ l = lR then 1 else 0) +
        (if depot₀ inp ≠ lQ ∧ l = lQ then 1 else 0) +
        (if lR ≠ depot₀ inp ∧ l = depot₀ inp then 1 else 0) +
        (if lQ ≠ depot₀ inp ∧ l = depot₀ inp then 1 else 0) := by
  obtain ⟨hs, -, -⟩ := v2_swapHyp hinp hr src cg
  set A := r.st.anchorHost
  set T := atom r.lay.S (.sp (tI src.rev))
  set g := intactGrants r.st src cg
  set dep := depot₀ inp
  have hT1 : T ∈ movePiece A dep lR g dep := (mem_movePiece_of_ne hs.A_ne_T.symm dep).mpr hs.hT
  have hB2 : homeB r 0 lR ∈ movePiece T dep lQ (movePiece A dep lR g) lR := by
    rw [mem_movePiece_of_ne (hs.T_ne_B₀ lR).symm, mem_movePiece_of_ne (hs.A_ne_B₀ lR).symm]
    exact hs.hB₀ lR
  have hB3 : homeB r 1 lQ ∈ movePiece (homeB r 0 lR) lR dep
      (movePiece T dep lQ (movePiece A dep lR g)) lQ := by
    rw [mem_movePiece_of_ne (hs.B₀_ne_B₁ lR lQ).symm, mem_movePiece_of_ne (hs.T_ne_B₁ lQ).symm,
      mem_movePiece_of_ne (hs.A_ne_B₁ lQ).symm]
    exact hs.hB₁ lQ
  have e1 := movePiece_add (b := lR) hs.hA l
  have e2 := movePiece_add (b := lQ) hT1 l
  have e3 := movePiece_add (b := dep) hB2 l
  have e4 := movePiece_add (b := dep) hB3 l
  set m1 : Multiset CakeSlot := if dep ≠ lR ∧ l = dep then {A} else 0
  set m2 : Multiset CakeSlot := if dep ≠ lQ ∧ l = dep then {T} else 0
  set m3 : Multiset CakeSlot := if lR ≠ dep ∧ l = lR then {homeB r 0 lR} else 0
  set m4 : Multiset CakeSlot := if lQ ≠ dep ∧ l = lQ then {homeB r 1 lQ} else 0
  set a1 : Multiset CakeSlot := if dep ≠ lR ∧ l = lR then {A} else 0
  set a2 : Multiset CakeSlot := if dep ≠ lQ ∧ l = lQ then {T} else 0
  set a3 : Multiset CakeSlot := if lR ≠ dep ∧ l = dep then {homeB r 0 lR} else 0
  set a4 : Multiset CakeSlot := if lQ ≠ dep ∧ l = dep then {homeB r 1 lQ} else 0
  refine ⟨m1 + m2 + m3 + m4, a1 + a2 + a3 + a4, ?_, ?_, ?_, ?_⟩
  · unfold swapGrants
    calc _ = ((movePiece (homeB r 1 lQ) lQ dep (movePiece (homeB r 0 lR) lR dep
            (movePiece T dep lQ (movePiece A dep lR g))) l : Multiset CakeSlot) + m4) + m3 + m2 + m1 := by
          abel
      _ = (movePiece (homeB r 0 lR) lR dep (movePiece T dep lQ (movePiece A dep lR g)) l : Multiset CakeSlot) +
            a4 + m3 + m2 + m1 := by rw [e4]
      _ = ((movePiece (homeB r 0 lR) lR dep (movePiece T dep lQ (movePiece A dep lR g)) l : Multiset CakeSlot) +
            m3) + m2 + m1 + a4 := by abel
      _ = (movePiece T dep lQ (movePiece A dep lR g) l : Multiset CakeSlot) + a3 + m2 + m1 + a4 := by
          rw [e3]
      _ = ((movePiece T dep lQ (movePiece A dep lR g) l : Multiset CakeSlot) + m2) + m1 + a3 + a4 := by
          abel
      _ = (movePiece A dep lR g l : Multiset CakeSlot) + a2 + m1 + a3 + a4 := by rw [e2]
      _ = ((movePiece A dep lR g l : Multiset CakeSlot) + m1) + a2 + a3 + a4 := by abel
      _ = (g l : Multiset CakeSlot) + a1 + a2 + a3 + a4 := by rw [e1]
      _ = _ := by abel
  · intro x hx
    simp only [Multiset.mem_add, m1, m2, m3, m4] at hx
    rcases hx with ((hx | hx) | hx) | hx
    · split_ifs at hx
      · exact Or.inl (Multiset.mem_singleton.mp hx)
      · simp at hx
    · split_ifs at hx
      · exact Or.inr (Or.inl (Multiset.mem_singleton.mp hx))
      · simp at hx
    · split_ifs at hx with h
      · exact Or.inr (Or.inr (Or.inl ⟨h.2, Multiset.mem_singleton.mp hx⟩))
      · simp at hx
    · split_ifs at hx with h
      · exact Or.inr (Or.inr (Or.inr ⟨h.2, Multiset.mem_singleton.mp hx⟩))
      · simp at hx
  · simp only [m1, m2, m3, m4, Multiset.card_add]
    split_ifs <;> simp
  · simp only [a1, a2, a3, a4, Multiset.card_add]
    split_ifs <;> simp

-- [OracleDenseF5Recut 2500]
/-- **The two-crop account holds the family pieces and the recut grants of the source layout**,
with the titles `lR` and `lQ` as broken home pairs. -/
theorem crop_le (hinp : inp.Valid j₀ V) (hr : r.ValidOP j₀ V inp)
    (hc : RecutCtx C_w j₀ V inp r steps recut) {hk : 1 ≤ k} {dst : Fin 2}
    {hP : IsConsecutiveShellPartition hk (atom r.lay.S (.sp (tI dst))) (shellByPos inp r.st dst)}
    {sR sS c0 dem : Fin k → ℝ} (lR lQ : Fin k) (xR : ℝ) (Q : CakeSlot) (l : Fin k) :
    ((famOf r.lay (r.lay.sg dst.rev) {lR, lQ} l : Multiset CakeSlot) + recut dst.rev l) ≤
      ((mkF5Data inp r hk dst steps recut hP sR sS c0 dem).cropGrants lR lQ xR Q l :
        Multiset CakeSlot) := by
  set src := dst.rev with hsrc
  set d := mkF5Data inp r hk dst steps recut hP sR sS c0 dem
  obtain ⟨m, a, hma, hm, -, -⟩ := swap_add hinp hr src (recut src) lR lQ l
  obtain ⟨hs, -, -⟩ := v2_swapHyp hinp hr src (recut src)
  have hsr : src.rev = dst := Fin.rev_rev dst
  rw [hsr] at hma hm hs
  obtain ⟨u, hu⟩ := hc.last src
  have h0 := SetCover.ofSlotCover (hc.lastFacts src hu).1
  have hperm := srcGrants_perm h0 hs lR lQ l
  set A := r.st.anchorHost
  set T := atom r.lay.S (.sp (tI dst))
  set S : Multiset CakeSlot := (srcRestOf A T (homeB r 0) (homeB r 1) (depot₀ inp)
    (intactGrants r.st src (recut src)) lR lQ l : Multiset CakeSlot)
  set HA : Multiset CakeSlot := (hostPart [A] [T] lR lQ l : Multiset CakeSlot)
  have hW : (swapGrants A T (homeB r 0) (homeB r 1) (depot₀ inp)
      (intactGrants r.st src (recut src)) lR lQ l : Multiset CakeSlot) = HA + S := by
    rw [Multiset.coe_eq_coe.mpr hperm, ← Multiset.coe_add]
  have hcrop : (d.cropGrants lR lQ xR Q l : Multiset CakeSlot) =
      (hostPart [d.anchorHost.suffixAt xR] [d.shell.prefixAt Q.leftEnd, d.shell.suffixAt Q.rightEnd]
        lR lQ l : Multiset CakeSlot) + S := by
    unfold F5Data.cropGrants
    rw [← Multiset.coe_add]
    rfl
  set F : Multiset CakeSlot := (famOf r.lay (r.lay.sg src) {lR, lQ} l : Multiset CakeSlot) +
    recut src l
  have hFg : F ≤ (intactGrants r.st src (recut src) l : Multiset CakeSlot) := by
    show _ ≤ (((r.st.layout src).placed l ++ recut src l : List CakeSlot) : Multiset CakeSlot)
    rw [← Multiset.coe_add]
    exact add_le_add (famOf_le_placed hr src {lR, lQ} l) le_rfl
  have hG : (intactGrants r.st src (recut src) l : Multiset CakeSlot) ≤ HA + S + m := by
    calc _ ≤ (intactGrants r.st src (recut src) l : Multiset CakeSlot) + a :=
          Multiset.le_add_right _ _
      _ = _ := by rw [← hma, hW]
  have hF : F ≤ (d.cropGrants lR lQ xR Q l : Multiset CakeSlot) + (HA + m) := by
    rw [hcrop]
    calc F ≤ HA + S + m := hFg.trans hG
      _ = S + (HA + m) := by abel
      _ ≤ _ := add_le_add (Multiset.le_add_left _ _) le_rfl
  refine le_of_le_add_disj hF fun x hx => ?_
  have hF' : F = ((famOf r.lay (r.lay.sg src) {lR, lQ} l ++ recut src l : List CakeSlot) :
      Multiset CakeSlot) := by rw [← Multiset.coe_add]
  have hAn : A ∉ F := by
    rw [hF']
    have e : A = atom r.lay.S (.sp 6) := hr.anchor
    rw [e]
    exact special_not_mem hinp hr hc src {lR, lQ} l (tI_ne_six src).symm (six_ne_wI src)
  have hTn : T ∉ F := by
    rw [hF']
    exact special_not_mem hinp hr hc src {lR, lQ} l (tI_rev_ne dst) (tI_ne_wI_rev dst)
  have hB0 : l = lR → homeB r 0 lR ∉ F := by
    rintro rfl
    rw [hF']
    exact home_not_mem hinp hr hc src (by simp) 0
  have hB1 : l = lQ → homeB r 1 lQ ∉ F := by
    rintro rfl
    rw [hF']
    exact home_not_mem hinp hr hc src (by simp) 1
  rcases Multiset.mem_add.mp hx with hx | hx
  · rcases mem_hostPart (Multiset.mem_coe.mp hx) with ⟨-, h⟩ | ⟨-, h⟩
    · rw [List.mem_singleton.mp h]; exact hAn
    · rw [List.mem_singleton.mp h]; exact hTn
  · rcases hm x hx with rfl | rfl | ⟨hl, rfl⟩ | ⟨hl, rfl⟩
    · exact hAn
    · exact hTn
    · exact hB0 hl
    · exact hB1 hl

-- [OracleDenseF5Recut 2595]
/-- **The two-crop account holds one piece more than the source layout.** -/
theorem crop_card_sum (hinp : inp.Valid j₀ V) (hr : r.ValidOP j₀ V inp)
    (hc : RecutCtx C_w j₀ V inp r steps recut) {hk : 1 ≤ k} {dst : Fin 2}
    {hP : IsConsecutiveShellPartition hk (atom r.lay.S (.sp (tI dst))) (shellByPos inp r.st dst)}
    {sR sS c0 dem : Fin k → ℝ} (lR lQ : Fin k) (xR : ℝ) (Q : CakeSlot) :
    ∑ l, ((mkF5Data inp r hk dst steps recut hP sR sS c0 dem).cropGrants lR lQ xR Q l).length =
      ∑ l, (intactGrants r.st dst.rev (recut dst.rev) l).length + 1 := by
  set src := dst.rev with hsrc
  set d := mkF5Data inp r hk dst steps recut hP sR sS c0 dem
  have hsr : src.rev = dst := Fin.rev_rev dst
  obtain ⟨hs, -, -⟩ := v2_swapHyp hinp hr src (recut src)
  rw [hsr] at hs
  obtain ⟨u, hu⟩ := hc.last src
  have h0 := SetCover.ofSlotCover (hc.lastFacts src hu).1
  have key : ∀ l, (d.cropGrants lR lQ xR Q l).length +
      ((if l = lR then 1 else 0) + (if l = lQ then 1 else 0)) +
      ((if depot₀ inp ≠ lR ∧ l = depot₀ inp then 1 else 0) + (if depot₀ inp ≠ lQ ∧ l = depot₀ inp then 1 else 0) +
        (if lR ≠ depot₀ inp ∧ l = lR then 1 else 0) + (if lQ ≠ depot₀ inp ∧ l = lQ then 1 else 0)) =
      (intactGrants r.st src (recut src) l).length +
      ((if depot₀ inp ≠ lR ∧ l = lR then 1 else 0) + (if depot₀ inp ≠ lQ ∧ l = lQ then 1 else 0) +
        (if lR ≠ depot₀ inp ∧ l = depot₀ inp then 1 else 0) + (if lQ ≠ depot₀ inp ∧ l = depot₀ inp then 1 else 0)) +
      ((if l = lR then 1 else 0) + (if l = lQ then 2 else 0)) := by
    intro l
    obtain ⟨m, a, hma, -, hcm, hca⟩ := swap_add hinp hr src (recut src) lR lQ l
    rw [hsr] at hma
    have hperm := srcGrants_perm h0 hs lR lQ l
    have n1 := congrArg Multiset.card hma
    rw [Multiset.card_add, Multiset.card_add, Multiset.coe_card, Multiset.coe_card, hcm, hca] at n1
    have n2 := hperm.length_eq
    rw [List.length_append, length_hostPart] at n2
    have n3 : (d.cropGrants lR lQ xR Q l).length =
        (hostPart [d.anchorHost.suffixAt xR] [d.shell.prefixAt Q.leftEnd, d.shell.suffixAt Q.rightEnd]
          lR lQ l).length + (d.srcRest lR lQ l).length := List.length_append
    rw [length_hostPart] at n3
    have n4 : d.srcRest lR lQ l = srcRestOf r.st.anchorHost (atom r.lay.S (.sp (tI dst)))
        (homeB r 0) (homeB r 1) (depot₀ inp) (intactGrants r.st src (recut src)) lR lQ l := rfl
    rw [n4] at n3
    simp only [List.length_cons, List.length_nil, zero_add, Nat.reduceAdd] at n2 n3
    omega
  have hsum := congrArg (fun f : Fin k → ℕ => ∑ l, f l) (funext key)
  simp only [Finset.sum_add_distrib] at hsum
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true, sum_ite_and_eq] at hsum
  omega

-- [OracleDenseF5Recut 2639]
/-- The layout's pieces at a title are its family pieces and a few more. -/
lemma placed_len_eq (hr : r.ValidOP j₀ V inp) (a : Fin 2) (Fs : Fin k → CakeSlot)
    (Eh : Finset (Fin k)) (l : Fin k) :
    ((r.st.layout a).placed l).length = (famOf r.lay Fs Eh l).length +
      ((if l = depot₀ inp then 7 + r.lay.depT.length else 0) + nArmOf r.lay.site r.lay.d l +
        (if UnpromT r.lay.S l ∧ l ∉ Eh then 0 else 2) + (pubOf r l).length) := by
  rw [(placed_perm hr a l).length_eq, ← length_armsAt]
  unfold famOf restPl
  rw [hr.lay_d]
  by_cases hl : l = depot₀ inp
  · subst hl
    by_cases hu : UnpromT r.lay.S (depot₀ inp) ∧ depot₀ inp ∉ Eh <;> simp [hu, ex5] <;> omega
  · by_cases hu : UnpromT r.lay.S l ∧ l ∉ Eh
    · simp [hl, hu]; omega
    · simp [hl, hu]; omega

-- [OracleDenseF5Recut 2655]
/-- **The layout's pieces outside the family pieces are `O(m)`.** -/
lemma sum_placed_le (hr : r.ValidOP j₀ V inp) (a : Fin 2) (Fs : Fin k → CakeSlot)
    (Eh : Finset (Fin k)) :
    ∑ l, ((r.st.layout a).placed l).length ≤
      ∑ l, (famOf r.lay Fs Eh l).length + (1026 * r.P.m + 31 + 2 * Eh.card) := by
  have hS := hr.stock_valid
  have hprom := card_promTitles_le hS
  have hnf := OracleDenseC2Prelim.nf_le_m hS
  have hdep := hr.depT_len
  have hpub := hr.pub_len
  simp only [placed_len_eq hr a Fs Eh, Finset.sum_add_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]
  rw [sum_nArmOf]
  have h2 : ∑ l : Fin k, (if UnpromT r.lay.S l ∧ l ∉ Eh then 0 else 2) ≤
      2 * (promTitles r.lay.S).card + 2 * Eh.card := by
    have : ∀ l : Fin k, (if UnpromT r.lay.S l ∧ l ∉ Eh then 0 else 2) ≤
        (if UnpromT r.lay.S l then 0 else 2) + (if l ∈ Eh then 2 else 0) := by
      intro l; by_cases h1 : UnpromT r.lay.S l <;> by_cases h2 : l ∈ Eh <;> simp [h1, h2]
    refine (Finset.sum_le_sum fun l _ => this l).trans (le_of_eq ?_)
    rw [Finset.sum_add_distrib]
    congr 1
    · rw [Finset.card_eq_sum_ones, Finset.mul_sum]
      unfold promTitles
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun l _ => ?_
      split_ifs <;> simp_all
    · rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, smul_eq_mul, mul_comm]
  omega

-- [OracleDenseF5Recut 2702]
/-- The rebalanced shells, by title, are a consecutive cut in the depot-first stock order. -/
lemma rebal_part (hr : r.ValidOP j₀ V inp) {hk : 1 ≤ k} {dst : Fin 2}
    {hP : IsConsecutiveShellPartition hk (atom r.lay.S (.sp (tI dst))) (shellByPos inp r.st dst)}
    {sR sS c0 dem : Fin k → ℝ} {G' : Fin k → CakeSlot}
    (hpart : IsConsecutiveShellPartition (mkF5Data inp r hk dst steps recut hP sR sS c0 dem).hk
      (mkF5Data inp r hk dst steps recut hP sR sS c0 dem).shell G') :
    IsConsecutiveShellPartition hk (atom r.lay.S (.sp (tI dst)))
      fun i => (fun t => G' ((shellTitle (depot₀ inp)).symm t)) (shellTitle r.lay.d i) := by
  rw [hr.lay_d]
  show IsConsecutiveShellPartition hk _
    (fun i => G' ((shellTitle (depot₀ inp)).symm (shellTitle (depot₀ inp) i)))
  simp only [Equiv.symm_apply_apply]
  exact hpart

-- [OracleDenseF5Recut 2717]
/-- **Every outcome of the Section F.5 stage satisfies the extended fragmentation invariant**
(`F5FragOK`), from the children's guarantees and the recut. -/
theorem f5FragOK_of (hc : RecutCtx C_w j₀ V inp r steps recut) {β : Type*} [DecidableEq β]
    {blk : Fin k → β} (hch : ChildrenOK C_w j₀ V inp blk r.st steps)
    (hrok : ∀ a, RecutOK V r.st blk a (steps a) (recut a))
    (hco : ∀ a x y, inp.reader x = inp.reader y →
      (r.st.layout a).child.reader x = (r.st.layout a).child.reader y)
    (hB : (Finset.univ.image blk).card ≤ Bmax K) (hcontig : ContigBlk (blk ∘ (stockOrder k).symm))
    (dst : Fin 2) : F5FragOK C_w V inp blk r steps recut dst := by
  intro hk hP sR sS c0 dem out hshape hsem
  have hinp := hc.inp_valid
  have hr := hc.ready
  have hdense := hc.dense
  set d := mkF5Data inp r hk dst steps recut hP sR sS c0 dem with hd_def
  have hpw := grantsPW_outGrants hsem
  have hm : r.P.m = GlobalComplexity.stockM K inp.j := hr.P_m
  have hcap : divSlotCap K (inp.j + 1) ≤ GlobalComplexity.stockM K inp.j :=
    OracleDenseHandOff.divSlotCap_succ_le_stockM hinp.K_cutoff hdense
  have hdec : ∀ (a : Fin 2) {Ts : CakeSlot} {Fs : Fin k → CakeSlot},
      IsConsecutiveShellPartition hk Ts (fun i => Fs (shellTitle r.lay.d i)) →
      ∀ (Eh : Finset (Fin k)), Eh.card ≤ 2 → ∀ (X : Fin k → List CakeSlot),
      ∑ l, (X l).length ≤ 1500 * GlobalComplexity.stockM K inp.j + 400 →
      ∀ {g : Fin k → List CakeSlot}, GrantsPW g →
      (∀ l, (g l).Perm (famOf r.lay Fs Eh l ++ X l ++ recut a l)) →
      DenseGrantsFrag2 K inp.j inp.G inp.reader blk g :=
    fun a _ _ hFs Eh hEh X hX _ hpw hg => frag_of_decomp hinp hdense hr a (hc.record a)
      (hch.shrink a) (hco a) blk (hch.frag a) (hrok a).2.2 hB hcontig hk hFs Eh hEh X hX hpw hg
  -- the length of the retained held chart
  have hlenE : d.E.length ≤ divSlotCap K (inp.j + 1) + 3 := by
    obtain ⟨t, ht⟩ := hc.last dst
    show (recHeld (steps dst)).length ≤ _
    rw [recHeld_of ht]
    exact lastHeld_length_le (hch.Elen dst t (List.mem_of_getLast? ht))
  have hlenC : d.C.toList.length ≤ 1 := by cases d.C <;> simp
  rcases hshape with ⟨D, i₁, i₂, rfl⟩ | ⟨G', xR, hpart, rfl⟩ | ⟨G', xR, sE, sC, sR', kind, hpart, rfl⟩ |
      ⟨lR, lQ, xR, Q, rate, sC, sR', sQ, kind, hQ, rfl⟩
  · exact denseOutFrag2_discrepancy K inp.j inp.G inp.reader blk D i₁ i₂
  · -- a completion on the rebalanced grants
    have hX := sum_Xret_le hr dst (fun t => G' ((shellTitle (depot₀ inp)).symm t))
      (r.st.anchorHost.suffixAt xR)
    unfold DenseOutFrag2 outGrants
    refine hdec dst (Fs := fun t => G' ((shellTitle (depot₀ inp)).symm t)) (rebal_part hr hpart)
      ∅ (by simp)
      (fun l => Xret inp r dst (fun t => G' ((shellTitle (depot₀ inp)).symm t))
        (r.st.anchorHost.suffixAt xR) l ++ (if l = depot₀ inp then d.retRest ++ [d.anchor xR] else []))
      ?_ (by simpa [outGrants] using hpw) (fun l => ?_)
    · rw [Finset.sum_congr rfl fun l _ => List.length_append, Finset.sum_add_distrib]
      have e : ∑ l : Fin k, (if l = depot₀ inp then d.retRest ++ [d.anchor xR] else []).length =
          d.retRest.length + 1 := by
        rw [Finset.sum_eq_single (depot₀ inp)]
        · simp
        · intro l _ hl; simp [hl]
        · simp
      rw [e]
      have : d.retRest.length ≤ divSlotCap K (inp.j + 1) + 4 := by
        unfold F5Data.retRest; rw [List.length_append, List.length_map]; omega
      omega
    · have h := rebGrants_perm (steps := steps) (recut := recut) (hP := hP) (sR := sR) (sS := sS)
        (c0 := c0) (dem := dem) hinp hr G' xR l
      rw [mkF5Data_depot hk]
      refine (h.append_right _).trans ?_
      simp only [List.append_assoc]
      exact List.Perm.append_left _ (List.Perm.append_left _ List.perm_append_comm)
  · -- a division of the retained account
    have hX := sum_Xret_le hr dst (fun t => G' ((shellTitle (depot₀ inp)).symm t))
      (r.st.anchorHost.suffixAt xR)
    unfold DenseOutFrag2 outGrants
    refine hdec dst (Fs := fun t => G' ((shellTitle (depot₀ inp)).symm t)) (rebal_part hr hpart)
      ∅ (by simp)
      (fun l => Xret inp r dst (fun t => G' ((shellTitle (depot₀ inp)).symm t))
        (r.st.anchorHost.suffixAt xR) l) (by omega) (by simpa [outGrants] using hpw) (fun l => ?_)
    exact rebGrants_perm (steps := steps) (recut := recut) (hP := hP) (sR := sR) (sS := sS)
        (c0 := c0) (dem := dem) hinp hr G' xR l
  · -- a division of the two-crop account
    set src := dst.rev
    have hFs : IsConsecutiveShellPartition hk (atom r.lay.S (.sp (tI src)))
        fun i => r.lay.sg src (shellTitle r.lay.d i) := by
      rw [hr.lay_d]; exact (hr.shells src).2 hk
    have hle := fun l => crop_le (steps := steps) (recut := recut) (hP := hP) (sR := sR) (sS := sS)
      (c0 := c0) (dem := dem) hinp hr hc lR lQ xR Q l
    have hperm := fun l => perm_of_le (hle l)
    have hsum : ∑ l, (d.cropGrants lR lQ xR Q l).length =
        ∑ l, (intactGrants r.st src (recut src) l).length + 1 :=
      crop_card_sum (steps := steps) (recut := recut) (hP := hP) (sR := sR) (sS := sS)
        (c0 := c0) (dem := dem) hinp hr hc lR lQ xR Q
    have hpl := sum_placed_le hr src (r.lay.sg src) {lR, lQ}
    have hEh : ({lR, lQ} : Finset (Fin k)).card ≤ 2 := Finset.card_le_two
    set X : Fin k → List CakeSlot := fun l =>
      (((d.cropGrants lR lQ xR Q l : Multiset CakeSlot) -
        ((famOf r.lay (r.lay.sg src) {lR, lQ} l : Multiset CakeSlot) + recut src l)).toList)
    have hlen : ∀ l, (d.cropGrants lR lQ xR Q l).length =
        (famOf r.lay (r.lay.sg src) {lR, lQ} l).length + (X l).length + (recut src l).length := by
      intro l
      have := (hperm l).length_eq
      simpa only [List.length_append] using this
    have hint : ∀ l, (intactGrants r.st src (recut src) l).length =
        ((r.st.layout src).placed l).length + (recut src l).length := fun l => List.length_append
    have hsX : ∑ l, (X l).length ≤ 1500 * GlobalComplexity.stockM K inp.j + 400 := by
      have h1 : ∑ l, (d.cropGrants lR lQ xR Q l).length =
          ∑ l, (famOf r.lay (r.lay.sg src) {lR, lQ} l).length + ∑ l, (X l).length +
            ∑ l, (recut src l).length := by
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun l _ => hlen l
      have h2 : ∑ l, (intactGrants r.st src (recut src) l).length =
          ∑ l, ((r.st.layout src).placed l).length + ∑ l, (recut src l).length := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun l _ => hint l
      omega
    unfold DenseOutFrag2 outGrants
    exact hdec src hFs {lR, lQ} hEh X hsX (by simpa [outGrants] using hpw) hperm

end

section
open LeanCubic.UpperBound.OracleDenseF5ProbeBridge
open LeanCubic.UpperBound
open LeanCubic.UpperBound.TrialToolkit
open LeanCubic.UpperBound.OracleDenseTypes
open LeanCubic.UpperBound.OracleDenseAuditF5
open LeanCubic.UpperBound.OracleDenseAuditG3
open LeanCubic.UpperBound.OracleDenseG3Restore
open LeanCubic.UpperBound.OracleDenseG3F5Bridge
open LeanCubic.UpperBound.OracleDenseH1Recut
open LeanCubic.UpperBound.OracleDenseBlockPrelim
open LeanCubic.UpperBound.OracleDenseF1Transfer
open LeanCubic.UpperBound.OracleDenseF1Complete
open LeanCubic.UpperBound.OracleDensePrelimV2
open LeanCubic.UpperBound.OracleDenseHandOff
open LeanCubic.UpperBound.OracleDenseF5Probe
open LeanCubic.UpperBound.OracleDenseF5Recut (spI spareHost mkF5Data shellByPos recHeld recMatch
  recHeld_of recMatch_of retBase homeB F5DoneShape F5Extra F5FragOK SmallEData)
open LeanCubic.UpperBound.OracleDenseC2Prelim (atom wI tI wO tO depot₀ AIdx c2Bank)
open Set MeasureTheory
open scoped BigOperators

variable {n K k : ℕ}

variable {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {j₀ : ℕ}
  {r : PrelimV2Ready n K k} {st : DensePrelimState n K k}


-- [OracleDenseF5ProbeBridge 181]
lemma _root_.LeanCubic.UpperBound.OracleDenseF5ProbeBridge.SamePhys.reserve_leOP (h : SamePhys r st) (hr : r.ValidOP j₀ V inp) (a : Fin 2) :
    (st.layout a).reserve.length ≤ 1 := by
  rw [h.reserve a, hr.reserve_eq a]; split_ifs <;> simp

-- [OracleDenseF5ProbeBridge 186]
/-- The compression error of `st` fits the anchor, in the call's units. -/
lemma _root_.LeanCubic.UpperBound.OracleDenseF5ProbeBridge.SamePhys.bErr_fitOP' (h : SamePhys r st) (hr : r.ValidOP j₀ V inp) (i : Fin k) :
    KtaxF k * st.bErr i ≤ Fm k * inp.mval V i inp.W_slot.toSet / (200 * k) := by
  have := h.bErr_fit i; rwa [hr.sv_eq] at this

-- [OracleDenseF5ProbeBridge 198]
open LeanCubic.UpperBound.OracleDenseC2Prelim (qS ηS δS) in
/-- **The spare hosts meet the hypotheses of the probe** (Lemma A.4): each lies in the working
slot, avoids the working slot of its layout, and is worth at least half of it to every row. The
last fact is the stock's `F`-test, `F - δ ≥ (F + δ) / 2`. -/
theorem v2_spare_hyp (hinp : inp.Valid j₀ V) (hr : r.ValidOP j₀ V inp) (h : SamePhys r st) :
    (∀ a, (spareHost r a).toSet ⊆ inp.W_slot.toSet) ∧
    (∀ a, Disjoint (st.layout a).child.W_slot.toSet (spareHost r a).toSet) ∧
    (∀ a row, (V (inp.reader row)).val (st.layout a).child.W_slot.toSet / 2 ≤
      (V (inp.reader row)).val (spareHost r a).toSet) := by
  have hk : 1 ≤ k := le_trans (by norm_num) hinp.two_le_k
  obtain ⟨h8, hsp⟩ := v2_special hr
  obtain ⟨-, hdisj, -⟩ := v2_special_facts hinp hr
  have hW : ∀ a, (st.layout a).child.W_slot = atom r.lay.S (.sp (wI a)) :=
    fun a => (h.W_slot a).trans (hr.W_slot a)
  -- the `F`-test of a special slot, in the row's measure
  have hF : ∀ (i : Fin 8) (row : Fin k),
      |inp.mval V row (atom r.lay.S (.sp i)).toSet / inp.mval V row inp.W_slot.toSet - Fm k| ≤
        δS k := by
    intro i row
    have h1 := hr.stock_valid.hPubFTest ⟨i.val, Nat.lt_of_lt_of_le i.isLt h8⟩ row
    rw [← hsp i, v2_normVal hinp hr, v2_F hr,
      hr.P_prec.2.2] at h1
    exact h1
  refine ⟨fun a => ?_, fun a => ?_, fun a row => ?_⟩
  · unfold spareHost
    rw [hsp]
    exact hr.stock_valid.hPubSub _
  · rw [hW a]; unfold spareHost
    exact hdisj _ _ (spI_ne_wI a).symm
  · have hδ := OracleDenseC2Prelim.δS_τR_le hk
    have hτ := (OracleDenseC2Prelim.τR_pos hk).le
    rw [← AF5_Fm_eq] at hδ
    have hw := hinp.mval_pos row
    have h1 := (abs_le.mp (hF (wI a) row)).2
    have h2 := (abs_le.mp (hF (spI a) row)).1
    have h1' : inp.mval V row (atom r.lay.S (.sp (wI a))).toSet ≤
        (Fm k + δS k) * inp.mval V row inp.W_slot.toSet := by
      have : inp.mval V row (atom r.lay.S (.sp (wI a))).toSet / inp.mval V row inp.W_slot.toSet ≤
          Fm k + δS k := by linarith
      rwa [div_le_iff₀ hw] at this
    have h2' : (Fm k - δS k) * inp.mval V row inp.W_slot.toSet ≤
        inp.mval V row (atom r.lay.S (.sp (spI a))).toSet := by
      have : Fm k - δS k ≤
          inp.mval V row (atom r.lay.S (.sp (spI a))).toSet / inp.mval V row inp.W_slot.toSet := by
        linarith
      rwa [le_div_iff₀ hw] at this
    have hFp := Fm_pos hk
    have hδ0 : 0 ≤ δS k := (OracleDenseC2Prelim.δS_pos hk).le
    rw [hW a]; unfold spareHost
    show inp.mval V row _ / 2 ≤ inp.mval V row _
    nlinarith

end

section
open LeanCubic.UpperBound.OracleDenseF5ProbeBridge
open LeanCubic.UpperBound
open LeanCubic.UpperBound.TrialToolkit
open LeanCubic.UpperBound.OracleDenseTypes
open LeanCubic.UpperBound.OracleDenseAuditF5
open LeanCubic.UpperBound.OracleDenseAuditG3
open LeanCubic.UpperBound.OracleDenseG3Restore
open LeanCubic.UpperBound.OracleDenseG3F5Bridge
open LeanCubic.UpperBound.OracleDenseH1Recut
open LeanCubic.UpperBound.OracleDenseBlockPrelim
open LeanCubic.UpperBound.OracleDenseF1Transfer
open LeanCubic.UpperBound.OracleDenseF1Complete
open LeanCubic.UpperBound.OracleDensePrelimV2
open LeanCubic.UpperBound.OracleDenseHandOff
open LeanCubic.UpperBound.OracleDenseF5Probe
open LeanCubic.UpperBound.OracleDenseF5Recut (spI spareHost mkF5Data shellByPos recHeld recMatch
  recHeld_of recMatch_of retBase homeB F5DoneShape F5Extra F5FragOK SmallEData)
open LeanCubic.UpperBound.OracleDenseC2Prelim (atom wI tI wO tO depot₀ AIdx c2Bank)
open Set MeasureTheory
open scoped BigOperators

variable {n K k : ℕ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {j₀ : ℕ}


-- [OracleDenseF5ProbeBridge 281]
/-- **The child's tolerance and the slack of the transfer fit a quarter of `a_j / k`.** The
tolerance alone may reach `a_j / (8k)` exactly (`lastTol_le`), so the sum is
bounded by `a_j / (4k)`, which the bounds of `F5Hyp` absorb. -/
lemma lastTol_add_xi_le (hinp : inp.Valid j₀ V) (hdense : inp.j ≤ GlobalComplexity.levelsH K)
    (t : ChildStep n K k) :
    lastTol K k inp.j t + xiTol k ≤ a_tol TK.A_trial k inp.j / k / 4 := by
  have h1 := lastTol_le hinp hdense t
  have h2 := xiTol_le_atol hinp
  linarith

end

section
open LeanCubic.UpperBound.OracleDenseF5ProbeBridge
open LeanCubic.UpperBound
open LeanCubic.UpperBound.TrialToolkit
open LeanCubic.UpperBound.OracleDenseTypes
open LeanCubic.UpperBound.OracleDenseAuditF5
open LeanCubic.UpperBound.OracleDenseAuditG3
open LeanCubic.UpperBound.OracleDenseG3Restore
open LeanCubic.UpperBound.OracleDenseG3F5Bridge
open LeanCubic.UpperBound.OracleDenseH1Recut
open LeanCubic.UpperBound.OracleDenseBlockPrelim
open LeanCubic.UpperBound.OracleDenseF1Transfer
open LeanCubic.UpperBound.OracleDenseF1Complete
open LeanCubic.UpperBound.OracleDensePrelimV2
open LeanCubic.UpperBound.OracleDenseHandOff
open LeanCubic.UpperBound.OracleDenseF5Probe
open LeanCubic.UpperBound.OracleDenseF5Recut (spI spareHost mkF5Data shellByPos recHeld recMatch
  recHeld_of recMatch_of retBase homeB F5DoneShape F5Extra F5FragOK SmallEData)
open LeanCubic.UpperBound.OracleDenseC2Prelim (atom wI tI wO tO depot₀ AIdx c2Bank)
open Set MeasureTheory
open scoped BigOperators

variable {n K k : ℕ}


-- [OracleDenseF5ProbeBridge 337]
/-- **What the bridge knows about the call, the ready hand-off and the probe's state.** These are
the hypotheses of the probe on `st`, with the ready hand-off `r` placing the same pieces. -/
structure BridgeCtx (C_w : ℝ) (j₀ : ℕ) (V : Fin n → CakeValuation) (inp : EnclosedLevelInput n K k)
    (r : PrelimV2Ready n K k) (st : DensePrelimState n K k) (ext : DenseAuditExtData n K k)
    (steps : Fin 2 → List (ChildStep n K k)) (recut : Fin 2 → Fin k → List CakeSlot) : Prop where
  hCw : 0 ≤ C_w
  inp_valid : inp.Valid j₀ V
  dense : inp.j ≤ GlobalComplexity.levelsH K
  ready : r.ValidOP j₀ V inp
  same : SamePhys r st
  st_valid : st.Valid j₀ V inp
  ext_valid : DenseAuditExtValid j₀ V inp st ext
  record : ∀ a, LayoutRecord.Valid C_w j₀ V inp (st.layout a).child (steps a)
  cover : ∀ a t, (steps a).getLast? = some t →
    SetCover (st.layout a).child.W_slot.toSet (recut a) (outRest t.input.W_slot t.out)

end

section
open LeanCubic.UpperBound.OracleDenseF5ProbeBridge
open LeanCubic.UpperBound
open LeanCubic.UpperBound.TrialToolkit
open LeanCubic.UpperBound.OracleDenseTypes
open LeanCubic.UpperBound.OracleDenseAuditF5
open LeanCubic.UpperBound.OracleDenseAuditG3
open LeanCubic.UpperBound.OracleDenseG3Restore
open LeanCubic.UpperBound.OracleDenseG3F5Bridge
open LeanCubic.UpperBound.OracleDenseH1Recut
open LeanCubic.UpperBound.OracleDenseBlockPrelim
open LeanCubic.UpperBound.OracleDenseF1Transfer
open LeanCubic.UpperBound.OracleDenseF1Complete
open LeanCubic.UpperBound.OracleDensePrelimV2
open LeanCubic.UpperBound.OracleDenseHandOff
open LeanCubic.UpperBound.OracleDenseF5Probe
open LeanCubic.UpperBound.OracleDenseF5Recut (spI spareHost mkF5Data shellByPos recHeld recMatch
  recHeld_of recMatch_of retBase homeB F5DoneShape F5Extra F5FragOK SmallEData)
open LeanCubic.UpperBound.OracleDenseC2Prelim (atom wI tI wO tO depot₀ AIdx c2Bank)
open Set MeasureTheory
open scoped BigOperators

variable {n K k : ℕ}

variable {C_w : ℝ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {j₀ : ℕ}
  {r : PrelimV2Ready n K k} {st : DensePrelimState n K k} {ext : DenseAuditExtData n K k}
  {steps : Fin 2 → List (ChildStep n K k)} {recut : Fin 2 → Fin k → List CakeSlot}


-- [OracleDenseF5ProbeBridge 363]
lemma BridgeCtx.hk (hc : BridgeCtx C_w j₀ V inp r st ext steps recut) : 1 ≤ k :=
  le_trans (by norm_num) hc.inp_valid.two_le_k

-- [OracleDenseF5ProbeBridge 366]
lemma BridgeCtx.last (hc : BridgeCtx C_w j₀ V inp r st ext steps recut) (a : Fin 2) :
    ∃ t, (steps a).getLast? = some t := by
  obtain ⟨s, rest, hsteps, -⟩ := (hc.record a).head
  rw [hsteps, List.getLast?_eq_some_getLast (List.cons_ne_nil _ _)]
  exact ⟨_, rfl⟩

-- [OracleDenseF5ProbeBridge 373]
/-- **The last child's facts on the recut grants**, read on the pieces of the ready hand-off. -/
lemma BridgeCtx.lastFacts (hc : BridgeCtx C_w j₀ V inp r st ext steps recut) (a : Fin 2)
    {t : ChildStep n K k} (ht : (steps a).getLast? = some t) :
    SlotCover inp.W_slot (intactGrants r.st a (recut a))
        ((lastHeld t).map TK.WeightedSlot.slot ++ (layReserve r.st a).toList) ∧
      HeldOK K inp.j (lastHeld t) ∧ inp.G.IsPerfectMatching (lastMatch t) := by
  have h := OracleDenseF5Recut.last_child_facts hc.hCw hc.inp_valid hc.st_valid hc.ext_valid a
    (hc.same.reserve_leOP hc.ready a) (hc.record a) ht (hc.cover a t ht)
  rw [hc.same.intact a, hc.same.layRes a] at h
  exact h

end

section
open LeanCubic.UpperBound.OracleDenseF5ProbeBridge
open LeanCubic.UpperBound
open LeanCubic.UpperBound.TrialToolkit
open LeanCubic.UpperBound.OracleDenseTypes
open LeanCubic.UpperBound.OracleDenseAuditF5
open LeanCubic.UpperBound.OracleDenseAuditG3
open LeanCubic.UpperBound.OracleDenseG3Restore
open LeanCubic.UpperBound.OracleDenseG3F5Bridge
open LeanCubic.UpperBound.OracleDenseH1Recut
open LeanCubic.UpperBound.OracleDenseBlockPrelim
open LeanCubic.UpperBound.OracleDenseF1Transfer
open LeanCubic.UpperBound.OracleDenseF1Complete
open LeanCubic.UpperBound.OracleDensePrelimV2
open LeanCubic.UpperBound.OracleDenseHandOff
open LeanCubic.UpperBound.OracleDenseF5Probe
open LeanCubic.UpperBound.OracleDenseF5Recut (spI spareHost mkF5Data shellByPos recHeld recMatch
  recHeld_of recMatch_of retBase homeB F5DoneShape F5Extra F5FragOK SmallEData)
open LeanCubic.UpperBound.OracleDenseC2Prelim (atom wI tI wO tO depot₀ AIdx c2Bank)
open Set MeasureTheory
open scoped BigOperators

open Classical

variable {n K k : ℕ} {C_w : ℝ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k}
  {j₀ : ℕ} {r : PrelimV2Ready n K k} {st : DensePrelimState n K k} {ext : DenseAuditExtData n K k}
  {steps : Fin 2 → List (ChildStep n K k)} {recut : Fin 2 → Fin k → List CakeSlot}


-- [OracleDenseF5ProbeBridge 476]
/-- **`F5Hyp` from the probe's guarantees.** The audit data of `OracleDenseF5Recut.mkF5Data`, with
the demand `demOf st Dt aux`, meet every hypothesis of the Section F.5 stage, whatever the retained
layout `dst`, once the recorded effective values and reserve values are exact. The transfer demand
`Dt` may be the probe's demand or a larger one with an extra witness, and the shortfall bound may
carry a packet error (`ProbeShort`). -/
theorem mkF5Data_hyp_probe (hc : BridgeCtx C_w j₀ V inp r st ext steps recut)
    {Dt pkt aux : Fin k → ℝ} (hsh : ProbeShort V inp st steps recut Dt pkt)
    (hDt0 : ∀ i, 0 ≤ Dt i)
    (hDtfit : ∀ i, KtaxF k * Dt i ≤ Fm k * inp.mval V i inp.W_slot.toSet / (200 * k))
    (hauxle : ∀ i, KtaxF k * aux i ≤ Fm k * inp.mval V i inp.W_slot.toSet / (200 * k))
    (hk : 1 ≤ k) (dst : Fin 2)
    (hP : IsConsecutiveShellPartition hk (atom r.lay.S (.sp (tI dst))) (shellByPos inp r.st dst))
    {sR sS c0 : Fin k → ℝ}
    (hsR : ∀ a, sR a = TK.wslotEffVal (V (inp.reader a)) (recHeld (steps dst)))
    (hsS : ∀ a, sS a = TK.wslotEffVal (V (inp.reader a)) (recHeld (steps dst.rev)))
    (hc0 : ∀ a, c0 a = inp.mval V a (optSet (layReserve r.st dst))) :
    F5Hyp V inp (mkF5Data inp r hk dst steps recut hP sR sS c0 (demOf st Dt aux)) := by
  have hinp := hc.inp_valid
  have hr := hc.ready
  have hdense := hc.dense
  obtain ⟨t, ht⟩ := hc.last dst
  obtain ⟨u, hu⟩ := hc.last dst.rev
  obtain ⟨hcovR, hheldR, hMR⟩ := hc.lastFacts dst ht
  obtain ⟨hcovS, hheldS, hMS⟩ := hc.lastFacts dst.rev hu
  set dem := demOf st Dt aux with hdem_def
  set d := mkF5Data inp r hk dst steps recut hP sR sS c0 dem with hd_def
  have hE : d.E = lastHeld t := recHeld_of ht
  have hM : d.M = lastMatch t := recMatch_of ht
  have hEs : d.srcE = lastHeld u := recHeld_of hu
  have hMs : d.srcM = lastMatch u := recMatch_of hu
  have hCC : layReserve r.st dst.rev = layReserve r.st dst := by
    rw [v2_layReserve hr, v2_layReserve hr dst]
  have hC0 : layReserve st 0 = layReserve r.st dst := by
    rw [hc.same.layRes 0]; exact (v2_layReserve hr dst).symm
  -- the demands
  have hKpos : 0 < KtaxF k := lt_of_lt_of_le one_pos (KtaxF_ge_one hk)
  have hdem0 : ∀ a, 0 ≤ dem a := fun a => (hDt0 a).trans (le_demOf_D a)
  have hdemfit : ∀ a, KtaxF k * dem a ≤ Fm k * inp.mval V a inp.W_slot.toSet / (200 * k) := by
    intro a
    show KtaxF k * max (max (Dt a) (st.bErr a)) (aux a) ≤ _
    rw [mul_max_of_nonneg _ _ hKpos.le, mul_max_of_nonneg _ _ hKpos.le]
    exact max_le (max_le (hDtfit a) (hc.same.bErr_fitOP' hr a)) (hauxle a)
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hFW : ∀ a, 0 ≤ Fm k * inp.mval V a inp.W_slot.toSet :=
    fun a => mul_nonneg (Fm_pos hk).le (hinp.mval_pos a).le
  -- the tolerances
  have hα : 0 ≤ a_tol TK.A_trial k inp.j / k := by
    have := a_tol_nonneg hk TK.A_trial inp.j; positivity
  have hKt := (OracleDenseF5Recut.tax_facts hinp).1
  have hq := pkt_coef_le hinp
  have hθ1 := θf_le_one hk
  -- the retained layout reorders the intact grants
  have hperm := retGrants_perm (steps := steps) (recut := recut) hinp hr dst hP
    sR sS c0 dem
  have hsc : effScoreOf V inp (d.retGrants d.shellGrants [d.anchorHost]) d.E =
      effScoreOf V inp (intactGrants r.st dst (recut dst)) (lastHeld t) := by
    rw [hE]
    exact OracleDenseF5Recut.effScoreOf_congr (fun l => (slotListSet_perm (hperm l)).symm) _
  -- the swaps of the source layout
  obtain ⟨hs, hεA, hεT⟩ := v2_swapHyp hinp hr dst.rev (recut dst.rev)
  rw [Fin.rev_rev] at hs hεT
  have hsrc := src_facts (V := V) (inp := inp) hk d (B₀ := homeB r 0) (B₁ := homeB r 1)
    (dep := depot₀ inp) (g := intactGrants r.st dst.rev (recut dst.rev)) rfl
    (by unfold F5Data.srcRestList; rw [hEs]; exact hcovS) hs (by rw [hMs]; exact hMS)
    (fun i => 5 * r.P.e0 r.lay.S.kind * inp.mval V i r.lay.S.C0.toSet) hεA hεT
    (fun a => by
      rw [hEs, hMs]
      have h1 := hsh.short dst.rev u hu a
      rw [hc.same.intact] at h1
      have h2 := lastTol_add_xi_le hinp hdense u
      have hev := held_effVal_nonneg hheldS hk (V (inp.reader a))
      have hp := hsh.pkt_le a
      rw [hC0] at hp
      have hc' := mval_nonneg (V := V) (inp := inp) a (optSet (layReserve r.st dst))
      refine h1.trans ?_
      show _ ≤ a_tol TK.A_trial k inp.j / k * (_ + θf k / 4 *
        (inp.mval V a (optSet (layReserve r.st dst.rev)) + KtaxF k * dem a))
      rw [hCC]
      exact short_src_arith4 hα h2 hev hc' (le_demOf_b a) (le_demOf_D a) (hdem0 a) hp hq
        (θf_pos hk).le hKt)
    (fun a => v2_interchange_fits hinp hr dst.rev a)
    (fun a => mul_nonneg hKpos.le (hdem0 a))
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, hsrc.1, ?_, ?_, ?_, hsrc.2, ?_, hKpos, hdem0, ?_, ?_, ?_, ?_⟩
  · -- cover
    have h := cover_perm (SetCover.ofSlotCover hcovR) hperm
    unfold F5Data.retRest
    rw [hE]
    exact h.toSlotCover
  · -- the anchor host is off the shell
    obtain ⟨-, hdisj, -⟩ := v2_special_facts hinp hr
    show Disjoint r.st.anchorHost.toSet (atom r.lay.S (.sp (tI dst))).toSet
    rw [hr.anchor]; exact hdisj 6 (tI dst) (fun h => OracleDenseF5Recut.tI_ne_six dst h.symm)
  · rw [hE]; exact hheldR
  · intro a; exact hsR a
  · rw [hM]; exact hMR
  · -- the retained shortfall
    intro a
    rw [hsc, hM]
    have h1 := hsh.short dst t ht a
    rw [hc.same.intact] at h1
    have h2 := lastTol_add_xi_le hinp hdense t
    have hev := held_effVal_nonneg hheldR hk (V (inp.reader a))
    have hp := hsh.pkt_le a
    rw [hC0] at hp
    have hc' := mval_nonneg (V := V) (inp := inp) a (optSet (layReserve r.st dst))
    refine h1.trans ?_
    rw [hE]
    have := short_ret_arith4 hα h2 hev hc' (le_demOf_b a) (le_demOf_D a) (hdem0 a) hp hq
      (θf_pos hk).le hθ1 hKt
    calc _ ≤ _ := this
      _ = a_tol TK.A_trial k inp.j / k / 2 * (TK.wslotEffVal (V (inp.reader a))
          (lastHeld t) + inp.mval V a (optSet d.C) + d.Ktax * d.demand a) := rfl
  · intro a
    show c0 a ≤ 2 * inp.mval V a (optSet (layReserve r.st dst))
    rw [hc0 a]
    have := mval_nonneg (V := V) (inp := inp) a (optSet (layReserve r.st dst))
    linarith
  · rw [hEs]; exact hheldS
  · intro a; exact hsS a
  · rw [hMs]; exact hMS
  · intro a
    show inp.mval V a (optSet (layReserve r.st dst.rev)) ≤ c0 a
    rw [hc0 a, hCC]
  · -- every demand fits the threshold `F / (100 k)`
    intro a
    have h := hdemfit a
    have : Fm k * inp.mval V a inp.W_slot.toSet / (200 * k) ≤
        Fm k * inp.mval V a inp.W_slot.toSet / (100 * k) :=
      div_le_div_of_nonneg_left (hFW a) (by positivity) (by linarith)
    exact h.trans this
  · -- and the anchor host
    intro a
    have h := hdemfit a
    have hA := v2_anchor_val hinp hr a
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have : Fm k * inp.mval V a inp.W_slot.toSet / (200 * k) ≤
        99 / 100 * (Fm k * inp.mval V a inp.W_slot.toSet) := by
      rw [div_le_iff₀ (by positivity)]
      have := hFW a
      nlinarith
    exact h.trans (this.trans hA)
  · intro l
    have := hr.shell_ref hinp dst (shellTitle (depot₀ inp) l)
    rw [← AF5_Fm_eq] at this
    exact this
  · intro a
    show 0 ≤ c0 a
    rw [hc0 a]; exact mval_nonneg _ _

end

section
open LeanCubic.UpperBound.OracleDenseF5ProbeBridge
open LeanCubic.UpperBound
open LeanCubic.UpperBound.TrialToolkit
open LeanCubic.UpperBound.OracleDenseTypes
open LeanCubic.UpperBound.OracleDenseAuditF5
open LeanCubic.UpperBound.OracleDenseAuditG3
open LeanCubic.UpperBound.OracleDenseG3Restore
open LeanCubic.UpperBound.OracleDenseG3F5Bridge
open LeanCubic.UpperBound.OracleDenseH1Recut
open LeanCubic.UpperBound.OracleDenseBlockPrelim
open LeanCubic.UpperBound.OracleDenseF1Transfer
open LeanCubic.UpperBound.OracleDenseF1Complete
open LeanCubic.UpperBound.OracleDensePrelimV2
open LeanCubic.UpperBound.OracleDenseHandOff
open LeanCubic.UpperBound.OracleDenseF5Probe
open LeanCubic.UpperBound.OracleDenseF5Recut (spI spareHost mkF5Data shellByPos recHeld recMatch
  recHeld_of recMatch_of retBase homeB F5DoneShape F5Extra F5FragOK SmallEData)
open LeanCubic.UpperBound.OracleDenseC2Prelim (atom wI tI wO tO depot₀ AIdx c2Bank)
open Set MeasureTheory
open scoped BigOperators

open Classical

variable {n K k : ℕ} {C_w : ℝ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k}
  {j₀ : ℕ} {r : PrelimV2Ready n K k} {st : DensePrelimState n K k} {ext : DenseAuditExtData n K k}
  {sh : Fin 2 → CakeSlot} {steps : Fin 2 → List (ChildStep n K k)}
  {recut : Fin 2 → Fin k → List CakeSlot}


-- [OracleDenseF5ProbeBridge 641]
/-- **Small crops cannot follow failed restorations.** -/
theorem smallCrops_false_probe (hc : BridgeCtx C_w j₀ V inp r st ext steps recut)
    {res : RecutProbeRes k} (hres : res.Valid V inp st ext sh steps recut)
    {Dt aux : Fin k → ℝ} (hD : ∀ i, res.D_tr i ≤ Dt i) (hk : 1 ≤ k) (dst : Fin 2)
    (hP : IsConsecutiveShellPartition hk (atom r.lay.S (.sp (tI dst))) (shellByPos inp r.st dst))
    {sR sS c0 : Fin k → ℝ} {acct : EnclosedAccount k} {held crops : List (TK.WeightedSlot (Fin k))}
    (hx : F5Extra V inp (mkF5Data inp r hk dst steps recut hP sR sS c0 (demOf st Dt aux))
      (.smallCrops acct held crops)) : False := by
  obtain ⟨Δ, hΔ, hf⟩ := hx
  obtain ⟨u, hu⟩ := hc.last dst.rev
  obtain ⟨hcovS, hheldS, -⟩ := hc.lastFacts dst.rev hu
  set d := mkF5Data inp r hk dst steps recut hP sR sS c0 (demOf st Dt aux)
  have hEs : d.srcE = lastHeld u := recHeld_of hu
  have hpw : ((lastHeld u).map TK.WeightedSlot.slot).Pairwise
      fun (S T : CakeSlot) => Disjoint S.toSet T.toSet :=
    (List.pairwise_append.mp hcovS.rest_pw).1
  have hθ := θf_pos hk
  have hKpos : 0 < KtaxF k := lt_of_lt_of_le one_pos (KtaxF_ge_one hk)
  refine hres.no_sig_keepFails dst.rev u hu ((hc.same.bankOK_iff dst.rev u).mpr fun i => ?_)
    (fun i => ?_) (fun i => ?_)
  · obtain ⟨-, hci, -⟩ := hf i
    rw [hEs] at hci
    have hc0' := mval_nonneg (V := V) (inp := inp) i (optSet d.srcC)
    exact bank_smallCrops (c := inp.mval V i (optSet d.srcC)) (D := inp.mval V i (optSet d.srcC))
      hheldS hk (V (inp.reader i)) hpw hc0' (by linarith) (by rw [mul_comm]; exact hci) hΔ
  · have := (hf i).1; rwa [hEs] at this
  · obtain ⟨hspos, hci, hdi⟩ := hf i
    rw [hEs] at hspos hci hdi
    have hc0' := mval_nonneg (V := V) (inp := inp) i (optSet d.srcC)
    have hdem0 : 0 ≤ demOf st Dt aux i :=
      ((hres.D_nonneg i).trans (hD i)).trans (le_demOf_D i)
    have hcs := OracleDenseF5Recut.dStar_div_θ hk hΔ hc0' hci
    have hds := OracleDenseF5Recut.dStar_div_θ hk hΔ (mul_nonneg hKpos.le hdem0) hdi
    have hq0 : (0 : ℝ) ≤ (k : ℝ) * ypow k 498 := by have := (ypow_pos hk 498).le; positivity
    have := OracleDenseF5Recut.small_arith hspos.le hKpos (le_demOf_b i)
      ((hD i).trans (le_demOf_D i)) (p := 0) (mul_nonneg hq0 hc0') hq0 hcs hds
      (OracleDenseF5Recut.small_coef hk)
    simpa using this

-- [OracleDenseF5ProbeBridge 730]
/-- **Close shares on a significant held chart cannot follow failed restorations.** If some row
keeps more than `e_*` of the retained account on the held chart, with `N^{-996} ≤ e_* ≤ 1`, the
shares give every row more than `e_* / 2`, which is the bank bound with small demands. -/
theorem sharesClose_sig_false_probe (hc : BridgeCtx C_w j₀ V inp r st ext steps recut)
    {res : RecutProbeRes k} (hres : res.Valid V inp st ext sh steps recut)
    {Dt aux : Fin k → ℝ} (hD : ∀ i, res.D_tr i ≤ Dt i) (hk : 1 ≤ k) (dst : Fin 2)
    (hP : IsConsecutiveShellPartition hk (atom r.lay.S (.sp (tI dst))) (shellByPos inp r.st dst))
    {sR sS c0 : Fin k → ℝ} {acct : EnclosedAccount k} {held : List (TK.WeightedSlot (Fin k))}
    {C : Option CakeSlot} {R : CakeSlot} {eS : ℝ} (heS : ypow k 996 ≤ eS) (heS1 : eS ≤ 1)
    (hsem : F5Outcome.Sem C_w V inp (.sharesClose acct held C R))
    (hx : F5Extra V inp (mkF5Data inp r hk dst steps recut hP sR sS c0 (demOf st Dt aux))
      (.sharesClose acct held C R))
    (hsig : ∃ i, eS * acct.effVal V inp i <
      TK.wslotEffVal (V (inp.reader i))
        (mkF5Data inp r hk dst steps recut hP sR sS c0 (demOf st Dt aux)).E) : False := by
  set d := mkF5Data inp r hk dst steps recut hP sR sS c0 (demOf st Dt aux)
  obtain ⟨G', xR, -, hacct, hheld, hC, hRR, hRdem⟩ := hx
  obtain ⟨-, -, hpos, hshare⟩ := hsem
  obtain ⟨t, ht⟩ := hc.last dst
  obtain ⟨hcovR, hheldR, -⟩ := hc.lastFacts dst ht
  have hE : d.E = lastHeld t := recHeld_of ht
  have hpw : ((lastHeld t).map TK.WeightedSlot.slot).Pairwise
      fun (S T : CakeSlot) => Disjoint S.toSet T.toSet :=
    (List.pairwise_append.mp hcovR.rest_pw).1
  have hp996 := ypow_pos hk 996
  have heS0 : 0 < eS := lt_of_lt_of_le hp996 heS
  have hKpos : 0 < KtaxF k := lt_of_lt_of_le one_pos (KtaxF_ge_one hk)
  set ev : Fin k → ℝ := fun a => TK.wslotEffVal (V (inp.reader a)) d.E with hev_def
  set U : Fin k → ℝ := fun a => acct.effVal V inp a with hU_def
  have hUeq : ∀ a, U a = ev a + inp.mval V a (optSet d.C) + inp.mval V a (d.anchor xR).toSet := by
    intro a; show acct.effVal V inp a = _; rw [hacct]; exact d.effVal_retAcct G' xR 0 0 0 a
  have hev0 : ∀ a, 0 ≤ ev a := fun a => by
    show 0 ≤ TK.wslotEffVal _ d.E; rw [hE]; exact held_effVal_nonneg hheldR hk _
  have hheldv : ∀ a, TK.wslotEffVal (V (inp.reader a)) held = ev a := by
    intro a; rw [hheld, effVal_zeroStat]
  obtain ⟨i, hi⟩ := hsig
  have hUi := hpos i
  have hgap : gGap k ≤ eS / 2 := by
    have : gGap k ≤ ypow k 996 / 2 := by
      unfold gGap
      have e : ypow k 19000 = ypow k 996 * ypow k 18004 := ypow_add' k (by norm_num)
      have h1 : ypow k 18004 ≤ 1 / 1000 := (ypow_anti hk (by norm_num)).trans (ypow_one_le hk)
      rw [e]; nlinarith
    linarith
  have hshr : ∀ a, eS * U a ≤ 2 * ev a := by
    intro a
    have hUa := hpos a
    have h1 := (hshare a i).1
    rw [hheldv, hheldv] at h1
    have hi' : eS < ev i / U i := by rw [lt_div_iff₀ hUi]; exact hi
    have h2 : ev i / U i - ev a / U a < gGap k := by
      have := (abs_lt.mp h1).1; linarith
    have h3 : eS / 2 ≤ ev a / U a := by linarith
    rw [le_div_iff₀ hUa] at h3
    linarith
  have hevpos : ∀ a, 0 < ev a := by
    intro a
    have := hshr a
    have := mul_pos heS0 (hpos a)
    linarith
  refine hres.no_sig_keepFails dst t ht ((hc.same.bankOK_iff dst t).mpr fun a => ?_)
    (fun a => ?_) (fun a => ?_)
  · -- the bank bound
    have hc0' := mval_nonneg (V := V) (inp := inp) a (optSet d.C)
    have hR0 := mval_nonneg (V := V) (inp := inp) a (d.anchor xR).toSet
    have hevE : ev a = TK.wslotEffVal (V (inp.reader a)) (lastHeld t) := by
      show TK.wslotEffVal _ d.E = _; rw [hE]
    have hphys := held_effVal_le hheldR hk (V (inp.reader a)) hpw
    have h1000 : ypow k 1000 ≤ eS / 4 := by
      have e : ypow k 1000 = ypow k 996 * ypow k 4 := ypow_add' k (by norm_num)
      have h1 : ypow k 4 ≤ 1 / 1000 := (ypow_anti hk (by norm_num)).trans (ypow_one_le hk)
      rw [e]; nlinarith
    have hsg := hshr a
    rw [hUeq] at hsg
    refine bank_share hheldR hk (V (inp.reader a)) hpw h1000 hc0' ?_
    rw [← hevE] at hphys
    have hP0 : 0 ≤ (V (inp.reader a)).val (TK.wslotSet (lastHeld t)) :=
      le_trans (hev0 a) hphys
    have h1 : eS * (V (inp.reader a)).val (TK.wslotSet (lastHeld t)) ≤
        (V (inp.reader a)).val (TK.wslotSet (lastHeld t)) := by nlinarith
    have h2' : eS * inp.mval V a (optSet d.C) ≤ 2 * ev a := by
      nlinarith [mul_nonneg heS0.le hR0, mul_nonneg heS0.le (hev0 a)]
    have h2 : eS * inp.mval V a (optSet (layReserve r.st dst)) ≤ 2 * ev a := h2'
    have hc1 : 0 ≤ inp.mval V a (optSet (layReserve r.st dst)) := hc0'
    nlinarith
  · have := hevpos a
    show 0 < TK.wslotEffVal _ _
    rw [← hE]; exact this
  · have hc0' := mval_nonneg (V := V) (inp := inp) a (optSet d.C)
    have hR0 := mval_nonneg (V := V) (inp := inp) a (d.anchor xR).toSet
    have hKR : KtaxF k * demOf st Dt aux a ≤ inp.mval V a (d.anchor xR).toSet := by
      have := hRdem a; rw [hRR] at this; exact this
    have := OracleDenseF5Recut.sig_arith heS0 hKpos (le_demOf_b a)
      ((hD a).trans (le_demOf_D a)) hKR (p := 0) (q := 0) (by simp) le_rfl hc0' hR0 (hUeq a)
      (hev0 a) (hshr a) (sig_coef0 hk heS)
    show _ ≤ ypow k 100 * TK.wslotEffVal _ _
    rw [← hE]; simpa using this

end

section
open LeanCubic.UpperBound.OracleDenseF5ProbeBridge
open LeanCubic.UpperBound
open LeanCubic.UpperBound.TrialToolkit
open LeanCubic.UpperBound.OracleDenseTypes
open LeanCubic.UpperBound.OracleDenseAuditF5
open LeanCubic.UpperBound.OracleDenseAuditG3
open LeanCubic.UpperBound.OracleDenseG3Restore
open LeanCubic.UpperBound.OracleDenseG3F5Bridge
open LeanCubic.UpperBound.OracleDenseH1Recut
open LeanCubic.UpperBound.OracleDenseBlockPrelim
open LeanCubic.UpperBound.OracleDenseF1Transfer
open LeanCubic.UpperBound.OracleDenseF1Complete
open LeanCubic.UpperBound.OracleDensePrelimV2
open LeanCubic.UpperBound.OracleDenseHandOff
open LeanCubic.UpperBound.OracleDenseF5Probe
open LeanCubic.UpperBound.OracleDenseF5Recut (spI spareHost mkF5Data shellByPos recHeld recMatch
  recHeld_of recMatch_of retBase homeB F5DoneShape F5Extra F5FragOK SmallEData)
open LeanCubic.UpperBound.OracleDenseC2Prelim (atom wI tI wO tO depot₀ AIdx c2Bank)
open Set MeasureTheory
open scoped BigOperators

open Classical
open LeanCubic.UpperBound.OracleDenseF5Recut

variable {n K k : ℕ} {C_w : ℝ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k}
  {j₀ : ℕ} {r : PrelimV2Ready n K k} {st : DensePrelimState n K k} {ext : DenseAuditExtData n K k}
  {steps : Fin 2 → List (ChildStep n K k)} {recut : Fin 2 → Fin k → List CakeSlot}


-- [OracleDenseF5ProbeBridge 863]
/-- **The extended invariant from a decomposition**, with the children of `st`
(`frag_of_decomp`). -/
theorem frag_of_decomp_b (hc : BridgeCtx C_w j₀ V inp r st ext steps recut) (a : Fin 2)
    (hshrink : ∀ t ∈ steps a, (inp.G.numEdges : ℝ) - (t.input.G.numEdges : ℝ) ≤
      GlobalComplexity.budgetA K (GlobalComplexity.levelsH K))
    (hco : ∀ x y, inp.reader x = inp.reader y →
      (st.layout a).child.reader x = (st.layout a).child.reader y)
    {β : Type*} [DecidableEq β] (blk : Fin k → β)
    (hstepFrag : ∀ t ∈ steps a, DenseOutFrag2 K (inp.j + 1) t.input.G t.input.reader
      (refineBlk inp.G (st.layout a).child.reader blk) t.out)
    (hpost : RecutPost V (st.layout a).child.G (st.layout a).child.reader blk
      (listGrants (steps a)) (recut a))
    (hB : (Finset.univ.image blk).card ≤ Bmax K) (hcg : ContigBlk (blk ∘ (stockOrder k).symm))
    (hk : 1 ≤ k) {Ts : CakeSlot} {Fs : Fin k → CakeSlot}
    (hFs : IsConsecutiveShellPartition hk Ts fun i => Fs (shellTitle r.lay.d i))
    (Eh : Finset (Fin k)) (hEh : Eh.card ≤ 2) (X : Fin k → List CakeSlot)
    (hX : ∑ l, (X l).length ≤ 1500 * GlobalComplexity.stockM K inp.j + 400)
    {g : Fin k → List CakeSlot} (hpw : GrantsPW g)
    (hg : ∀ l, (g l).Perm (famOf r.lay Fs Eh l ++ X l ++ recut a l)) :
    DenseGrantsFrag2 K inp.j inp.G inp.reader blk g := by
  have hinp := hc.inp_valid
  have hdense := hc.dense
  have hr := hc.ready
  have hrec := hc.record a
  obtain ⟨s, rest, hsteps, -⟩ := hrec.head
  have hst := hc.st_valid
  set pl : Fin k → List CakeSlot := fun l => famOf r.lay Fs Eh l ++ X l with hpl
  have hperm : ∀ l, (g l).Perm (pl l ++ (recut a l ++ [])) := by
    intro l; simpa [hpl, List.append_assoc] using hg l
  have hpw' : GrantsPW fun l => pl l ++ (recut a l ++ []) := hpw.perm hperm
  have hpwpl : GrantsPW pl := by
    have := hpw'.split.1
    exact this
  obtain ⟨hruns, hlen⟩ := shapeRuns (blk := blk) hk hr.lay_ok.toV2 hr.P_k hr.pos_eq (hr.base_raw hk) hFs
    hcg Eh X (g := pl) (fun l => List.Perm.refl _) hpwpl
  have hm := hr.P_m
  have hX' : ownX K inp.j = 2000 * GlobalComplexity.stockM K inp.j + 500 := by
    unfold ownX; rw [min_eq_left hdense]
  rw [hsteps] at hrec hshrink hstepFrag hpost
  have hfrag := denseGrantsFrag2_of_layout hinp hdense (hst.child_valid a) (hst.child_j a)
    (hst.child_frame a).2.2.2 hco hrec hshrink blk hstepFrag hpost pl (fun _ => []) hpw'
    (fun l => (X l).length) (fun l => by
      have := hlen l
      simp only [List.length_nil, add_zero]
      unfold P0; omega)
    (by rw [hX']; omega)
    (by
      have e : (fun l => pl l ++ ([] : List CakeSlot)) = pl := funext fun l => List.append_nil _
      rw [e]
      unfold ownRuns
      rw [hX', ← hm]
      have hB3 : 3 * (Finset.univ.image blk).card ≤ 16 * (Bmax K + 1) := by
        have := Nat.mul_le_mul_left 3 hB
        generalize Bmax K = Bm at this ⊢
        omega
      rw [hm] at hruns
      generalize Bmax K = Bm at hB3 ⊢
      omega)
  exact frag2_perm hfrag hperm

-- [OracleDenseF5ProbeBridge 922]
/-- Where the family pieces and the recut grants of a layout lie (`famOf_recut_where`). -/
lemma famOf_recut_where_b (hc : BridgeCtx C_w j₀ V inp r st ext steps recut)
    (a : Fin 2) (Eh : Finset (Fin k)) (l : Fin k) {y : CakeSlot}
    (hy : y ∈ famOf r.lay (r.lay.sg a) Eh l ++ recut a l) :
    y.toSet ⊆ (atom r.lay.S .baseR).toSet ∨ y.toSet ⊆ (atom r.lay.S (.sp (tI a))).toSet ∨
      (l ∉ Eh ∧ (y = atom r.lay.S (.home l 0) ∨ y = atom r.lay.S (.home l 1))) ∨
      y.toSet ⊆ (atom r.lay.S (.sp (wI a))).toSet := by
  have hr := hc.ready
  rcases List.mem_append.mp hy with hy | hy
  · unfold famOf at hy
    simp only [List.mem_append, List.mem_singleton] at hy
    rcases hy with rfl | hy | hy
    · exact Or.inl (hr.lay_ok.baseS l)
    · split_ifs at hy
      · simp at hy
      · rw [List.mem_singleton] at hy; subst hy; exact Or.inr (Or.inl (hr.lay_ok.sgT a l))
    · split_ifs at hy with hu
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
        exact Or.inr (Or.inr (Or.inl ⟨hu.2, hy⟩))
      · simp at hy
  · obtain ⟨t, ht⟩ := hc.last a
    have hsub := (hc.cover a t ht).grant_subset l
    rw [hc.same.W_slot a, hr.W_slot a] at hsub
    exact Or.inr (Or.inr (Or.inr ((OracleDenseAuditG3.subset_slotListSet hy).trans hsub)))

-- [OracleDenseF5ProbeBridge 946]
lemma special_not_mem_b (hc : BridgeCtx C_w j₀ V inp r st ext steps recut) (a : Fin 2)
    (Eh : Finset (Fin k)) (l : Fin k) {i : Fin 8} (hiT : i ≠ tI a) (hiW : i ≠ wI a) :
    atom r.lay.S (.sp i) ∉ ((famOf r.lay (r.lay.sg a) Eh l ++ recut a l : List CakeSlot) :
      Multiset CakeSlot) := by
  have hinp := hc.inp_valid
  have hr := hc.ready
  obtain ⟨hne, hdisj, hdh⟩ := v2_special_facts hinp hr
  obtain ⟨h8, hsp⟩ := v2_special hr
  refine not_mem_of_disj (hne i) fun y hy => ?_
  rcases famOf_recut_where_b hc a Eh l hy with h | h | ⟨-, rfl | rfl⟩ | h
  · rw [hsp i]; exact (hr.stock_valid.hDisjBaseAll.1 _).symm.mono_right h
  · exact (hdisj i (tI a) hiT).mono_right h
  · exact hdh i (l, 0)
  · exact hdh i (l, 1)
  · exact (hdisj i (wI a) hiW).mono_right h

-- [OracleDenseF5ProbeBridge 962]
lemma home_not_mem_b (hc : BridgeCtx C_w j₀ V inp r st ext steps recut) (a : Fin 2)
    {Eh : Finset (Fin k)} {l : Fin k} (hl : l ∈ Eh) (b : Fin 2) :
    atom r.lay.S (.home l b) ∉ ((famOf r.lay (r.lay.sg a) Eh l ++ recut a l : List CakeSlot) :
      Multiset CakeSlot) := by
  have hinp := hc.inp_valid
  have hr := hc.ready
  obtain ⟨-, -, hdh⟩ := v2_special_facts hinp hr
  refine not_mem_of_disj (v2_home_nonempty hinp hr (l, b)) fun y hy => ?_
  rcases famOf_recut_where_b hc a Eh l hy with h | h | ⟨hn, -⟩ | h
  · exact (hr.stock_valid.hDisjBaseAll.2.1 (l, b)).symm.mono_right h
  · exact (hdh (tI a) (l, b)).symm.mono_right h
  · exact absurd hl hn
  · exact (hdh (wI a) (l, b)).symm.mono_right h

-- [OracleDenseF5ProbeBridge 978]
/-- **The two-crop account holds the source layout's family pieces and recut grants**
(`crop_le`). -/
theorem crop_le_b (hc : BridgeCtx C_w j₀ V inp r st ext steps recut) {hk : 1 ≤ k} {dst : Fin 2}
    {hP : IsConsecutiveShellPartition hk (atom r.lay.S (.sp (tI dst))) (shellByPos inp r.st dst)}
    {sR sS c0 dem : Fin k → ℝ} (lR lQ : Fin k) (xR : ℝ) (Q : CakeSlot) (l : Fin k) :
    ((famOf r.lay (r.lay.sg dst.rev) {lR, lQ} l : Multiset CakeSlot) + recut dst.rev l) ≤
      ((mkF5Data inp r hk dst steps recut hP sR sS c0 dem).cropGrants lR lQ xR Q l :
        Multiset CakeSlot) := by
  have hinp := hc.inp_valid
  have hr := hc.ready
  set src := dst.rev with hsrc
  set d := mkF5Data inp r hk dst steps recut hP sR sS c0 dem
  obtain ⟨m, a, hma, hm, -, -⟩ := swap_add hinp hr src (recut src) lR lQ l
  obtain ⟨hs, -, -⟩ := v2_swapHyp hinp hr src (recut src)
  have hsr : src.rev = dst := Fin.rev_rev dst
  rw [hsr] at hma hm hs
  obtain ⟨u, hu⟩ := hc.last src
  have h0 := SetCover.ofSlotCover (hc.lastFacts src hu).1
  have hperm := srcGrants_perm h0 hs lR lQ l
  set A := r.st.anchorHost
  set T := atom r.lay.S (.sp (tI dst))
  set S : Multiset CakeSlot := (srcRestOf A T (homeB r 0) (homeB r 1) (depot₀ inp)
    (intactGrants r.st src (recut src)) lR lQ l : Multiset CakeSlot)
  set HA : Multiset CakeSlot := (hostPart [A] [T] lR lQ l : Multiset CakeSlot)
  have hW : (swapGrants A T (homeB r 0) (homeB r 1) (depot₀ inp)
      (intactGrants r.st src (recut src)) lR lQ l : Multiset CakeSlot) = HA + S := by
    rw [Multiset.coe_eq_coe.mpr hperm, ← Multiset.coe_add]
  have hcrop : (d.cropGrants lR lQ xR Q l : Multiset CakeSlot) =
      (hostPart [d.anchorHost.suffixAt xR] [d.shell.prefixAt Q.leftEnd, d.shell.suffixAt Q.rightEnd]
        lR lQ l : Multiset CakeSlot) + S := by
    unfold F5Data.cropGrants
    rw [← Multiset.coe_add]
    rfl
  set F : Multiset CakeSlot := (famOf r.lay (r.lay.sg src) {lR, lQ} l : Multiset CakeSlot) +
    recut src l
  have hFg : F ≤ (intactGrants r.st src (recut src) l : Multiset CakeSlot) := by
    show _ ≤ (((r.st.layout src).placed l ++ recut src l : List CakeSlot) : Multiset CakeSlot)
    rw [← Multiset.coe_add]
    exact add_le_add (famOf_le_placed hr src {lR, lQ} l) le_rfl
  have hG : (intactGrants r.st src (recut src) l : Multiset CakeSlot) ≤ HA + S + m := by
    calc _ ≤ (intactGrants r.st src (recut src) l : Multiset CakeSlot) + a :=
          Multiset.le_add_right _ _
      _ = _ := by rw [← hma, hW]
  have hF : F ≤ (d.cropGrants lR lQ xR Q l : Multiset CakeSlot) + (HA + m) := by
    rw [hcrop]
    calc F ≤ HA + S + m := hFg.trans hG
      _ = S + (HA + m) := by abel
      _ ≤ _ := add_le_add (Multiset.le_add_left _ _) le_rfl
  refine le_of_le_add_disj hF fun x hx => ?_
  have hF' : F = ((famOf r.lay (r.lay.sg src) {lR, lQ} l ++ recut src l : List CakeSlot) :
      Multiset CakeSlot) := by rw [← Multiset.coe_add]
  have hAn : A ∉ F := by
    rw [hF']
    have e : A = atom r.lay.S (.sp 6) := hr.anchor
    rw [e]
    exact special_not_mem_b hc src {lR, lQ} l (tI_ne_six src).symm (six_ne_wI src)
  have hTn : T ∉ F := by
    rw [hF']
    exact special_not_mem_b hc src {lR, lQ} l (tI_rev_ne dst) (tI_ne_wI_rev dst)
  have hB0 : l = lR → homeB r 0 lR ∉ F := by
    rintro rfl
    rw [hF']
    exact home_not_mem_b hc src (by simp) 0
  have hB1 : l = lQ → homeB r 1 lQ ∉ F := by
    rintro rfl
    rw [hF']
    exact home_not_mem_b hc src (by simp) 1
  rcases Multiset.mem_add.mp hx with hx | hx
  · rcases mem_hostPart (Multiset.mem_coe.mp hx) with ⟨-, h⟩ | ⟨-, h⟩
    · rw [List.mem_singleton.mp h]; exact hAn
    · rw [List.mem_singleton.mp h]; exact hTn
  · rcases hm x hx with rfl | rfl | ⟨hl, rfl⟩ | ⟨hl, rfl⟩
    · exact hAn
    · exact hTn
    · exact hB0 hl
    · exact hB1 hl

-- [OracleDenseF5ProbeBridge 1055]
/-- **The two-crop account holds one piece more than the source layout**
(`crop_card_sum`). -/
theorem crop_card_sum_b (hc : BridgeCtx C_w j₀ V inp r st ext steps recut) {hk : 1 ≤ k}
    {dst : Fin 2}
    {hP : IsConsecutiveShellPartition hk (atom r.lay.S (.sp (tI dst))) (shellByPos inp r.st dst)}
    {sR sS c0 dem : Fin k → ℝ} (lR lQ : Fin k) (xR : ℝ) (Q : CakeSlot) :
    ∑ l, ((mkF5Data inp r hk dst steps recut hP sR sS c0 dem).cropGrants lR lQ xR Q l).length =
      ∑ l, (intactGrants r.st dst.rev (recut dst.rev) l).length + 1 := by
  have hinp := hc.inp_valid
  have hr := hc.ready
  set src := dst.rev with hsrc
  set d := mkF5Data inp r hk dst steps recut hP sR sS c0 dem
  have hsr : src.rev = dst := Fin.rev_rev dst
  obtain ⟨hs, -, -⟩ := v2_swapHyp hinp hr src (recut src)
  rw [hsr] at hs
  obtain ⟨u, hu⟩ := hc.last src
  have h0 := SetCover.ofSlotCover (hc.lastFacts src hu).1
  have key : ∀ l, (d.cropGrants lR lQ xR Q l).length +
      ((if l = lR then 1 else 0) + (if l = lQ then 1 else 0)) +
      ((if depot₀ inp ≠ lR ∧ l = depot₀ inp then 1 else 0) + (if depot₀ inp ≠ lQ ∧ l = depot₀ inp then 1 else 0) +
        (if lR ≠ depot₀ inp ∧ l = lR then 1 else 0) + (if lQ ≠ depot₀ inp ∧ l = lQ then 1 else 0)) =
      (intactGrants r.st src (recut src) l).length +
      ((if depot₀ inp ≠ lR ∧ l = lR then 1 else 0) + (if depot₀ inp ≠ lQ ∧ l = lQ then 1 else 0) +
        (if lR ≠ depot₀ inp ∧ l = depot₀ inp then 1 else 0) + (if lQ ≠ depot₀ inp ∧ l = depot₀ inp then 1 else 0)) +
      ((if l = lR then 1 else 0) + (if l = lQ then 2 else 0)) := by
    intro l
    obtain ⟨m, a, hma, -, hcm, hca⟩ := swap_add hinp hr src (recut src) lR lQ l
    rw [hsr] at hma
    have hperm := srcGrants_perm h0 hs lR lQ l
    have n1 := congrArg Multiset.card hma
    rw [Multiset.card_add, Multiset.card_add, Multiset.coe_card, Multiset.coe_card, hcm, hca] at n1
    have n2 := hperm.length_eq
    rw [List.length_append, length_hostPart] at n2
    have n3 : (d.cropGrants lR lQ xR Q l).length =
        (hostPart [d.anchorHost.suffixAt xR] [d.shell.prefixAt Q.leftEnd, d.shell.suffixAt Q.rightEnd]
          lR lQ l).length + (d.srcRest lR lQ l).length := List.length_append
    rw [length_hostPart] at n3
    have n4 : d.srcRest lR lQ l = srcRestOf r.st.anchorHost (atom r.lay.S (.sp (tI dst)))
        (homeB r 0) (homeB r 1) (depot₀ inp) (intactGrants r.st src (recut src)) lR lQ l := rfl
    rw [n4] at n3
    simp only [List.length_cons, List.length_nil, zero_add, Nat.reduceAdd] at n2 n3
    omega
  have hsum := congrArg (fun f : Fin k → ℕ => ∑ l, f l) (funext key)
  simp only [Finset.sum_add_distrib] at hsum
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true, sum_ite_and_eq] at hsum
  omega

-- [OracleDenseF5ProbeBridge 1115]
/-- **Every outcome of the Section F.5 stage satisfies the extended fragmentation invariant**
(`F5FragOK`), from the children of the probe's state `st` and its recut
(`f5FragOK_of` for any `st` with `SamePhys r st`). -/
theorem f5FragOK_of_samePhys (hc : BridgeCtx C_w j₀ V inp r st ext steps recut)
    {β : Type*} [DecidableEq β] {blk : Fin k → β} (hch : ChildrenOK C_w j₀ V inp blk st steps)
    (hrok : ∀ a, RecutOK V st blk a (steps a) (recut a))
    (hco : ∀ a x y, inp.reader x = inp.reader y →
      (st.layout a).child.reader x = (st.layout a).child.reader y)
    (hB : (Finset.univ.image blk).card ≤ Bmax K) (hcontig : ContigBlk (blk ∘ (stockOrder k).symm))
    (dst : Fin 2) : F5FragOK C_w V inp blk r steps recut dst := by
  intro hk hP sR sS c0 dem out hshape hsem
  have hinp := hc.inp_valid
  have hr := hc.ready
  have hdense := hc.dense
  set d := mkF5Data inp r hk dst steps recut hP sR sS c0 dem with hd_def
  have hpw := grantsPW_outGrants hsem
  have hm : r.P.m = GlobalComplexity.stockM K inp.j := hr.P_m
  have hdec : ∀ (a : Fin 2) {Ts : CakeSlot} {Fs : Fin k → CakeSlot},
      IsConsecutiveShellPartition hk Ts (fun i => Fs (shellTitle r.lay.d i)) →
      ∀ (Eh : Finset (Fin k)), Eh.card ≤ 2 → ∀ (X : Fin k → List CakeSlot),
      ∑ l, (X l).length ≤ 1500 * GlobalComplexity.stockM K inp.j + 400 →
      ∀ {g : Fin k → List CakeSlot}, GrantsPW g →
      (∀ l, (g l).Perm (famOf r.lay Fs Eh l ++ X l ++ recut a l)) →
      DenseGrantsFrag2 K inp.j inp.G inp.reader blk g :=
    fun a _ _ hFs Eh hEh X hX _ hpw hg => frag_of_decomp_b hc a (hch.shrink a) (hco a) blk
      (hch.frag a) (hrok a).2.2 hB hcontig hk hFs Eh hEh X hX hpw hg
  have hlenE : d.E.length ≤ divSlotCap K (inp.j + 1) + 3 := by
    obtain ⟨t, ht⟩ := hc.last dst
    show (recHeld (steps dst)).length ≤ _
    rw [recHeld_of ht]
    exact lastHeld_length_le (hch.Elen dst t (List.mem_of_getLast? ht))
  have hlenC : d.C.toList.length ≤ 1 := by cases d.C <;> simp
  rcases hshape with ⟨D, i₁, i₂, rfl⟩ | ⟨G', xR, hpart, rfl⟩ | ⟨G', xR, sE, sC, sR', kind, hpart, rfl⟩ |
      ⟨lR, lQ, xR, Q, rate, sC, sR', sQ, kind, hQ, rfl⟩
  · exact denseOutFrag2_discrepancy K inp.j inp.G inp.reader blk D i₁ i₂
  · -- a completion on the rebalanced grants
    have hX := sum_Xret_le hr dst (fun t => G' ((shellTitle (depot₀ inp)).symm t))
      (r.st.anchorHost.suffixAt xR)
    unfold DenseOutFrag2 outGrants
    refine hdec dst (Fs := fun t => G' ((shellTitle (depot₀ inp)).symm t)) (rebal_part hr hpart)
      ∅ (by simp)
      (fun l => Xret inp r dst (fun t => G' ((shellTitle (depot₀ inp)).symm t))
        (r.st.anchorHost.suffixAt xR) l ++ (if l = depot₀ inp then d.retRest ++ [d.anchor xR] else []))
      ?_ (by simpa [outGrants] using hpw) (fun l => ?_)
    · rw [Finset.sum_congr rfl fun l _ => List.length_append, Finset.sum_add_distrib]
      have e : ∑ l : Fin k, (if l = depot₀ inp then d.retRest ++ [d.anchor xR] else []).length =
          d.retRest.length + 1 := by
        rw [Finset.sum_eq_single (depot₀ inp)]
        · simp
        · intro l _ hl; simp [hl]
        · simp
      rw [e]
      have : d.retRest.length ≤ divSlotCap K (inp.j + 1) + 4 := by
        unfold F5Data.retRest; rw [List.length_append, List.length_map]; omega
      have hcap : divSlotCap K (inp.j + 1) ≤ GlobalComplexity.stockM K inp.j :=
        OracleDenseHandOff.divSlotCap_succ_le_stockM hinp.K_cutoff hdense
      omega
    · have h := rebGrants_perm (steps := steps) (recut := recut) (hP := hP) (sR := sR) (sS := sS)
        (c0 := c0) (dem := dem) hinp hr G' xR l
      rw [mkF5Data_depot hk]
      refine (h.append_right _).trans ?_
      simp only [List.append_assoc]
      exact List.Perm.append_left _ (List.Perm.append_left _ List.perm_append_comm)
  · -- a division of the retained account
    have hX := sum_Xret_le hr dst (fun t => G' ((shellTitle (depot₀ inp)).symm t))
      (r.st.anchorHost.suffixAt xR)
    unfold DenseOutFrag2 outGrants
    refine hdec dst (Fs := fun t => G' ((shellTitle (depot₀ inp)).symm t)) (rebal_part hr hpart)
      ∅ (by simp)
      (fun l => Xret inp r dst (fun t => G' ((shellTitle (depot₀ inp)).symm t))
        (r.st.anchorHost.suffixAt xR) l) (by omega) (by simpa [outGrants] using hpw) (fun l => ?_)
    exact rebGrants_perm (steps := steps) (recut := recut) (hP := hP) (sR := sR) (sS := sS)
        (c0 := c0) (dem := dem) hinp hr G' xR l
  · -- a division of the two-crop account
    set src := dst.rev
    have hFs : IsConsecutiveShellPartition hk (atom r.lay.S (.sp (tI src)))
        fun i => r.lay.sg src (shellTitle r.lay.d i) := by
      rw [hr.lay_d]; exact (hr.shells src).2 hk
    have hle := fun l => crop_le_b (steps := steps) (recut := recut) (hP := hP) (sR := sR)
      (sS := sS) (c0 := c0) (dem := dem) hc lR lQ xR Q l
    have hperm := fun l => perm_of_le (hle l)
    have hsum : ∑ l, (d.cropGrants lR lQ xR Q l).length =
        ∑ l, (intactGrants r.st src (recut src) l).length + 1 :=
      crop_card_sum_b (steps := steps) (recut := recut) (hP := hP) (sR := sR) (sS := sS)
        (c0 := c0) (dem := dem) hc lR lQ xR Q
    have hpl := sum_placed_le hr src (r.lay.sg src) {lR, lQ}
    have hEh : ({lR, lQ} : Finset (Fin k)).card ≤ 2 := Finset.card_le_two
    set X : Fin k → List CakeSlot := fun l =>
      (((d.cropGrants lR lQ xR Q l : Multiset CakeSlot) -
        ((famOf r.lay (r.lay.sg src) {lR, lQ} l : Multiset CakeSlot) + recut src l)).toList)
    have hlen : ∀ l, (d.cropGrants lR lQ xR Q l).length =
        (famOf r.lay (r.lay.sg src) {lR, lQ} l).length + (X l).length + (recut src l).length := by
      intro l
      have := (hperm l).length_eq
      simpa only [List.length_append] using this
    have hint : ∀ l, (intactGrants r.st src (recut src) l).length =
        ((r.st.layout src).placed l).length + (recut src l).length := fun l => List.length_append
    have hsX : ∑ l, (X l).length ≤ 1500 * GlobalComplexity.stockM K inp.j + 400 := by
      have h1 : ∑ l, (d.cropGrants lR lQ xR Q l).length =
          ∑ l, (famOf r.lay (r.lay.sg src) {lR, lQ} l).length + ∑ l, (X l).length +
            ∑ l, (recut src l).length := by
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun l _ => hlen l
      have h2 : ∑ l, (intactGrants r.st src (recut src) l).length =
          ∑ l, ((r.st.layout src).placed l).length + ∑ l, (recut src l).length := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun l _ => hint l
      omega
    unfold DenseOutFrag2 outGrants
    exact hdec src hFs {lR, lQ} hEh X hsX (by simpa [outGrants] using hpw) hperm

end

section
open LeanCubic.UpperBound.OracleDenseF5ProbeBridge
open LeanCubic.UpperBound
open LeanCubic.UpperBound.TrialToolkit
open LeanCubic.UpperBound.OracleDenseTypes
open LeanCubic.UpperBound.OracleDenseAuditF5
open LeanCubic.UpperBound.OracleDenseAuditG3
open LeanCubic.UpperBound.OracleDenseG3Restore
open LeanCubic.UpperBound.OracleDenseG3F5Bridge
open LeanCubic.UpperBound.OracleDenseH1Recut
open LeanCubic.UpperBound.OracleDenseBlockPrelim
open LeanCubic.UpperBound.OracleDenseF1Transfer
open LeanCubic.UpperBound.OracleDenseF1Complete
open LeanCubic.UpperBound.OracleDensePrelimV2
open LeanCubic.UpperBound.OracleDenseHandOff
open LeanCubic.UpperBound.OracleDenseF5Probe
open LeanCubic.UpperBound.OracleDenseF5Recut (spI spareHost mkF5Data shellByPos recHeld recMatch
  recHeld_of recMatch_of retBase homeB F5DoneShape F5Extra F5FragOK SmallEData)
open LeanCubic.UpperBound.OracleDenseC2Prelim (atom wI tI wO tO depot₀ AIdx c2Bank)
open Set MeasureTheory
open scoped BigOperators

open Classical

variable {n K k : ℕ}


-- [OracleDenseF5ProbeBridge 1858]
/-- **What the runner needs**: the hypotheses of the probe on `st` other than the spare hosts, the
ready hand-off `r` placing the same pieces, and what the fragmentation of the stage's outcomes needs
(`f5FragOK_of_samePhys`). -/
structure RunHyp (C_w : ℝ) (j₀ : ℕ) (V : Fin n → CakeValuation) (inp : EnclosedLevelInput n K k)
    {β : Type*} [DecidableEq β] (blk : Fin k → β) (r : PrelimV2Ready n K k)
    (st : DensePrelimState n K k) (ext : DenseAuditExtData n K k)
    (steps : Fin 2 → List (ChildStep n K k)) (recut : Fin 2 → Fin k → List CakeSlot) : Prop where
  hCw : 0 ≤ C_w
  inp_valid : inp.Valid j₀ V
  dense : inp.j ≤ GlobalComplexity.levelsH K
  ready : r.ValidOP j₀ V inp
  same : SamePhys r st
  st_valid : st.Valid j₀ V inp
  ext_valid : DenseAuditExtValid j₀ V inp st ext
  free : ∀ a i, ∃ x₀, (i, x₀) ∈ inp.G.edges ∧ ext.debits a i x₀ = []
  children : ChildrenOK C_w j₀ V inp blk st steps
  recut_ok : ∀ a, RecutOK V st blk a (steps a) (recut a)
  no_lift : ∀ a, NoLift V inp (steps a)
  frag : ∀ a, DenseGrantsFrag2 K inp.j inp.G inp.reader blk (intactGrants st a (recut a))
  keep_fails : ∀ a, KeepFails V inp st a (steps a) (recut a)
  co : ∀ a x y, inp.reader x = inp.reader y →
    (st.layout a).child.reader x = (st.layout a).child.reader y
  blocks : (Finset.univ.image blk).card ≤ Bmax K
  contig : ContigBlk (blk ∘ (stockOrder k).symm)

end

section
open LeanCubic.UpperBound.OracleDenseF5ProbeBridge
open LeanCubic.UpperBound
open LeanCubic.UpperBound.TrialToolkit
open LeanCubic.UpperBound.OracleDenseTypes
open LeanCubic.UpperBound.OracleDenseAuditF5
open LeanCubic.UpperBound.OracleDenseAuditG3
open LeanCubic.UpperBound.OracleDenseG3Restore
open LeanCubic.UpperBound.OracleDenseG3F5Bridge
open LeanCubic.UpperBound.OracleDenseH1Recut
open LeanCubic.UpperBound.OracleDenseBlockPrelim
open LeanCubic.UpperBound.OracleDenseF1Transfer
open LeanCubic.UpperBound.OracleDenseF1Complete
open LeanCubic.UpperBound.OracleDensePrelimV2
open LeanCubic.UpperBound.OracleDenseHandOff
open LeanCubic.UpperBound.OracleDenseF5Probe
open LeanCubic.UpperBound.OracleDenseF5Recut (spI spareHost mkF5Data shellByPos recHeld recMatch
  recHeld_of recMatch_of retBase homeB F5DoneShape F5Extra F5FragOK SmallEData)
open LeanCubic.UpperBound.OracleDenseC2Prelim (atom wI tI wO tO depot₀ AIdx c2Bank)
open Set MeasureTheory
open scoped BigOperators

open Classical

variable {n K k : ℕ}

variable {C_w : ℝ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {j₀ : ℕ}
  {r : PrelimV2Ready n K k} {st : DensePrelimState n K k} {ext : DenseAuditExtData n K k}
  {steps : Fin 2 → List (ChildStep n K k)} {recut : Fin 2 → Fin k → List CakeSlot}
  {β : Type*} [DecidableEq β] {blk : Fin k → β}


-- [OracleDenseF5ProbeBridge 1886]
/-- **The hypotheses of the probe, with the spare hosts of the stock** (`v2_spare_hyp`). -/
theorem RunHyp.probeHyp (hh : RunHyp C_w j₀ V inp blk r st ext steps recut) :
    ProbeHyp C_w j₀ V inp st ext blk (spareHost r) steps recut := by
  obtain ⟨hs1, hs2, hs3⟩ := v2_spare_hyp hh.inp_valid hh.ready hh.same
  exact ⟨hh.inp_valid, hh.dense, hh.st_valid, hh.ext_valid, hh.free, hs1, hs2, hs3,
    hh.children.record, hh.children.Elen, hh.recut_ok, hh.no_lift, hh.frag, hh.keep_fails⟩

-- [OracleDenseF5ProbeBridge 1892]
theorem RunHyp.ctx (hh : RunHyp C_w j₀ V inp blk r st ext steps recut) :
    BridgeCtx C_w j₀ V inp r st ext steps recut :=
  ⟨hh.hCw, hh.inp_valid, hh.dense, hh.ready, hh.same, hh.st_valid, hh.ext_valid,
    hh.children.record, fun a t ht => (hh.recut_ok a).1 t ht⟩

-- [OracleDenseF5ProbeBridge 1897]
theorem RunHyp.fragOK (hh : RunHyp C_w j₀ V inp blk r st ext steps recut) (dst : Fin 2) :
    F5FragOK C_w V inp blk r steps recut dst :=
  f5FragOK_of_samePhys hh.ctx hh.children hh.recut_ok hh.co hh.blocks hh.contig dst

-- [OracleDenseF5ProbeBridge 1902]
/-- The held charts of both layouts have at most `divSlotCap K (j + 1) + 3` slots. -/
lemma BridgeCtx.recHeld_len (hc : BridgeCtx C_w j₀ V inp r st ext steps recut)
    (hElen : ∀ a, ∀ t ∈ steps a, ∀ acct kind, t.out = .earlyDivision acct kind →
      acct.E.length ≤ divSlotCap K (inp.j + 1)) (a : Fin 2) :
    (recHeld (steps a)).length ≤ divSlotCap K (inp.j + 1) + 3 := by
  obtain ⟨t, ht⟩ := hc.last a
  rw [recHeld_of ht]
  exact OracleDenseF5Recut.lastHeld_length_le (hElen a t (List.mem_of_getLast? ht))

end

section
open LeanCubic.UpperBound.OracleDenseSmallEPay
open LeanCubic.UpperBound
open LeanCubic.UpperBound.TrialToolkit
open LeanCubic.UpperBound.OracleDenseTypes
open LeanCubic.UpperBound.OracleDenseAuditF5
open LeanCubic.UpperBound.OracleDenseAuditG3
open LeanCubic.UpperBound.OracleDenseG3Restore
open LeanCubic.UpperBound.OracleDenseG3F5Bridge
open LeanCubic.UpperBound.OracleDenseH1Recut
open LeanCubic.UpperBound.OracleDenseBlockPrelim
open LeanCubic.UpperBound.OracleDenseF1Transfer
open LeanCubic.UpperBound.OracleDenseF1Complete
open LeanCubic.UpperBound.OracleDensePrelimV2
open LeanCubic.UpperBound.OracleDenseF5Recut
open LeanCubic.UpperBound.OracleDenseC2Prelim (atom wI tI wO tO depot₀ AIdx c2Bank)
open Set MeasureTheory
open scoped BigOperators

open Classical

variable {n K k : ℕ}

variable {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {j₀ : ℕ}
  {r : PrelimV2Ready n K k}


-- [OracleDenseSmallEPay 1652]
/-- Row `i` is matched in `r.full.M`. -/
lemma full_M_edge (hr : r.ValidOP j₀ V inp) (i : Fin k) : (i, r.full.M i) ∈ inp.G.edges := by
  have hm := (hr.ext_valid.entry_account 0).matching i
  have e : (OracleDenseAuditG3.entryAccount inp r.st r.ext 0).M_acct = r.full.M := by
    show r.ext.entryMatching 0 = r.full.M
    exact hr.entry_matching 0
  rw [e] at hm
  exact hm

-- [OracleDenseSmallEPay 1661]
/-- The recorded score is the score of the placed pieces. -/
lemma zsc_eq (hr : r.ValidOP j₀ V inp) (a : Fin 2) {i l : Fin k} (hil : (i, l) ∈ inp.G.edges) :
    zsc inp r a i l = inp.score V (r.st.layout a).placed i l := by
  unfold zsc
  rw [hr.ext_valid.placedVal_eq a i l hil]
  rfl

-- [OracleDenseSmallEPay 1668]
/-- The cap is attained, and every recorded score is at most the cap. -/
lemma zsc_le_cap (hr : r.ValidOP j₀ V inp) (a : Fin 2) {i l : Fin k}
    (hil : (i, l) ∈ inp.G.edges) : zsc inp r a i l ≤ r.ext.commonCap a i := by
  rw [zsc_eq hr a hil, hr.cap_eq a i]
  exact BipOpenGraph.le_openRowMax _ hil

-- [OracleDenseSmallEPay 1673]
lemma lMax_spec (hr : r.ValidOP j₀ V inp) (a : Fin 2) (i : Fin k) :
    (i, lMax inp r a i) ∈ inp.G.edges ∧ zsc inp r a i (lMax inp r a i) = r.ext.commonCap a i := by
  have hex : ∃ l, (i, l) ∈ inp.G.edges ∧ zsc inp r a i l = r.ext.commonCap a i := by
    have hne : (inp.G.neighbors i).Nonempty :=
      ⟨r.full.M i, inp.G.mem_neighbors.mpr (full_M_edge hr i)⟩
    obtain ⟨l, hl, hmax⟩ := Finset.exists_mem_eq_sup' hne
      (fun l => inp.score V (r.st.layout a).placed i l)
    have hil : (i, l) ∈ inp.G.edges := inp.G.mem_neighbors.mp hl
    refine ⟨l, hil, ?_⟩
    rw [zsc_eq hr a hil, hr.cap_eq a i]
    simp only [BipOpenGraph.openRowMax, hne, ↓reduceDIte]
    exact hmax.symm
  unfold lMax
  rw [dite_eq_left_of_eq_true (eq_true hex)]
  exact hex.choose_spec

-- [OracleDenseSmallEPay 1691]
/-- **The matched-entry error is small**: it is nonnegative and at most the old compression error,
which the anchor's fit bounds by `F σ_i(W) / (200 k K_tax)`. -/
lemma mTarget_bounds (hinp : inp.Valid j₀ V) (hr : r.ValidOP j₀ V inp) (a : Fin 2) (i : Fin k) :
    0 ≤ mTarget inp r a i ∧ mTarget inp r a i ≤ r.st.bErr i ∧
      KtaxF k * mTarget inp r a i ≤ Fm k * inp.mval V i inp.W_slot.toSet / (200 * k) := by
  have hk : 1 ≤ k := le_trans (by norm_num) hinp.two_le_k
  have hM := full_M_edge hr i
  have h0 : 0 ≤ mTarget inp r a i := by
    unfold mTarget; linarith [zsc_le_cap hr a hM]
  have hW : 0 < inp.mval V i (r.st.layout a).child.W_slot.toSet := by
    have h1 := hr.ext_valid.slot_share a i
    have h2 := hinp.mval_pos i
    have hFs : F_slot k = Fm k := by
      rw [OracleDensePrelimV2.F_slot_eq, ← OracleDensePrelimV2.AF5_Fm_eq]
    have h3 : (0 : ℝ) < F_slot k := by rw [hFs]; exact Fm_pos hk
    nlinarith
  have hge := hr.ext_valid.parent_table_ge a i (r.full.M i) hM
  rw [hr.matched_free a i] at hge
  have hlv : listVal (V (inp.reader i)) ([] : List CakeSlot) = 0 := by simp [listVal]
  rw [hlv] at hge
  have hle : mTarget inp r a i ≤ r.st.bErr i := by
    have := hge (by linarith)
    unfold mTarget zsc; linarith
  refine ⟨h0, hle, ?_⟩
  have hK := (KtaxF_ge_one hk)
  have := hr.bErr_strict i
  calc KtaxF k * mTarget inp r a i ≤ KtaxF k * r.st.bErr i :=
        mul_le_mul_of_nonneg_left hle (by linarith)
    _ ≤ _ := this

-- [OracleDenseSmallEPay 1720]
/-- The matched-entry error is at most row `i`'s value of `W_a`. -/
lemma mTarget_le_W (hinp : inp.Valid j₀ V) (hr : r.ValidOP j₀ V inp) (a : Fin 2) (i : Fin k) :
    mTarget inp r a i ≤ (V (inp.reader i)).val (wSlot r a).toSet := by
  have hk : 1 ≤ k := le_trans (by norm_num) hinp.two_le_k
  obtain ⟨h0, -, hK⟩ := mTarget_bounds hinp hr a i
  have hss := hr.ext_valid.slot_share a i
  have hKpos : 1 ≤ KtaxF k := KtaxF_ge_one hk
  have hwpos := (hinp.mval_pos i).le
  have hF0 : 0 ≤ Fm k := (Fm_pos hk).le
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hFs : F_slot k = Fm k := by
    rw [OracleDensePrelimV2.F_slot_eq, ← OracleDensePrelimV2.AF5_Fm_eq]
  rw [hFs] at hss
  have h1 : Fm k * inp.mval V i inp.W_slot.toSet / (200 * k) ≤
      Fm k / 2 * inp.mval V i inp.W_slot.toSet := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [mul_nonneg hF0 hwpos]
  have h2 : mTarget inp r a i ≤ KtaxF k * mTarget inp r a i := by nlinarith
  show _ ≤ inp.mval V i (r.st.layout a).child.W_slot.toSet
  linarith

-- [OracleDenseSmallEPay 1741]
/-- **The readings.** Every cut and every reading is exact, within `6 k` queries. -/
theorem zReads_spec (hinp : inp.Valid j₀ V) (hr : r.ValidOP j₀ V inp) :
    RWTree.Spec V (fun rd => ∀ a i, ZReadOK V inp r a i (rd a i)) (6 * k)
      (runFin 2 fun a => runFin k fun i => zRead inp r a i) := by
  have hk : 1 ≤ k := le_trans (by norm_num) hinp.two_le_k
  have hinner : ∀ a i, RWTree.Spec V (ZReadOK V inp r a i) 3 (zRead inp r a i) := by
    intro a i
    obtain ⟨h0, -, -⟩ := mTarget_bounds hinp hr a i
    set W := wSlot r a
    have hWleft : 0 ≤ W.leftEnd := W.hLeft
    have hWl1 : W.leftEnd ≤ 1 := W.hLe.trans W.hRight
    have htle := mTarget_le_W hinp hr a i
    have htle1 : mTarget inp r a i ≤ (V (inp.reader i)).val (Set.Icc W.leftEnd 1) := by
      refine htle.trans ((V (inp.reader i)).val_mono fun x hx => ⟨hx.1.le, hx.2.trans W.hRight⟩)
    have h3 : RWTree.Spec V (ZReadOK V inp r a i) (1 + (1 + 1)) (zRead inp r a i) := by
      unfold zRead
      refine (RWTree.Spec.askCut (inp.reader i) hWleft hWl1 h0 htle1).bind fun x hx => ?_
      refine (readSlotIn_spec V _ _).bind fun cPe hcPe => ?_
      refine (readSlotIn_spec V _ _).map fun cW hcW => ?_
      exact ⟨hx.1, hx.2.1, hx.2.2, hcPe, hcW⟩
    exact h3.mono_budget (by norm_num)
  have hrow : ∀ a, RWTree.Spec V (fun v => ∀ i, ZReadOK V inp r a i (v i)) (3 * k)
      (runFin k fun i => zRead inp r a i) := by
    intro a
    have := spec_runFin (V := V) k (fun i o => ZReadOK V inp r a i o) (fun _ => 3) _ (hinner a)
    simpa [mul_comm] using this
  have h2 := spec_runFin (V := V) 2
    (fun a (v : Fin k → ℝ × ℝ × ℝ) => ∀ i, ZReadOK V inp r a i (v i)) (fun _ => 3 * k)
    _ hrow
  refine h2.mono_budget ?_
  simp
  omega

end

section
open LeanCubic.UpperBound.OracleDenseSmallEPay
open LeanCubic.UpperBound
open LeanCubic.UpperBound.TrialToolkit
open LeanCubic.UpperBound.OracleDenseTypes
open LeanCubic.UpperBound.OracleDenseAuditF5
open LeanCubic.UpperBound.OracleDenseAuditG3
open LeanCubic.UpperBound.OracleDenseG3Restore
open LeanCubic.UpperBound.OracleDenseG3F5Bridge
open LeanCubic.UpperBound.OracleDenseH1Recut
open LeanCubic.UpperBound.OracleDenseBlockPrelim
open LeanCubic.UpperBound.OracleDenseF1Transfer
open LeanCubic.UpperBound.OracleDenseF1Complete
open LeanCubic.UpperBound.OracleDensePrelimV2
open LeanCubic.UpperBound.OracleDenseF5Recut
open LeanCubic.UpperBound.OracleDenseC2Prelim (atom wI tI wO tO depot₀ AIdx c2Bank)
open Set MeasureTheory
open scoped BigOperators

open Classical

variable {n K k : ℕ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {j₀ : ℕ}
  {r : PrelimV2Ready n K k}


-- [OracleDenseSmallEPay 1783]
/-- The child's representative reads with the child's reader. -/
lemma zRep_reader (hr : r.ValidOP j₀ V inp) (a : Fin 2) (i : Fin k) :
    inp.reader (zRep r a i) = (r.st.layout a).child.reader i := by
  have hfr := (hr.st_valid.child_frame a).1
  have hrep := hr.st_valid.child_reps a ((r.st.layout a).child.cls i)
  unfold zRep EnclosedLevelInput.reader
  rw [hrep, hfr]

-- [OracleDenseSmallEPay 1791]
/-- The prefix of a reading is worth the matched-entry error in row `i`. -/
lemma pe_val (hinp : inp.Valid j₀ V) (hr : r.ValidOP j₀ V inp) {a : Fin 2} {i : Fin k}
    {o : ℝ × ℝ × ℝ} (ho : ZReadOK V inp r a i o) :
    inp.mval V i ((wSlot r a).prefixAt o.1).toSet = mTarget inp r a i :=
  prefix_val (V (inp.reader i)) (wSlot r a) ho.1 ho.2.2.1 (mTarget_le_W hinp hr a i)

-- [OracleDenseSmallEPay 1809]
/-- The old child table is at most `0` on the edges, and `0` at the matched title. -/
lemma oldA_facts (hr : r.ValidOP j₀ V inp) (a : Fin 2) (i : Fin k) :
    (∀ l, (i, l) ∈ inp.G.edges → (r.st.layout a).child.A_mod i l ≤ 0) ∧
      (r.st.layout a).child.A_mod i (r.full.M i) = 0 := by
  refine ⟨fun l hl => ?_, ?_⟩
  · rw [hr.ext_valid.child_table a i l hl]
    have := listVal_nonneg' (V ((r.st.layout a).child.reader i)) (r.ext.debits a i l)
    linarith
  · rw [hr.ext_valid.child_table a i _ (full_M_edge hr i), hr.matched_free a i, listVal_nil',
      neg_zero]

-- [OracleDenseSmallEPay 1863]
/-- **The refined state and extension are valid.** -/
theorem zState_valid (hinp : inp.Valid j₀ V) (hr : r.ValidOP j₀ V inp) (hz : ZeroMErrHyp V inp r)
    {rd : Fin 2 → Fin k → ℝ × ℝ × ℝ} (hrd : ∀ a i, ZReadOK V inp r a i (rd a i))
    (hsmall : ∀ a i, (rd a i).2.1 ≤ tau_0_tol TK.T_trial k / 2 * (rd a i).2.2) :
    (zState inp r rd).Valid j₀ V inp ∧
      DenseAuditExtValid j₀ V inp (zState inp r rd) (zExt inp r rd) := by
  have hk : 1 ≤ k := le_trans (by norm_num) hinp.two_le_k
  have hst := hr.st_valid
  have hext := hr.ext_valid
  have hτ : 0 ≤ tau_0_tol TK.T_trial k := by
    unfold tau_0_tol N_prec
    have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    positivity
  have hcPe0 : ∀ a i, 0 ≤ (rd a i).2.1 := fun a i => by
    rw [(hrd a i).2.2.2.1]; exact (V _).val_nonneg _
  have hzA_le : ∀ a i l, (i, l) ∈ inp.G.edges → zChildA inp r rd a i l ≤ 0 := by
    intro a i l hl
    unfold zChildA
    split_ifs
    · exact le_rfl
    · linarith [hcPe0 a i]
    · exact (oldA_facts hr a i).1 l hl
  have hzA_M : ∀ a i, zChildA inp r rd a i (r.full.M i) ≤ 0 :=
    fun a i => hzA_le a i _ (full_M_edge hr i)
  have hfit0 : ∀ i, 0 ≤ (OracleDenseStockPrelim.fitC inp r.full.sv (inp.cls i)).b * r.full.sv i :=
    fun i => mul_nonneg (OptimalPrivateFit.b_nonneg _) (by rw [hr.sv_eq i]; exact (hinp.mval_pos i).le)
  constructor
  · refine { hst with child_valid := fun a => ?_, bErr_nonneg := hfit0 }
    have hcv := hst.child_valid a
    have hG : (r.st.layout a).child.G = inp.G := (hst.child_frame a).2.2.2
    have hM : (r.st.layout a).child.M₀ = r.full.M := hz.child_M a
    refine { hcv with c0_deficit := fun i b hb => ?_, entrance_shortfall := fun i => ?_ }
    · show zChildA inp r rd a i ((r.st.layout a).child.M₀ i) - zChildA inp r rd a i b ≤
        (r.st.layout a).child.c0_bound i
      rw [hM]
      change (i, b) ∈ (r.st.layout a).child.G.edges at hb
      rw [hG] at hb
      have hMle := hzA_M a i
      have hold := hcv.c0_deficit i b (by rw [hG]; exact hb)
      rw [hM, (oldA_facts hr a i).2] at hold
      have hc0 := hcv.c0_nonneg i
      by_cases hbM : b = r.full.M i
      · rw [hbM, sub_self]; exact hc0
      · have hb' : -zChildA inp r rd a i b ≤ (r.st.layout a).child.c0_bound i := by
          unfold zChildA
          split_ifs with h1
          · rw [neg_zero]; exact hc0
          · linarith
        linarith
    · show ((r.st.layout a).child.G).rowShortfall (zChildA inp r rd a)
        ((r.st.layout a).child.M₀) i ≤
          tau_0_tol TK.T_trial k * (V ((r.st.layout a).child.reader i)).val
            (r.st.layout a).child.W_slot.toSet
      rw [hG, hM, BipOpenGraph.rowShortfall_eq_openRowMax_sub _ _ (full_M_edge hr i)]
      have hne : (inp.G.neighbors i).Nonempty :=
        ⟨r.full.M i, inp.G.mem_neighbors.mpr (full_M_edge hr i)⟩
      have hmax : inp.G.openRowMax (zChildA inp r rd a) i ≤ 0 :=
        BipOpenGraph.openRowMax_le_of_forall hne fun l hl => hzA_le a i l hl
      have hM' : -zChildA inp r rd a i (r.full.M i) ≤ (rd a i).2.1 := by
        unfold zChildA
        split_ifs with h1 h2
        · rw [neg_zero]; exact hcPe0 a i
        · linarith
        · exact absurd rfl h2
      have hcW : (rd a i).2.2 = (V ((r.st.layout a).child.reader i)).val
          (r.st.layout a).child.W_slot.toSet := (hrd a i).2.2.2.2
      have hcW0 : 0 ≤ (rd a i).2.2 := by rw [hcW]; exact (V _).val_nonneg _
      have := hsmall a i
      rw [← hcW]
      nlinarith
  · have hlen : ∀ a i l, (zDebits inp r rd a i l).length ≤ 5 := by
      intro a i l
      unfold zDebits
      split_ifs
      · simp
      · simp
      · exact hext.debits_len a i l
    have hsub : ∀ a i l, ∀ S ∈ zDebits inp r rd a i l,
        S.toSet ⊆ (r.st.layout a).child.W_slot.toSet := by
      intro a i l S hS
      unfold zDebits at hS
      split_ifs at hS
      · cases hS
      · rw [List.mem_singleton.mp hS]; exact CakeSlot.prefixAt_subset _ _
      · exact hext.debits_sub a i l S hS
    have hct : ∀ a i l, (i, l) ∈ inp.G.edges → zChildA inp r rd a i l =
        -listVal (V ((r.st.layout a).child.reader i)) (zDebits inp r rd a i l) := by
      intro a i l hl
      unfold zChildA zDebits
      split_ifs
      · rw [listVal_nil', neg_zero]
      · rw [listVal_single, (hrd a i).2.2.2.1]
      · exact hext.child_table a i l hl
    have hple : ∀ a i l, (i, l) ∈ inp.G.edges → inp.A_mod i l + r.ext.placedVal a i l ≤
        r.ext.commonCap a i - listVal (V (inp.reader i)) (zDebits inp r rd a i l) := by
      intro a i l hl
      have hle := zsc_le_cap hr a hl
      unfold zsc at hle
      unfold zDebits
      split_ifs with h1 h2
      · rw [listVal_nil']; linarith
      · subst h2
        rw [listVal_single]
        have := pe_val hinp hr (hrd a i)
        unfold EnclosedLevelInput.mval at this
        rw [this]
        unfold mTarget zsc; linarith
      · exact hext.parent_table_le a i l hl
    have hpge : ∀ a i l, (i, l) ∈ inp.G.edges →
        listVal (V (inp.reader i)) (zDebits inp r rd a i l) <
          4 * inp.mval V i (r.st.layout a).child.W_slot.toSet →
        r.ext.commonCap a i - listVal (V (inp.reader i)) (zDebits inp r rd a i l) -
            (OracleDenseStockPrelim.fitC inp r.full.sv (inp.cls i)).b * r.full.sv i ≤
          inp.A_mod i l + r.ext.placedVal a i l := by
      intro a i l hl hlt
      have hb := hfit0 i
      unfold zDebits at hlt ⊢
      split_ifs with h1 h2 <;> split_ifs at hlt
      · subst h1
        rw [listVal_nil']
        have := (lMax_spec hr a i).2
        unfold zsc at this; linarith
      · subst h2
        rw [listVal_single]
        have := pe_val hinp hr (hrd a i)
        unfold EnclosedLevelInput.mval at this
        rw [this]
        unfold mTarget zsc; linarith
      · exact hz.fit_ge a i l hl h2 hlt
    have hble : ∀ i, r.ext.K_tax *
        ((OracleDenseStockPrelim.fitC inp r.full.sv (inp.cls i)).b * r.full.sv i) ≤
        F_slot k / (200 * (k : ℝ)) * inp.mval V i inp.W_slot.toSet := by
      intro i
      have hKt : r.ext.K_tax = KtaxF k := hr.ext_stock.2.2.2.2
      have hfit := hr.fit (inp.cls i)
      have hδ : OracleDensePrelimV2.δcapV k = Fm k * ypow k 1245 / (400 * k) := by
        unfold OracleDensePrelimV2.δcapV
        rw [← OracleDensePrelimV2.AF5_Fm_eq, ← OracleDensePrelimV2.ypow_eq_yp]
      rw [hδ] at hfit
      have hsv : r.full.sv i = inp.mval V i inp.W_slot.toSet := hr.sv_eq i
      have hFs : F_slot k = Fm k := by
        rw [OracleDensePrelimV2.F_slot_eq, ← OracleDensePrelimV2.AF5_Fm_eq]
      rw [hKt, hsv, hFs]
      have hw := (hinp.mval_pos i).le
      have hK : KtaxF k * ypow k 1245 = 1 := by
        unfold KtaxF; exact inv_mul_cancel₀ (ypow_pos hk 1245).ne'
      have hKpos : 0 ≤ KtaxF k := le_trans zero_le_one (KtaxF_ge_one hk)
      have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
      have hF0 := (Fm_pos hk).le
      calc KtaxF k * ((OracleDenseStockPrelim.fitC inp r.full.sv (inp.cls i)).b *
            inp.mval V i inp.W_slot.toSet)
          ≤ KtaxF k * (Fm k * ypow k 1245 / (400 * k) * inp.mval V i inp.W_slot.toSet) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hfit hw) hKpos
        _ = (KtaxF k * ypow k 1245) * (Fm k / (400 * k)) * inp.mval V i inp.W_slot.toSet := by
            ring
        _ = Fm k / (400 * k) * inp.mval V i inp.W_slot.toSet := by rw [hK, one_mul]
        _ ≤ Fm k / (200 * k) * inp.mval V i inp.W_slot.toSet := by
            refine mul_le_mul_of_nonneg_right ?_ hw
            exact div_le_div_of_nonneg_left hF0 (by positivity) (by linarith)
    exact { hext with
      debits_len := hlen
      debits_sub := hsub
      child_table := hct
      parent_table_le := hple
      parent_table_ge := hpge
      bErr_le := hble }

-- [OracleDenseSmallEPay 2037]
/-- **The matched-debit refinement** (`zeroMErrStage_spec`). Within `6 k` queries it returns a
verified discrepancy, or the refined state and extension: valid, with a title of every row that
carries no debit, with the fit error alone as the compression error (`0` at a root call), and
with every physical field of `r.st`. -/
theorem zeroMErrStage_spec {C_w : ℝ} {β : Type*} [DecidableEq β] (blk : Fin k → β)
    (hinp : inp.Valid j₀ V) (hr : r.ValidOP j₀ V inp) (hz : ZeroMErrHyp V inp r) :
    RWTree.Spec V (ZeroMErrPost C_w j₀ V inp r blk) (6 * k) (zeroMErrStage inp r) := by
  have hk : 1 ≤ k := le_trans (by norm_num) hinp.two_le_k
  unfold zeroMErrStage
  refine (zReads_spec hinp hr).map fun rd hrd => ?_
  split_ifs with h
  · -- a child reader values its prefix at more than `τ₀ / 2` of `W_a`
    set a := h.choose with ha_def
    set i := h.choose_spec.choose with hi_def
    have hlt : tau_0_tol TK.T_trial k / 2 * (rd a i).2.2 < (rd a i).2.1 :=
      h.choose_spec.choose_spec
    set D := (wSlot r a).prefixAt (rd a i).1 with hD_def
    set i₂ := zRep r a i with hi₂_def
    have hsem : (EnclosedLevelOutcome.discrepancy D i i₂ : EnclosedLevelOutcome k).Sem C_w V inp := by
      have hho := hrd a i
      refine ⟨?_, ?_⟩
      · have h1 : D.toSet ⊆ (wSlot r a).toSet := CakeSlot.prefixAt_subset _ _
        have h2 := (hr.st_valid.cover a).rest_subset
        rw [TK.slotListSet_cons] at h2
        exact h1.trans (Set.subset_union_left.trans h2)
      · rw [disc_eq]
        have hDi : inp.mval V i D.toSet = mTarget inp r a i := pe_val hinp hr hho
        have hDi₂ : inp.mval V i₂ D.toSet = (rd a i).2.1 := by
          unfold EnclosedLevelInput.mval; rw [zRep_reader hr a i]; exact hho.2.2.2.1.symm
        have hWi₂ : (rd a i).2.2 = inp.mval V i₂ (r.st.layout a).child.W_slot.toSet := by
          unfold EnclosedLevelInput.mval; rw [zRep_reader hr a i]; exact hho.2.2.2.2
        have hss := hr.ext_valid.slot_share a i₂
        have hFs : F_slot k = Fm k := by
          rw [OracleDensePrelimV2.F_slot_eq, ← OracleDensePrelimV2.AF5_Fm_eq]
        rw [hFs] at hss
        obtain ⟨h0, -, hK⟩ := mTarget_bounds hinp hr a i
        have hwi := hinp.mval_pos i
        have hwi₂ := hinp.mval_pos i₂
        have hKpos : 0 < KtaxF k := lt_of_lt_of_le one_pos (KtaxF_ge_one hk)
        have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
        have hF0 := (Fm_pos hk).le
        rw [tau_eq] at hlt
        have hτ0 := (ypow_pos hk 35).le
        -- row `i`'s share of `D` is tiny
        have hsi : inp.mval V i D.toSet / inp.mval V i inp.W_slot.toSet ≤
            Fm k / (200 * k * KtaxF k) := by
          rw [hDi, div_le_div_iff₀ hwi (by positivity)]
          have : mTarget inp r a i * (200 * k * KtaxF k) =
              (KtaxF k * mTarget inp r a i) * (200 * k) := by ring
          rw [this]
          have h2 := mul_le_mul_of_nonneg_right hK (by positivity : (0 : ℝ) ≤ 200 * k)
          have e : Fm k * inp.mval V i inp.W_slot.toSet / (200 * k) * (200 * k) =
              Fm k * inp.mval V i inp.W_slot.toSet := by field_simp
          rw [e] at h2
          linarith
        -- row `i₂`'s share of `D` is at least `τ₀ F / 4`
        have hsi₂ : ypow k 35 * (Fm k / 2) / 2 ≤
            inp.mval V i₂ D.toSet / inp.mval V i₂ inp.W_slot.toSet := by
          rw [le_div_iff₀ hwi₂, hDi₂]
          have h3 : ypow k 35 / 2 * (Fm k / 2 * inp.mval V i₂ inp.W_slot.toSet) ≤
              ypow k 35 / 2 * (rd a i).2.2 := by
            rw [hWi₂]; exact mul_le_mul_of_nonneg_left hss (by positivity)
          nlinarith
        have hgap := disc_gap hk
        rw [abs_sub_comm]
        refine le_trans ?_ (le_abs_self _)
        linarith
    refine ⟨⟨hsem, denseOutFrag2_discrepancy _ _ _ _ _ _ _ _, fun acct kind hout => by cases hout⟩,
      D, i, i₂, rfl⟩
  · push Not at h
    obtain ⟨hst, hext⟩ := zState_valid hinp hr hz hrd h
    refine ⟨hst, hext, fun a i => ⟨lMax inp r a i, (lMax_spec hr a i).1, ?_⟩, fun i => rfl,
      fun hj i => ?_, fun a => ⟨rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩
    · show zDebits inp r rd a i (lMax inp r a i) = []
      unfold zDebits; simp
    · show (OracleDenseStockPrelim.fitC inp r.full.sv (inp.cls i)).b * r.full.sv i = 0
      rw [fitC_b_eq_zero_of_root hinp hj.symm, zero_mul]

end

section
open LeanCubic.UpperBound.OracleDenseFinePayExits
open LeanCubic.UpperBound
open LeanCubic.UpperBound.TrialToolkit
open LeanCubic.UpperBound.OracleDenseTypes
open LeanCubic.UpperBound.OracleDenseAuditF5
open LeanCubic.UpperBound.OracleDenseAuditG3
open LeanCubic.UpperBound.OracleDenseG3Restore
open LeanCubic.UpperBound.OracleDenseG3F5Bridge
open LeanCubic.UpperBound.OracleDenseH1Recut
open LeanCubic.UpperBound.OracleDenseBlockPrelim
open LeanCubic.UpperBound.OracleDenseF1Transfer
open LeanCubic.UpperBound.OracleDenseF1Complete
open LeanCubic.UpperBound.OracleDensePrelimV2
open LeanCubic.UpperBound.OracleDenseHandOff
open LeanCubic.UpperBound.OracleDenseF5Probe
open LeanCubic.UpperBound.OracleDenseF5ProbeBridge
open LeanCubic.UpperBound.OracleDenseF5Recut (spI spareHost mkF5Data shellByPos recHeld recMatch
  recHeld_of recMatch_of retBase homeB F5DoneShape F5Extra F5FragOK SmallEData)
open LeanCubic.UpperBound.OracleDenseC2Prelim (atom wI tI wO tO depot₀ AIdx c2Bank)
open Set MeasureTheory
open scoped BigOperators
open LeanCubic.UpperBound.OracleDenseF5Recut (famOf Xret)

variable {n K k : ℕ} {C_w : ℝ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k}
  {j₀ : ℕ} {r : PrelimV2Ready n K k} {st : DensePrelimState n K k} {ext : DenseAuditExtData n K k}
  {steps : Fin 2 → List (ChildStep n K k)} {recut : Fin 2 → Fin k → List CakeSlot}


-- [OracleDenseFinePayExits 940]
/-- **The extended invariant from a decomposition, with a payment.** As `frag_of_decomp_b`, for
grants `g` followed by a payment `pay` that is one consecutive family in the stock's order. -/
theorem frag_of_decomp_pay2_b (hc : BridgeCtx C_w j₀ V inp r st ext steps recut) (a : Fin 2)
    (hshrink : ∀ t ∈ steps a, (inp.G.numEdges : ℝ) - (t.input.G.numEdges : ℝ) ≤
      GlobalComplexity.budgetA K (GlobalComplexity.levelsH K))
    (hco : ∀ x y, inp.reader x = inp.reader y →
      (st.layout a).child.reader x = (st.layout a).child.reader y)
    {β : Type*} [DecidableEq β] (blk : Fin k → β)
    (hstepFrag : ∀ t ∈ steps a, DenseOutFrag2 K (inp.j + 1) t.input.G t.input.reader
      (refineBlk inp.G (st.layout a).child.reader blk) t.out)
    (hpost : RecutPost V (st.layout a).child.G (st.layout a).child.reader blk
      (listGrants (steps a)) (recut a))
    (hB : (Finset.univ.image blk).card ≤ Bmax K) (hcg : ContigBlk (blk ∘ (stockOrder k).symm))
    (hk : 1 ≤ k) {Ts : CakeSlot} {Fs : Fin k → CakeSlot}
    (hFs : IsConsecutiveShellPartition hk Ts fun i => Fs (shellTitle r.lay.d i))
    (Eh : Finset (Fin k)) (hEh : Eh.card ≤ 2) (X : Fin k → List CakeSlot)
    (hX : ∑ l, (X l).length ≤ 1500 * GlobalComplexity.stockM K inp.j + 400)
    {pay : Fin k → List CakeSlot}
    (hrunsP : blockRuns blk pay ≤ 2 * (Finset.univ.image blk).card)
    (hpaylen : ∀ l, (pay l).length ≤ 4)
    {g : Fin k → List CakeSlot} (hpw : GrantsPW fun l => g l ++ pay l)
    (hg : ∀ l, (g l).Perm (famOf r.lay Fs Eh l ++ X l ++ recut a l)) :
    DenseGrantsFrag2 K inp.j inp.G inp.reader blk fun l => g l ++ pay l := by
  have hinp := hc.inp_valid
  have hdense := hc.dense
  have hr := hc.ready
  have hrec := hc.record a
  obtain ⟨s, rest, hsteps, -⟩ := hrec.head
  have hst := hc.st_valid
  set pl : Fin k → List CakeSlot := fun l => famOf r.lay Fs Eh l ++ X l with hpl
  have hperm : ∀ l, (g l ++ pay l).Perm (pl l ++ (recut a l ++ pay l)) := by
    intro l
    refine ((hg l).append_right _).trans ?_
    simp only [hpl, List.append_assoc]
    exact List.Perm.refl _
  have hpw' : GrantsPW fun l => pl l ++ (recut a l ++ pay l) := hpw.perm hperm
  have hpwpl : GrantsPW pl := hpw'.split.1
  have hpwpp : GrantsPW fun l => pl l ++ pay l :=
    OracleDenseF1Complete.grantsPW_drop_mid (A := pl) (B := recut a) (C := pay) hpw'
  obtain ⟨hpwpl', hpwpay, hdpp⟩ := hpwpp.split
  obtain ⟨hruns, hlen⟩ := OracleDenseF5Recut.shapeRuns (blk := blk) hk hr.lay_ok.toV2 hr.P_k hr.pos_eq
    (hr.base_raw hk) hFs hcg Eh X (g := pl) (fun l => List.Perm.refl _) hpwpl
  have hrunsU : blockRuns blk (fun l => pl l ++ pay l) ≤ blockRuns blk pl + blockRuns blk pay :=
    blockRuns_le_of_union blk (fun l => TK.slotListSet_append _ _) hpwpl' hpwpay hdpp
  have hm := hr.P_m
  have hX' : ownX K inp.j = 2000 * GlobalComplexity.stockM K inp.j + 500 := by
    unfold ownX; rw [min_eq_left hdense]
  rw [hsteps] at hrec hshrink hstepFrag hpost
  have hfrag := denseGrantsFrag2_of_layout hinp hdense (hst.child_valid a) (hst.child_j a)
    (hst.child_frame a).2.2.2 hco hrec hshrink blk hstepFrag hpost pl pay hpw'
    (fun l => (X l).length) (fun l => by
      have h1 := hlen l
      have h2 := hpaylen l
      unfold P0; omega)
    (by rw [hX']; omega)
    (by
      unfold ownRuns
      rw [hX', ← hm]
      have hB3 : 5 * (Finset.univ.image blk).card ≤ 16 * (Bmax K + 1) := by
        have := Nat.mul_le_mul_left 5 hB
        generalize Bmax K = Bm at this ⊢
        omega
      rw [hm] at hruns
      generalize Bmax K = Bm at hB3 ⊢
      omega)
  exact OracleDenseF5Recut.frag2_perm hfrag hperm

end

section
open LeanCubic.UpperBound.OracleDenseFinePayExits
open LeanCubic.UpperBound
open LeanCubic.UpperBound.TrialToolkit
open LeanCubic.UpperBound.OracleDenseTypes
open LeanCubic.UpperBound.OracleDenseAuditF5
open LeanCubic.UpperBound.OracleDenseAuditG3
open LeanCubic.UpperBound.OracleDenseG3Restore
open LeanCubic.UpperBound.OracleDenseG3F5Bridge
open LeanCubic.UpperBound.OracleDenseH1Recut
open LeanCubic.UpperBound.OracleDenseBlockPrelim
open LeanCubic.UpperBound.OracleDenseF1Transfer
open LeanCubic.UpperBound.OracleDenseF1Complete
open LeanCubic.UpperBound.OracleDensePrelimV2
open LeanCubic.UpperBound.OracleDenseHandOff
open LeanCubic.UpperBound.OracleDenseF5Probe
open LeanCubic.UpperBound.OracleDenseF5ProbeBridge
open LeanCubic.UpperBound.OracleDenseF5Recut (spI spareHost mkF5Data shellByPos recHeld recMatch
  recHeld_of recMatch_of retBase homeB F5DoneShape F5Extra F5FragOK SmallEData)
open LeanCubic.UpperBound.OracleDenseC2Prelim (atom wI tI wO tO depot₀ AIdx c2Bank)
open Set MeasureTheory
open scoped BigOperators
open LeanCubic.UpperBound.OracleDenseF5Recut (famOf Xret)

variable {n K k : ℕ} {C_w : ℝ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k}
  {j₀ : ℕ} {r : PrelimV2Ready n K k} {st : DensePrelimState n K k} {ext : DenseAuditExtData n K k}
  {steps : Fin 2 → List (ChildStep n K k)} {recut : Fin 2 → Fin k → List CakeSlot}
  {β : Type*} [DecidableEq β] {blk : Fin k → β}


-- [OracleDenseFinePayExits 1018]
/-- **The grants of the account on the pool, with a payment from two disjoint slots in the stock's
order, satisfy the extended invariant.** -/
theorem frag_poolGrants_pay2 (hh : RunHyp C_w j₀ V inp blk r st ext steps recut) {hk : 1 ≤ k}
    {dst : Fin 2}
    {hP : IsConsecutiveShellPartition hk (atom r.lay.S (.sp (tI dst))) (shellByPos inp r.st dst)}
    {sR sS c0 dem : Fin k → ℝ} {G' : Fin k → CakeSlot} {xR : ℝ}
    (hpart : IsConsecutiveShellPartition (mkF5Data inp r hk dst steps recut hP sR sS c0 dem).hk
      (mkF5Data inp r hk dst steps recut hP sR sS c0 dem).shell G')
    {pay : Fin k → List CakeSlot}
    (hrunsP : blockRuns blk pay ≤ 2 * (Finset.univ.image blk).card)
    (hpaylen : ∀ l, (pay l).length ≤ 4)
    (hpw : GrantsPW fun l =>
      poolGrants (mkF5Data inp r hk dst steps recut hP sR sS c0 dem) G' xR l ++ pay l) :
    DenseGrantsFrag2 K inp.j inp.G inp.reader blk fun l =>
      poolGrants (mkF5Data inp r hk dst steps recut hP sR sS c0 dem) G' xR l ++ pay l := by
  classical
  have hc := hh.ctx
  have hinp := hh.inp_valid
  have hr := hh.ready
  have hdense := hh.dense
  set d := mkF5Data inp r hk dst steps recut hP sR sS c0 dem with hd_def
  set Fs : Fin k → CakeSlot := fun t => G' ((shellTitle (depot₀ inp)).symm t) with hFs_def
  set suf := r.st.anchorHost.suffixAt xR
  have hX := sum_Xret_le hr dst Fs suf
  have hlenR : (d.E.map TK.WeightedSlot.slot).length ≤ divSlotCap K (inp.j + 1) + 3 := by
    rw [List.length_map]; exact hh.ctx.recHeld_len hh.children.Elen dst
  have hcap : divSlotCap K (inp.j + 1) ≤ GlobalComplexity.stockM K inp.j :=
    OracleDenseHandOff.divSlotCap_succ_le_stockM hinp.K_cutoff hdense
  have hm := hr.P_m
  refine frag_of_decomp_pay2_b (Fs := Fs) hc dst (hh.children.shrink dst) (hh.co dst) blk
    (hh.children.frag dst) (hh.recut_ok dst).2.2 hh.blocks hh.contig hk
    (rebal_part hr hpart) ∅ (by simp)
    (fun l => Xret inp r dst Fs suf l ++
      (if l = depot₀ inp then (d.E.map TK.WeightedSlot.slot) else [])) ?_ hrunsP hpaylen hpw
    (fun l => ?_)
  · rw [Finset.sum_congr rfl fun l _ => List.length_append, Finset.sum_add_distrib]
    have e : ∑ l : Fin k, (if l = depot₀ inp then (d.E.map TK.WeightedSlot.slot) else []).length =
        (d.E.map TK.WeightedSlot.slot).length := by
      rw [Finset.sum_eq_single (depot₀ inp)]
      · simp
      · intro l _ hl; simp [hl]
      · simp
    rw [e]
    omega
  · have h := rebGrants_perm (steps := steps) (recut := recut) (hP := hP)
      (sR := sR) (sS := sS) (c0 := c0) (dem := dem) hinp hr G' xR l
    unfold poolGrants
    rw [OracleDenseF5Recut.mkF5Data_depot hk]
    refine (h.append_right _).trans ?_
    simp only [List.append_assoc]
    exact List.Perm.append_left _ (List.Perm.append_left _ List.perm_append_comm)

end

section
open LeanCubic.UpperBound.OracleDenseFinePayExits
open LeanCubic.UpperBound
open LeanCubic.UpperBound.TrialToolkit
open LeanCubic.UpperBound.OracleDenseTypes
open LeanCubic.UpperBound.OracleDenseAuditF5
open LeanCubic.UpperBound.OracleDenseAuditG3
open LeanCubic.UpperBound.OracleDenseG3Restore
open LeanCubic.UpperBound.OracleDenseG3F5Bridge
open LeanCubic.UpperBound.OracleDenseH1Recut
open LeanCubic.UpperBound.OracleDenseBlockPrelim
open LeanCubic.UpperBound.OracleDenseF1Transfer
open LeanCubic.UpperBound.OracleDenseF1Complete
open LeanCubic.UpperBound.OracleDensePrelimV2
open LeanCubic.UpperBound.OracleDenseHandOff
open LeanCubic.UpperBound.OracleDenseF5Probe
open LeanCubic.UpperBound.OracleDenseF5ProbeBridge
open LeanCubic.UpperBound.OracleDenseF5Recut (spI spareHost mkF5Data shellByPos recHeld recMatch
  recHeld_of recMatch_of retBase homeB F5DoneShape F5Extra F5FragOK SmallEData)
open LeanCubic.UpperBound.OracleDenseC2Prelim (atom wI tI wO tO depot₀ AIdx c2Bank)
open Set MeasureTheory
open scoped BigOperators
open Classical
open LeanCubic.UpperBound.OracleDenseF5Recut (famOf Xret ex5)

variable {n K k : ℕ} {C_w : ℝ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k}
  {j₀ : ℕ} {r : PrelimV2Ready n K k} {st : DensePrelimState n K k} {ext : DenseAuditExtData n K k}
  {steps : Fin 2 → List (ChildStep n K k)} {recut : Fin 2 → Fin k → List CakeSlot}
  {β : Type*} [DecidableEq β] {blk : Fin k → β}


-- [OracleDenseFinePayExits 2228]
/-- The further pieces of the account on the pool. -/
noncomputable def XaOf (inp : EnclosedLevelInput n K k) (r : PrelimV2Ready n K k) (dst : Fin 2)
    (Fs : Fin k → CakeSlot) (suf : CakeSlot) (d : F5Data k) (l : Fin k) : List CakeSlot :=
  Xret inp r dst Fs suf l ++ (if l = depot₀ inp then (d.E.map TK.WeightedSlot.slot) else [])

-- [OracleDenseFinePayExits 2237]
/-- **What the exchange moves out of a title is in its grants, beside its family.** -/
lemma famOf_out_le (hr : r.ValidOP j₀ V inp) (dst : Fin 2) (Fs : Fin k → CakeSlot) (suf : CakeSlot)
    (d : F5Data k) (Eh : Finset (Fin k)) {i₁ i₂ : Fin 8} (hi : i₁ ≠ i₂) (h₁ : HostIdx dst i₁)
    (h₂ : HostIdx dst i₂) (t : Fin k) :
    (famOf r.lay Fs Eh t : Multiset CakeSlot) +
        (if t ∈ Eh then {atom r.lay.S (.home t 0)} else 0) +
        (if t = depot₀ inp then ↑[atom r.lay.S (.sp i₁), atom r.lay.S (.sp i₂)] else 0) ≤
      (famOf r.lay Fs ∅ t : Multiset CakeSlot) +
        (XaOf inp r dst Fs suf d t : Multiset CakeSlot) := by
  have hd : r.lay.d = depot₀ inp := hr.lay_d
  -- the family without the exceptions
  have E1 : (famOf r.lay Fs ∅ t : Multiset CakeSlot) = (famOf r.lay Fs Eh t : Multiset CakeSlot) +
      (if UnpromT r.lay.S t ∧ t ∈ Eh then
        (([atom r.lay.S (.home t 0), atom r.lay.S (.home t 1)] : List CakeSlot) : Multiset CakeSlot)
        else 0) := by
    unfold famOf
    by_cases hu : UnpromT r.lay.S t <;> by_cases he : t ∈ Eh <;>
      simp [hu, he, Finset.notMem_empty]
  -- the further pieces contain the broken home pair and the depot's specials
  obtain ⟨Rst, E2⟩ : ∃ Rst : Multiset CakeSlot, (XaOf inp r dst Fs suf d t : Multiset CakeSlot) =
      (if UnpromT r.lay.S t then 0 else
        (([atom r.lay.S (.home t 0), atom r.lay.S (.home t 1)] : List CakeSlot) :
          Multiset CakeSlot)) +
        (if t = depot₀ inp then
          (((ex5 r.lay.S.numForeground dst).map (atom r.lay.S) : List CakeSlot) : Multiset CakeSlot)
          else 0) + Rst := by
    refine ⟨(((if t = depot₀ inp then [Fs t, suf] else []) : List CakeSlot) : Multiset CakeSlot) +
      (((armsAt r.lay t).map (atom r.lay.S) : List CakeSlot) : Multiset CakeSlot) +
      (((if t = depot₀ inp then r.lay.depT.map Prod.fst else []) : List CakeSlot) :
        Multiset CakeSlot) +
      (((if t = depot₀ inp then (d.E.map TK.WeightedSlot.slot) else []) : List CakeSlot) :
        Multiset CakeSlot) + ((pubOf r t : List CakeSlot) : Multiset CakeSlot), ?_⟩
    unfold XaOf Xret
    by_cases ht : t = depot₀ inp
    · subst ht
      by_cases hu : UnpromT r.lay.S (depot₀ inp) <;>
        simp only [hu, ↓reduceIte, ← Multiset.coe_add, Multiset.coe_nil, zero_add] <;>
        abel
    · by_cases hu : UnpromT r.lay.S t <;>
        simp only [hu, ht, ↓reduceIte, ← Multiset.coe_add, Multiset.coe_nil, add_zero,
          zero_add]
  set S := r.lay.S
  set homes : List CakeSlot := [atom S (.home t 0), atom S (.home t 1)] with hhomes
  set ex5L : List CakeSlot := (ex5 S.numForeground dst).map (atom S) with hex5L
  -- the two hosts are among the depot's specials
  have hex : (↑[atom S (.sp i₁), atom S (.sp i₂)] : Multiset CakeSlot) ≤
      (ex5L : Multiset CakeSlot) := by
    have hsub : ([AIdx.sp i₁, AIdx.sp i₂] : List (AIdx k S.numForeground)).Subperm
        (ex5 S.numForeground dst) := by
      refine List.subperm_of_subset ?_ ?_
      · simp only [List.nodup_cons, List.mem_singleton, List.not_mem_nil, not_false_eq_true,
          List.nodup_nil, and_true, AIdx.sp.injEq]
        exact hi
      · intro x hx
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        unfold HostIdx at h₁ h₂
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h₁ h₂
        unfold ex5
        rcases hx with rfl | rfl
        · rcases h₁ with h | h | h | h | h <;> simp [h]
        · rcases h₂ with h | h | h | h | h <;> simp [h]
    have h1 := Multiset.map_le_map (f := atom S) (Multiset.coe_le.mpr hsub)
    simpa [hex5L] using h1
  rw [E1, E2]
  -- the home part and the host part
  have hH : (if t ∈ Eh then ({atom S (.home t 0)} : Multiset CakeSlot) else 0) ≤
      (if UnpromT S t ∧ t ∈ Eh then (homes : Multiset CakeSlot) else 0) +
        (if UnpromT S t then 0 else (homes : Multiset CakeSlot)) := by
    have hh0 : ({atom S (.home t 0)} : Multiset CakeSlot) ≤ (homes : Multiset CakeSlot) := by
      rw [Multiset.singleton_le]; simp [hhomes]
    by_cases he : t ∈ Eh <;> by_cases hu : UnpromT S t <;> simp [he, hu, hh0]
  have hD : (if t = depot₀ inp then (↑[atom S (.sp i₁), atom S (.sp i₂)] : Multiset CakeSlot)
      else 0) ≤ (if t = depot₀ inp then (ex5L : Multiset CakeSlot) else 0) := by
    split_ifs
    · exact hex
    · exact le_rfl
  calc (famOf r.lay Fs Eh t : Multiset CakeSlot) +
        (if t ∈ Eh then {atom S (.home t 0)} else 0) +
        (if t = depot₀ inp then ↑[atom S (.sp i₁), atom S (.sp i₂)] else 0)
      ≤ (famOf r.lay Fs Eh t : Multiset CakeSlot) +
        ((if UnpromT S t ∧ t ∈ Eh then (homes : Multiset CakeSlot) else 0) +
          (if UnpromT S t then 0 else (homes : Multiset CakeSlot))) +
        (if t = depot₀ inp then (ex5L : Multiset CakeSlot) else 0) :=
        add_le_add (add_le_add_right hH _) hD
    _ ≤ _ := by
        have : (famOf r.lay Fs Eh t : Multiset CakeSlot) +
            ((if UnpromT S t ∧ t ∈ Eh then (homes : Multiset CakeSlot) else 0) +
              (if UnpromT S t then 0 else (homes : Multiset CakeSlot))) +
            (if t = depot₀ inp then (ex5L : Multiset CakeSlot) else 0) + Rst =
            (famOf r.lay Fs Eh t : Multiset CakeSlot) +
              (if UnpromT S t ∧ t ∈ Eh then (homes : Multiset CakeSlot) else 0) +
              ((if UnpromT S t then 0 else (homes : Multiset CakeSlot)) +
                (if t = depot₀ inp then (ex5L : Multiset CakeSlot) else 0) + Rst) := by abel
        rw [← this]
        exact Multiset.le_add_right _ _

-- [OracleDenseFinePayExits 2470]
/-- The account on the pool decomposes into the family, the further pieces and the recut
grants. -/
lemma poolGrants_perm (hinp : inp.Valid j₀ V) (hr : r.ValidOP j₀ V inp) {hk : 1 ≤ k} {dst : Fin 2}
    {hP : IsConsecutiveShellPartition hk (atom r.lay.S (.sp (tI dst))) (shellByPos inp r.st dst)}
    {sR sS c0 dem : Fin k → ℝ} (G' : Fin k → CakeSlot) (xR : ℝ) (l : Fin k) :
    (poolGrants (mkF5Data inp r hk dst steps recut hP sR sS c0 dem) G' xR l).Perm
      (famOf r.lay (fun t => G' ((shellTitle (depot₀ inp)).symm t)) ∅ l ++
        XaOf inp r dst (fun t => G' ((shellTitle (depot₀ inp)).symm t))
          (r.st.anchorHost.suffixAt xR) (mkF5Data inp r hk dst steps recut hP sR sS c0 dem) l ++
        recut dst l) := by
  have h := rebGrants_perm (steps := steps) (recut := recut) (hP := hP)
    (sR := sR) (sS := sS) (c0 := c0) (dem := dem) hinp hr G' xR l
  unfold poolGrants XaOf
  rw [OracleDenseF5Recut.mkF5Data_depot hk]
  refine (h.append_right _).trans ?_
  simp only [List.append_assoc]
  exact List.Perm.append_left _ (List.Perm.append_left _ List.perm_append_comm)

-- [OracleDenseFinePayExits 2502]
/-- **The holdings of an exchange candidate, with a payment in the stock's order, satisfy the
extended invariant.** -/
theorem frag_exchHold2 (hh : RunHyp C_w j₀ V inp blk r st ext steps recut) {hk : 1 ≤ k}
    {dst : Fin 2}
    {hP : IsConsecutiveShellPartition hk (atom r.lay.S (.sp (tI dst))) (shellByPos inp r.st dst)}
    {sR sS c0 dem : Fin k → ℝ} {G' : Fin k → CakeSlot} {xR : ℝ}
    (hpart : IsConsecutiveShellPartition (mkF5Data inp r hk dst steps recut hP sR sS c0 dem).hk
      (mkF5Data inp r hk dst steps recut hP sR sS c0 dem).shell G')
    {i₁ i₂ : Fin 8} (hi : i₁ ≠ i₂) (h₁ : HostIdx dst i₁) (h₂ : HostIdx dst i₂) (X Y : CakeSlot)
    (Eh : Finset (Fin k)) (hEh : Eh.card ≤ 2) (own : Fin k ⊕ Fin 4 → Fin k)
    (hown : ∀ t, t ∉ Eh → own (.inl t) = t)
    {pay : Fin k → List CakeSlot}
    (hrunsP : blockRuns blk pay ≤ 2 * (Finset.univ.image blk).card)
    (hpaylen : ∀ l, (pay l).length ≤ 4)
    (hpw : GrantsPW fun l => OracleLastStep2.ownedHold
      (exBaseOf (poolGrants (mkF5Data inp r hk dst steps recut hP sR sS c0 dem) G' xR) (depot₀ inp)
        (fun t => atom r.lay.S (.home t 0)) (atom r.lay.S (.sp i₁)) (atom r.lay.S (.sp i₂)))
      (exHosts (poolGrants (mkF5Data inp r hk dst steps recut hP sR sS c0 dem) G' xR) (depot₀ inp)
        (fun t => atom r.lay.S (.home t 0)) (atom r.lay.S (.sp i₁)) (atom r.lay.S (.sp i₂))
        X Y).piece own l ++ pay l) :
    DenseGrantsFrag2 K inp.j inp.G inp.reader blk fun l => OracleLastStep2.ownedHold
      (exBaseOf (poolGrants (mkF5Data inp r hk dst steps recut hP sR sS c0 dem) G' xR) (depot₀ inp)
        (fun t => atom r.lay.S (.home t 0)) (atom r.lay.S (.sp i₁)) (atom r.lay.S (.sp i₂)))
      (exHosts (poolGrants (mkF5Data inp r hk dst steps recut hP sR sS c0 dem) G' xR) (depot₀ inp)
        (fun t => atom r.lay.S (.home t 0)) (atom r.lay.S (.sp i₁)) (atom r.lay.S (.sp i₂))
        X Y).piece own l ++ pay l := by
  have hinp := hh.inp_valid
  have hr := hh.ready
  have hdense := hh.dense
  set d := mkF5Data inp r hk dst steps recut hP sR sS c0 dem with hd_def
  set g := poolGrants d G' xR with hg_def
  set Fs : Fin k → CakeSlot := fun t => G' ((shellTitle (depot₀ inp)).symm t) with hFs_def
  set suf := r.st.anchorHost.suffixAt xR with hsuf
  set bk : Fin k → CakeSlot := fun t => atom r.lay.S (.home t 0) with hbk_def
  set H₁ := atom r.lay.S (.sp i₁)
  set H₂ := atom r.lay.S (.sp i₂)
  set hold := OracleLastStep2.ownedHold (exBaseOf g (depot₀ inp) bk H₁ H₂)
    (exHosts g (depot₀ inp) bk H₁ H₂ X Y).piece own with hhold
  have hdec : ∀ t, (g t : Multiset CakeSlot) = (famOf r.lay Fs ∅ t : Multiset CakeSlot) +
      (XaOf inp r dst Fs suf d t : Multiset CakeSlot) + (recut dst t : Multiset CakeSlot) := by
    intro t
    rw [Multiset.coe_eq_coe.mpr (poolGrants_perm (steps := steps) (recut := recut) (hP := hP)
      (sR := sR) (sS := sS) (c0 := c0) (dem := dem) hinp hr G' xR t)]
    simp only [← Multiset.coe_add]
    rfl
  -- the backups and the hosts are in the grants
  have hK0 : ∀ t, ({bk t} : Multiset CakeSlot) + (if t = depot₀ inp then ↑[H₁, H₂] else 0) ≤
      (g t : Multiset CakeSlot) := by
    intro t
    have h := famOf_out_le hr dst Fs suf d {t} hi h₁ h₂ t
    rw [ite_eq_left (Finset.mem_singleton_self t)] at h
    rw [hdec t]
    calc ({bk t} : Multiset CakeSlot) + (if t = depot₀ inp then ↑[H₁, H₂] else 0)
        ≤ (famOf r.lay Fs {t} t : Multiset CakeSlot) + {bk t} +
          (if t = depot₀ inp then ↑[H₁, H₂] else 0) := by
          rw [add_assoc]; exact Multiset.le_add_left _ _
      _ ≤ _ := h
      _ ≤ _ := Multiset.le_add_right _ _
  obtain ⟨hbk, hH₁, hH₂⟩ := exch_mem hK0
  -- the family and the recut grants stay in the holdings
  have hle : ∀ t, (famOf r.lay Fs Eh t : Multiset CakeSlot) + (recut dst t : Multiset CakeSlot) ≤
      (hold t : Multiset CakeSlot) := by
    intro t
    have h1 := famOf_out_le hr dst Fs suf d Eh hi h₁ h₂ t
    have h2 := grants_le_hold (X := X) (Y := Y) hbk hH₁ hH₂ Eh own hown t
    have h3 : (famOf r.lay Fs Eh t : Multiset CakeSlot) + (recut dst t : Multiset CakeSlot) +
        outOf Eh (depot₀ inp) bk H₁ H₂ t ≤ (hold t : Multiset CakeSlot) +
          outOf Eh (depot₀ inp) bk H₁ H₂ t := by
      calc (famOf r.lay Fs Eh t : Multiset CakeSlot) + (recut dst t : Multiset CakeSlot) +
            outOf Eh (depot₀ inp) bk H₁ H₂ t
          = ((famOf r.lay Fs Eh t : Multiset CakeSlot) + outOf Eh (depot₀ inp) bk H₁ H₂ t) +
            (recut dst t : Multiset CakeSlot) := by abel
        _ ≤ ((famOf r.lay Fs ∅ t : Multiset CakeSlot) +
              (XaOf inp r dst Fs suf d t : Multiset CakeSlot)) +
            (recut dst t : Multiset CakeSlot) := by
            refine add_le_add_left ?_ _
            unfold outOf; rw [← add_assoc]; exact h1
        _ = (g t : Multiset CakeSlot) := (hdec t).symm
        _ ≤ _ := h2
    exact (add_le_add_iff_right _).mp h3
  set X'' : Fin k → List CakeSlot := fun t => (((hold t : Multiset CakeSlot) -
    ((famOf r.lay Fs Eh t : Multiset CakeSlot) + (recut dst t : Multiset CakeSlot))).toList)
    with hX''
  have hperm : ∀ t, (hold t).Perm (famOf r.lay Fs Eh t ++ X'' t ++ recut dst t) :=
    fun t => OracleDenseF5Recut.perm_of_le (hle t)
  -- the count of further pieces
  have hXa := sum_Xret_le hr dst Fs suf
  have hlenR : (d.E.map TK.WeightedSlot.slot).length ≤ divSlotCap K (inp.j + 1) + 3 := by
    rw [List.length_map]; exact hh.ctx.recHeld_len hh.children.Elen dst
  have hcap : divSlotCap K (inp.j + 1) ≤ GlobalComplexity.stockM K inp.j :=
    OracleDenseHandOff.divSlotCap_succ_le_stockM hinp.K_cutoff hdense
  have hm := hr.P_m
  have hsXa : ∑ t, (XaOf inp r dst Fs suf d t).length ≤
      1027 * GlobalComplexity.stockM K inp.j + 35 := by
    unfold XaOf
    rw [Finset.sum_congr rfl fun l _ => List.length_append, Finset.sum_add_distrib]
    have e : ∑ l : Fin k, (if l = depot₀ inp then (d.E.map TK.WeightedSlot.slot) else []).length =
        (d.E.map TK.WeightedSlot.slot).length := by
      rw [Finset.sum_eq_single (depot₀ inp)]
      · simp
      · intro l _ hl; simp [hl]
      · simp
    rw [e, ← hm]
    rw [← hm] at hcap
    omega
  have hsg : ∑ t, (g t).length = ∑ t, (famOf r.lay Fs ∅ t).length +
      ∑ t, (XaOf inp r dst Fs suf d t).length + ∑ t, (recut dst t).length := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    have := (poolGrants_perm (steps := steps) (recut := recut) (hP := hP) (sR := sR) (sS := sS)
      (c0 := c0) (dem := dem) hinp hr G' xR t).length_eq
    simpa only [List.length_append] using this
  have hshold : ∑ t, (hold t).length + k + 2 = ∑ t, (g t).length + k + 6 := by
    rw [hhold, sum_length_ownedHold, sum_length_exPieces, ← sum_length_exBaseOf hbk hH₁ hH₂]
    ring
  have hsperm : ∑ t, (hold t).length = ∑ t, (famOf r.lay Fs Eh t).length +
      ∑ t, (X'' t).length + ∑ t, (recut dst t).length := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    have := (hperm t).length_eq
    simpa only [List.length_append] using this
  have hfam := sum_famOf_le r.lay Fs Eh
  have hX : ∑ l, (X'' l).length ≤ 1500 * GlobalComplexity.stockM K inp.j + 400 := by omega
  exact frag_of_decomp_pay2_b (Fs := Fs) hh.ctx dst (hh.children.shrink dst) (hh.co dst) blk
    (hh.children.frag dst) (hh.recut_ok dst).2.2 hh.blocks hh.contig hk
    (rebal_part hr hpart) Eh hEh X'' hX hrunsP hpaylen hpw hperm

end

section
open LeanCubic.UpperBound.OracleDenseFinePayExits
open LeanCubic.UpperBound
open LeanCubic.UpperBound.TrialToolkit
open LeanCubic.UpperBound.OracleDenseTypes
open LeanCubic.UpperBound.OracleDenseAuditF5
open LeanCubic.UpperBound.OracleDenseAuditG3
open LeanCubic.UpperBound.OracleDenseG3Restore
open LeanCubic.UpperBound.OracleDenseG3F5Bridge
open LeanCubic.UpperBound.OracleDenseH1Recut
open LeanCubic.UpperBound.OracleDenseBlockPrelim
open LeanCubic.UpperBound.OracleDenseF1Transfer
open LeanCubic.UpperBound.OracleDenseF1Complete
open LeanCubic.UpperBound.OracleDensePrelimV2
open LeanCubic.UpperBound.OracleDenseHandOff
open LeanCubic.UpperBound.OracleDenseF5Probe
open LeanCubic.UpperBound.OracleDenseF5ProbeBridge
open LeanCubic.UpperBound.OracleDenseF5Recut (spI spareHost mkF5Data shellByPos recHeld recMatch
  recHeld_of recMatch_of retBase homeB F5DoneShape F5Extra F5FragOK SmallEData)
open LeanCubic.UpperBound.OracleDenseC2Prelim (atom wI tI wO tO depot₀ AIdx c2Bank)
open Set MeasureTheory
open scoped BigOperators
open LeanCubic.UpperBound.OracleDenseF5Recut (famOf Xret)

variable {n K k : ℕ} {C_w : ℝ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k}
  {j₀ : ℕ} {r : PrelimV2Ready n K k} {st : DensePrelimState n K k} {ext : DenseAuditExtData n K k}
  {steps : Fin 2 → List (ChildStep n K k)} {recut : Fin 2 → Fin k → List CakeSlot}
  {β : Type*} [DecidableEq β] {blk : Fin k → β}


-- [OracleDenseFinePayExits 2854]
/-- **The grants of the account on the pool satisfy the extended invariant.** -/
theorem frag_poolGrants (hh : RunHyp C_w j₀ V inp blk r st ext steps recut) {hk : 1 ≤ k}
    {dst : Fin 2}
    {hP : IsConsecutiveShellPartition hk (atom r.lay.S (.sp (tI dst))) (shellByPos inp r.st dst)}
    {sR sS c0 dem : Fin k → ℝ} {G' : Fin k → CakeSlot} {xR : ℝ}
    (hpart : IsConsecutiveShellPartition (mkF5Data inp r hk dst steps recut hP sR sS c0 dem).hk
      (mkF5Data inp r hk dst steps recut hP sR sS c0 dem).shell G')
    (hpw : GrantsPW (poolGrants (mkF5Data inp r hk dst steps recut hP sR sS c0 dem) G' xR)) :
    DenseGrantsFrag2 K inp.j inp.G inp.reader blk
      (poolGrants (mkF5Data inp r hk dst steps recut hP sR sS c0 dem) G' xR) := by
  classical
  have hc := hh.ctx
  have hinp := hh.inp_valid
  have hr := hh.ready
  have hdense := hh.dense
  set d := mkF5Data inp r hk dst steps recut hP sR sS c0 dem with hd_def
  set Fs : Fin k → CakeSlot := fun t => G' ((shellTitle (depot₀ inp)).symm t) with hFs_def
  set suf := r.st.anchorHost.suffixAt xR
  have hX := sum_Xret_le hr dst Fs suf
  have hlenR : (d.E.map TK.WeightedSlot.slot).length ≤ divSlotCap K (inp.j + 1) + 3 := by
    rw [List.length_map]; exact hh.ctx.recHeld_len hh.children.Elen dst
  have hcap : divSlotCap K (inp.j + 1) ≤ GlobalComplexity.stockM K inp.j :=
    OracleDenseHandOff.divSlotCap_succ_le_stockM hinp.K_cutoff hdense
  have hm := hr.P_m
  refine frag_of_decomp_b (Fs := Fs) hc dst (hh.children.shrink dst) (hh.co dst) blk
    (hh.children.frag dst) (hh.recut_ok dst).2.2 hh.blocks hh.contig hk
    (rebal_part hr hpart) ∅ (by simp)
    (fun l => Xret inp r dst Fs suf l ++
      (if l = depot₀ inp then (d.E.map TK.WeightedSlot.slot) else [])) ?_ hpw (fun l => ?_)
  · rw [Finset.sum_congr rfl fun l _ => List.length_append, Finset.sum_add_distrib]
    have e : ∑ l : Fin k, (if l = depot₀ inp then (d.E.map TK.WeightedSlot.slot) else []).length =
        (d.E.map TK.WeightedSlot.slot).length := by
      rw [Finset.sum_eq_single (depot₀ inp)]
      · simp
      · intro l _ hl; simp [hl]
      · simp
    rw [e]
    omega
  · have h := rebGrants_perm (steps := steps) (recut := recut) (hP := hP)
      (sR := sR) (sS := sS) (c0 := c0) (dem := dem) hinp hr G' xR l
    unfold poolGrants
    rw [OracleDenseF5Recut.mkF5Data_depot hk]
    refine (h.append_right _).trans ?_
    simp only [List.append_assoc]
    exact List.Perm.append_left _ (List.Perm.append_left _ List.perm_append_comm)

end

section
open LeanCubic.UpperBound.OracleDenseFinePayExits
open LeanCubic.UpperBound
open LeanCubic.UpperBound.TrialToolkit
open LeanCubic.UpperBound.OracleDenseTypes
open LeanCubic.UpperBound.OracleDenseAuditF5
open LeanCubic.UpperBound.OracleDenseAuditG3
open LeanCubic.UpperBound.OracleDenseG3Restore
open LeanCubic.UpperBound.OracleDenseG3F5Bridge
open LeanCubic.UpperBound.OracleDenseH1Recut
open LeanCubic.UpperBound.OracleDenseBlockPrelim
open LeanCubic.UpperBound.OracleDenseF1Transfer
open LeanCubic.UpperBound.OracleDenseF1Complete
open LeanCubic.UpperBound.OracleDensePrelimV2
open LeanCubic.UpperBound.OracleDenseHandOff
open LeanCubic.UpperBound.OracleDenseF5Probe
open LeanCubic.UpperBound.OracleDenseF5ProbeBridge
open LeanCubic.UpperBound.OracleDenseF5Recut (spI spareHost mkF5Data shellByPos recHeld recMatch
  recHeld_of recMatch_of retBase homeB F5DoneShape F5Extra F5FragOK SmallEData)
open LeanCubic.UpperBound.OracleDenseC2Prelim (atom wI tI wO tO depot₀ AIdx c2Bank)
open Set MeasureTheory
open scoped BigOperators
open Classical

variable {n K k : ℕ} {C_w : ℝ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k}
  {j₀ : ℕ} {r : PrelimV2Ready n K k} {st : DensePrelimState n K k} {ext : DenseAuditExtData n K k}
  {steps : Fin 2 → List (ChildStep n K k)} {recut : Fin 2 → Fin k → List CakeSlot}
  {β : Type*} [DecidableEq β] {blk : Fin k → β}


-- [OracleDenseFinePayExits 3170]
/-- **What an exit of the fine runner may use** after close shares on a small held chart, for the
demand `dem` and the retained layout `dst`. -/
structure FCtx (C_w : ℝ) (j₀ : ℕ) (V : Fin n → CakeValuation) (inp : EnclosedLevelInput n K k)
    (r : PrelimV2Ready n K k) (st : DensePrelimState n K k) (ext : DenseAuditExtData n K k)
    (steps : Fin 2 → List (ChildStep n K k)) (recut : Fin 2 → Fin k → List CakeSlot)
    (dem : Fin k → ℝ) (dst : Fin 2) (D : SmallEData k) : Prop where
  ctx : BridgeCtx C_w j₀ V inp r st ext steps recut
  hyp : F5Hyp V inp D.d
  data : ∃ (hk : 1 ≤ k) (hP : IsConsecutiveShellPartition hk (atom r.lay.S (.sp (tI dst)))
      (shellByPos inp r.st dst)) (sR sS : Fin k → ℝ),
    D.d = mkF5Data inp r hk dst steps recut hP sR sS D.cV dem
  sem : F5Outcome.Sem C_w V inp (.sharesClose D.acct D.held D.C D.R)
  extra : F5Extra V inp D.d (.sharesClose D.acct D.held D.C D.R)
  reb : RebLeaf V inp D.d (.sharesClose D.acct D.held D.C D.R)
  cV_eq : ∀ a, D.cV a = inp.mval V a (optSet D.C)
  RV_eq : ∀ a, D.RV a = inp.mval V a D.R.toSet
  smallE : ∀ i, TK.wslotEffVal (V (inp.reader i)) D.d.E ≤ ypow k 996 * D.acct.effVal V inp i

-- [OracleDenseFinePayExits 3240]
/-- **Section F.5 on the marks, with the funding test.** -/
theorem afterMarksF_spec (hCw : OracleDenseF5Recut.C_w_f5_recut ≤ C_w)
    (hh : RunHyp C_w j₀ V inp blk r st ext steps recut) {cb : FineCb n K k}
    (hauxle : ∀ i, KtaxF k * cb.aux_p i ≤ Fm k * inp.mval V i inp.W_slot.toSet / (200 * k))
    {res : RecutProbeRes k} (hres : res.Valid V inp st ext (spareHost r) steps recut) (hk : 1 ≤ k)
    {Dt : Fin k → ℝ} (hD : ∀ i, res.D_tr i ≤ Dt i) (hDt0 : ∀ i, 0 ≤ Dt i)
    (hDtfit : ∀ i, KtaxF k * Dt i ≤ Fm k * inp.mval V i inp.W_slot.toSet / (200 * k))
    {marks : Fin k → ℝ}
    (hm : ∀ a, MarkOKD V inp r.st.anchorHost (KtaxF k) (demOf st Dt cb.aux_p) a (marks a))
    (dst : Fin 2) (u : Fin k)
    (hu : marks u = marks (topOf hk (demOf st Dt cb.aux_p) marks))
    (hupos : (∃ a, 0 < demOf st Dt cb.aux_p a) → 0 < demOf st Dt cb.aux_p u)
    (sig : Option (ExtraWit k × (Fin k → ℝ)))
    (hcal : ∀ D, FCtx C_w j₀ V inp r st ext steps recut (demOf st Dt cb.aux_p) dst D →
      (∀ a, KtaxF k * demOf st Dt cb.aux_p a < ypow k 83 * D.cV a) →
      D.RV u < 1 / 4 * D.acct.effVal V inp u → ExitOK C_w V inp blk (4 / 64) (cb.runCal D))
    (haux : sig = none → ∀ D, FCtx C_w j₀ V inp r st ext steps recut (demOf st Dt cb.aux_p) dst D →
      Funded (demOf st Dt cb.aux_p) u D → cb.aux_p u = demOf st Dt cb.aux_p u →
      ExitOK C_w V inp blk (4 / 64) (cb.runAux D u))
    (hfit : sig = none → ∀ D, FCtx C_w j₀ V inp r st ext steps recut (demOf st Dt cb.aux_p) dst D →
      Funded (demOf st Dt cb.aux_p) u D → cb.aux_p u ≠ demOf st Dt cb.aux_p u →
      ExitOK C_w V inp blk (4 / 64) (fitExit inp D))
    (hexch : ∀ w zR, sig = some (w, zR) →
      ∀ D, FCtx C_w j₀ V inp r st ext steps recut (demOf st Dt cb.aux_p) dst D →
      Funded (demOf st Dt cb.aux_p) u D → ExitOK C_w V inp blk (4 / 64) (exchExit inp r D u w zR))
    (x : ℕ) (hx : x ≤ 4 * k) :
    SpecDep V (fun out q => ((x + q : ℕ) : ℝ) ≤ (10 / 64 : ℝ) * levelWorkBudget C_w K inp.j ∧
      AuditPost C_w V inp blk out)
      (afterMarksF inp r steps recut cb (demOf st Dt cb.aux_p) hk marks dst u sig) := by
  have hc := hh.ctx
  have hinp := hh.inp_valid
  have hr := hh.ready
  have hdense := hh.dense
  have hCw0 : 0 ≤ C_w := hh.hCw
  set dem := demOf st Dt cb.aux_p with hdem_def
  have hP := shellByPos_part hr hk dst
  unfold afterMarksF
  rw [dite_eq_left_of_eq_true (eq_true hP)]
  have hElen := hh.children.Elen
  have hH₁ := hc.recHeld_len hElen dst
  have hH₂ := hc.recHeld_len hElen dst.rev
  refine (SpecDep.of_spec (readRestore_spec V inp ((recHeld (steps dst)).map TK.WeightedSlot.slot)
    (layReserve r.st dst) (fun _ => []) (P := 0) (fun _ => le_refl _))).bind
    fun oR m₁ ⟨hoR, hm₁⟩ => ?_
  refine (SpecDep.of_spec (readRestore_spec V inp
    ((recHeld (steps dst.rev)).map TK.WeightedSlot.slot) (layReserve r.st dst.rev) (fun _ => [])
    (P := 0) (fun _ => le_refl _))).bind fun oS m₂ ⟨hoS, hm₂⟩ => ?_
  set sR := obsEV inp (recHeld (steps dst)) oR with hsR_def
  set sS := obsEV inp (recHeld (steps dst.rev)) oS with hsS_def
  set c0 : Fin k → ℝ := fun a => oR.fC (inp.reader a) with hc0_def
  have hsR : ∀ a, sR a = TK.wslotEffVal (V (inp.reader a)) (recHeld (steps dst)) :=
    fun a => obsEV_eq hoR a
  have hsS : ∀ a, sS a = TK.wslotEffVal (V (inp.reader a)) (recHeld (steps dst.rev)) :=
    fun a => obsEV_eq hoS a
  have hc0 : ∀ a, c0 a = inp.mval V a (optSet (layReserve r.st dst)) := fun a => hoR.2.1 a
  set d := dataP inp r hk dst steps recut hP oR oS dem with hd_def
  have hF : F5Hyp V inp d := mkF5Data_hyp_probe hc ((ProbeShort.of_probe hk hres).mono hD) hDt0
    hDtfit hauxle hk dst hP hsR hsS hc0
  have hmd : ∀ a, MarkOK V inp d a (marks a) := fun a => (markOK_iff V inp d a _).mpr (hm a)
  have htop : anchorTop d marks = topOf hk dem marks := rfl
  refine (SpecDep.of_spec (OracleDenseNarrowPay.spec_and (f5Rest_spec C_w hCw0 hF hinp hdense hmd)
    (f5Rest_reb hF hinp hmd))).bind fun o m₃ ⟨⟨⟨⟨hosem, hoext⟩, hleaf⟩, hrebl⟩, hm₃⟩ => ?_
  rw [htop] at hleaf
  have hcost : ∀ m₄ m₅ : ℕ, m₄ ≤ k → (m₅ : ℝ) ≤ (4 / 64 : ℝ) * levelWorkBudget C_w K inp.j →
      ((x + (m₁ + (m₂ + (m₃ + (m₄ + m₅)))) : ℕ) : ℝ) ≤
        (10 / 64 : ℝ) * levelWorkBudget C_w K inp.j := by
    intro m₄ m₅ h4 h5
    have h := fine_cost_le hCw hinp hdense (m₃ := x + m₃)
      (by simpa using hH₁) (by simpa using hH₂) hm₁ hm₂ (by omega) h4 h5
    have e : x + (m₁ + (m₂ + (m₃ + (m₄ + m₅)))) = m₁ + (m₂ + ((x + m₃) + (m₄ + m₅))) := by omega
    rw [e]; exact h
  have hB0 : 0 ≤ levelWorkBudget C_w K inp.j := levelWorkBudget_nonneg hCw0 K inp.j
  have hlenC : ∀ a, (layReserve r.st a).toList.length ≤ 1 := by
    intro a; cases layReserve r.st a <;> simp
  cases o with
  | done out =>
      dsimp only
      refine .pure ⟨?_, hosem, hh.fragOK dst hk hP sR sS c0 _ out hoext hosem,
        fun acct kind hout => ?_⟩
      · have := hcost 0 0 (Nat.zero_le _) (by simp; positivity)
        simpa using this
      · have h := OracleDenseF5Recut.doneShape_Elen hoext hH₁ hH₂ (hlenC dst) (hlenC dst.rev)
          acct kind hout
        exact h.trans (OracleDenseF5Recut.divSlotCap_add_six hdense)
  | smallCrops acct held crops =>
      exact (smallCrops_false_probe hc hres hD hk dst hP hoext).elim
  | sharesClose acct held C R =>
      dsimp only
      unfold smallEF
      refine (SpecDep.of_spec (readSlot_spec V inp R)).bind fun fR m₄ ⟨hfR, hm₄⟩ => ?_
      have hext := hoext
      obtain ⟨G', xR, hpart, hacct, hheld, hC, hRR, hRdem⟩ := hoext
      have hRtop : R = d.anchor (marks (topOf hk dem marks)) := hleaf acct held C R rfl
      have hU : ∀ i, acct.effVal V inp i = d.sRec i + c0 i + fR (inp.reader i) := by
        intro i
        rw [hacct, d.effVal_retAcct G' xR 0 0 0 i, hF.sRec i, hfR i, hRR, hc0 i]
        rfl
      have hpos := hosem.2.2.1
      have hshare := hosem.2.2.2
      have hcV : ∀ a, c0 a = inp.mval V a (optSet C) := by
        intro a; rw [hc0 a, hC]; rfl
      have hctx : ∀ (hsmall : ∀ i, TK.wslotEffVal (V (inp.reader i)) d.E ≤
          ypow k 996 * acct.effVal V inp i),
          FCtx C_w j₀ V inp r st ext steps recut dem dst
            (mkSE d acct held C R c0 fun a => fR (inp.reader a)) := fun hsmall =>
        { ctx := hc
          hyp := hF
          data := ⟨hk, hP, sR, sS, rfl⟩
          sem := hosem
          extra := hext
          reb := hrebl
          cV_eq := hcV
          RV_eq := hfR
          smallE := hsmall }
      by_cases hsig : ∃ i, ypow k 996 * (d.sRec i + c0 i + fR (inp.reader i)) < d.sRec i
      · exfalso
        obtain ⟨i, hi⟩ := hsig
        refine sharesClose_sig_false_probe hc hres hD hk dst hP (le_refl _)
          (ypow_le_one hk 996) hosem hext ⟨i, ?_⟩
        show ypow k 996 * acct.effVal V inp i < TK.wslotEffVal (V (inp.reader i)) d.E
        rw [hU i, ← hF.sRec i]
        exact hi
      rw [ite_eq_right hsig]
      push Not at hsig
      by_cases hfd : 0 < dem u ∧ ypow k 85 * c0 u ≤ fR (inp.reader u)
      swap
      · -- the calibrated exit
        rw [ite_eq_left hfd]
        have hunf := hfd
        have hsmall : ∀ i, TK.wslotEffVal (V (inp.reader i)) d.E ≤
            ypow k 996 * acct.effVal V inp i := by
          intro i; rw [hU i, ← hF.sRec i]; exact hsig i
        have hs0 : ∀ a, 0 ≤ d.sRec a := fun a => by
          rw [hF.sRec a]; exact held_effVal_nonneg hF.held hk _
        have hR0 : ∀ a, 0 ≤ fR (inp.reader a) := fun a => by rw [hfR a]; exact mval_nonneg a _
        have hc00 : ∀ a, 0 ≤ c0 a := fun a => by rw [hcV a]; exact mval_nonneg a _
        have he8 : ypow k 996 ≤ 1 / 8 := (ypow_small hk (by norm_num)).trans (by norm_num)
        have hRu : fR (inp.reader u) < ypow k 85 * c0 u := by
          by_cases hdu : 0 < dem u
          · by_contra hge
            push Not at hge
            exact hunf ⟨hdu, hge⟩
          · have hnone : ¬ ∃ a, 0 < dem a := fun h => hdu (hupos h)
            obtain ⟨-, -, hzero⟩ := anchor_facts hF hmd
            have hx := hzero hnone
            rw [htop] at hx
            have hR0u : fR (inp.reader u) = 0 := by
              rw [hfR u, hRtop, hx]; exact mval_anchor_left d u
            have hUu := hpos u
            rw [hU u, hR0u] at hUu
            have hsu := hsig u
            rw [hR0u] at hsu
            have hcu : 0 < c0 u := by nlinarith [hs0 u]
            rw [hR0u]
            exact mul_pos (ypow_pos hk 85) hcu
        obtain ⟨hall, hquarter⟩ := unfunded_rows (e := ypow k 996) (g := gGap k) (t := ypow k 85)
          (s := d.sRec) (c := c0) (R := fun a => fR (inp.reader a))
          (U := fun a => acct.effVal V inp a) he8 (le_of_lt (by unfold gGap; exact ypow_pos hk _))
          (gGap_le_tF hk) (ypow_pos hk 85).le (ypow_small hk (by norm_num)) hU hpos hs0 hR0
          (fun a => by rw [hU a]; exact hsig a)
          (fun a b => by rw [hcV a, hcV b]; exact (hshare a b).2.1)
          (fun a b => by rw [hfR a, hfR b]; exact (hshare a b).2.2) hRu
        have hdem : ∀ a, KtaxF k * dem a < ypow k 83 * c0 a := by
          intro a
          have h1 : KtaxF k * dem a ≤ fR (inp.reader a) := by rw [hfR a]; exact hRdem a
          have h2 := hall a
          have h3 : 6 * ypow k 85 * c0 a ≤ ypow k 83 * c0 a :=
            mul_le_mul_of_nonneg_right (six_tF_le hk) (hc00 a)
          linarith
        exact (hcal _ (hctx hsmall) hdem hquarter).mono fun out m₅ ⟨h5, hpost⟩ =>
          ⟨hcost m₄ m₅ hm₄ h5, hpost⟩
      · rw [ite_eq_right (not_not.mpr hfd)]
        have hsmall : ∀ i, TK.wslotEffVal (V (inp.reader i)) d.E ≤
            ypow k 996 * acct.effVal V inp i := by
          intro i; rw [hU i, ← hF.sRec i]; exact hsig i
        obtain ⟨hdu, hRc⟩ := hfd
        have hRu : fR (inp.reader u) = KtaxF k * dem u := by
          obtain ⟨h1, -, h3⟩ := (hmd u).1 hdu
          rw [hfR u, hRtop, ← hu]
          exact prefix_val _ d.anchorHost h1 h3 (hF.demand_host u)
        have hfund : Funded dem u (mkSE d acct held C R c0 fun a => fR (inp.reader a)) :=
          ⟨hdu, hRu, hRc⟩
        cases sig with
        | none =>
            dsimp only
            by_cases hA : cb.aux_p u = dem u
            · rw [ite_eq_left hA]
              exact (haux rfl _ (hctx hsmall) hfund hA).mono fun out m₅ ⟨h5, hpost⟩ =>
                ⟨hcost m₄ m₅ hm₄ h5, hpost⟩
            · rw [ite_eq_right hA]
              exact (hfit rfl _ (hctx hsmall) hfund hA).mono fun out m₅ ⟨h5, hpost⟩ =>
                ⟨hcost m₄ m₅ hm₄ h5, hpost⟩
        | some p =>
            obtain ⟨w, zR⟩ := p
            dsimp only
            exact (hexch w zR rfl _ (hctx hsmall) hfund).mono fun out m₅ ⟨h5, hpost⟩ =>
              ⟨hcost m₄ m₅ hm₄ h5, hpost⟩

-- [OracleDenseFinePayExits 3456]
/-- In the fine regime both layouts keep the reserve `C₀`. -/
lemma layReserve_fineV2 (hr : r.ValidOP j₀ V inp) (hfine : r.lay.S.kind = .fine) (a : Fin 2) :
    layReserve r.st a = some r.lay.S.C0 := by
  unfold layReserve
  rw [hr.reserve_eq a, ite_eq_right (by rw [hfine]; decide)]
  rfl

-- [OracleDenseFinePayExits 3481]
/-- **The pool of an exit of the fine runner.** -/
theorem FCtx.poolFacts {dem : Fin k → ℝ} {dst : Fin 2} {D : SmallEData k}
    (hF : FCtx C_w j₀ V inp r st ext steps recut dem dst D) (hfine : r.lay.S.kind = .fine) :
    PoolFacts V inp r.lay.S.C0 dem D := by
  have hc := hF.ctx
  have hinp := hc.inp_valid
  have hr := hc.ready
  have hk : 1 ≤ k := le_trans (by norm_num) hinp.two_le_k
  have hsem := hF.sem
  have hsmall := hF.smallE
  have hyp := hF.hyp
  have hcV := hF.cV_eq
  have hRV := hF.RV_eq
  obtain ⟨G', xR, hreb, hacct, hRR⟩ := hF.reb
  obtain ⟨G'', xR'', -, -, -, hC, -, hRdem⟩ := hF.extra
  obtain ⟨_hk, hP, sR, sS, hd⟩ := hF.data
  obtain ⟨d, acct, held, C, R, cV, RV⟩ := D
  dsimp only at hacct hRR hC hRdem hd hsem hsmall hyp hcV hRV hreb ⊢
  have hdC : d.C = some r.lay.S.C0 := by rw [hd]; exact layReserve_fineV2 hr hfine dst
  have hCC : C = some r.lay.S.C0 := hC.trans hdC
  subst hacct hRR hCC
  have hdem : d.demand = dem := by rw [hd]; rfl
  have hKt : d.Ktax = KtaxF k := by rw [hd]; rfl
  have hpoolEq : poolAcctOf ⟨d, d.retAcct inp.G G' xR 0 0 0, held, some r.lay.S.C0,
      d.anchor xR, cV, RV⟩ = poolAcct inp.G d G' xR := by
    unfold poolAcctOf poolAcct poolL poolOf
    rw [hdC]
    rfl
  have hU : ∀ a, (d.retAcct inp.G G' xR 0 0 0).effVal V inp a =
      TK.wslotEffVal (V (inp.reader a)) d.E + inp.mval V a (optSet d.C) +
        inp.mval V a (d.anchor xR).toSet := fun a => d.effVal_retAcct G' xR 0 0 0 a
  have hoptC : ∀ a, inp.mval V a (optSet d.C) = inp.mval V a r.lay.S.C0.toSet := by
    intro a; rw [hdC]; simp [optSet, TK.slotListSet_singleton]
  have hcV' : ∀ a, cV a = inp.mval V a (optSet d.C) := by
    intro a; rw [hcV a, hoptC a]; simp [optSet, TK.slotListSet_singleton]
  have hRdem' : ∀ a, d.Ktax * d.demand a ≤ inp.mval V a (d.anchor xR).toSet := hRdem
  have hcV0 : ∀ a, cV a = inp.mval V a r.lay.S.C0.toSet := by
    intro a; rw [hcV a]; simp [optSet, TK.slotListSet_singleton]
  have hpwE : ∀ a, ypow k 84 * inp.mval V a (TK.wslotSet d.E) ≤
      TK.wslotEffVal (V (inp.reader a)) d.E := by
    intro a
    have hpw : (d.E.map TK.WeightedSlot.slot).Pairwise fun S T => Disjoint S.toSet T.toSet := by
      have := hyp.cover.rest_pw
      unfold F5Data.retRest at this
      exact (pwDisj_append_iff.mp this).1
    exact held_effVal_ge hyp.held (V (inp.reader a)) hpw
  have hα := OracleDenseF5ProbeBridge.atol_ge hinp
  have hα1 : a_tol TK.A_trial k inp.j / k ≤ 1 := by
    have h := OracleDensePayPlan.a_tol_le hk inp.j
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have h0 := a_tol_nonneg hk TK.A_trial inp.j
    rw [div_le_one (by positivity)]
    nlinarith
  have hroom : ∀ a, a_tol TK.A_trial k inp.j / k / 2 * TK.wslotEffVal (V (inp.reader a)) d.E +
      24 * θf k * (inp.mval V a (optSet d.C) + inp.mval V a (d.anchor xR).toSet) +
      2 * inp.mval V a (TK.wslotSet d.E) ≤
      a_tol TK.A_trial k inp.j / k / 4 *
        (inp.mval V a (optSet d.C) + inp.mval V a (d.anchor xR).toSet) := fun a =>
    pool_room hk hα hα1 (held_effVal_nonneg hyp.held hk _) (mval_nonneg a _) (mval_nonneg a _)
      (hU a) (hsmall a) (hpwE a)
  have hvalid := poolAcct_valid hyp hreb hRdem' hroom
  have hcov := poolGrants_cover hyp hreb.part xR
  have hpoolOf : poolOf d xR = [r.lay.S.C0, d.anchor xR] := by
    unfold poolOf; rw [hdC]; rfl
  rw [hpoolOf] at hcov
  have hpw2 : PwDisj [r.lay.S.C0, d.anchor xR] := hcov.rest_pw
  have hval2 : ∀ a, inp.mval V a (TK.slotListSet [r.lay.S.C0, d.anchor xR]) =
      cV a + inp.mval V a (d.anchor xR).toSet := by
    intro a
    have hdj : Disjoint (TK.slotListSet [r.lay.S.C0]) (TK.slotListSet [d.anchor xR]) :=
      (pwDisj_append_iff (L₁ := [r.lay.S.C0]) (L₂ := [d.anchor xR])).mp hpw2 |>.2.2
    have e : TK.slotListSet [r.lay.S.C0, d.anchor xR] =
        TK.slotListSet ([r.lay.S.C0] ++ [d.anchor xR]) := rfl
    rw [e, mval_append a hdj, TK.slotListSet_singleton, TK.slotListSet_singleton, hcV0 a]
  have hpos : ∀ a, 0 < cV a + RV a := by
    intro a
    have h1 := hsem.2.2.1 a
    rw [hU a] at h1
    have h2 := hsmall a
    rw [hU a] at h2
    have h3 := held_effVal_nonneg hyp.held hk (V (inp.reader a))
    have he : ypow k 996 ≤ 1 / 8 := (ypow_small hk (by norm_num)).trans (by norm_num)
    rw [hcV' a, hRV a]
    nlinarith
  refine ⟨rfl, ?_, ?_, ?_, hpos, ?_, ?_, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hpoolEq]; exact hvalid
  · intro a
    rw [hpoolEq]
    have h := poolAcct_short hyp hreb hRdem' hroom a
    show _ ≤ 3 / 4 * (a_tol TK.A_trial k inp.j / k) * (cV a + RV a)
    rw [hcV' a, hRV a]
    exact h
  · intro a
    show inp.mval V a (TK.slotListSet [r.lay.S.C0, d.anchor xR]) = cV a + RV a
    rw [hval2 a, hRV a]
  · rw [hpoolEq]; exact hcov
  · rw [hpoolEq]; show plainEntries (poolOf d xR) 0 = _; rw [hpoolOf]
  · intro a
    show _ = cV a + RV a
    rw [hpoolEq, poolAcct_effVal G' xR a, hcV' a, hRV a]
  · intro a
    show _ = d.sRec a + cV a + RV a
    rw [hU a, ← hyp.sRec a, hcV' a, hRV a]
  · intro a
    show KtaxF k * dem a ≤ RV a
    rw [hRV a, ← hKt, ← hdem]; exact hRdem a
  · intro a; show 0 ≤ cV a; rw [hcV a]; exact mval_nonneg a _
  · intro a; show 0 ≤ RV a; rw [hRV a]; exact mval_nonneg a _

end

section
open LeanCubic.UpperBound.OracleDenseFinePayExits
open LeanCubic.UpperBound
open LeanCubic.UpperBound.TrialToolkit
open LeanCubic.UpperBound.OracleDenseTypes
open LeanCubic.UpperBound.OracleDenseAuditF5
open LeanCubic.UpperBound.OracleDenseAuditG3
open LeanCubic.UpperBound.OracleDenseG3Restore
open LeanCubic.UpperBound.OracleDenseG3F5Bridge
open LeanCubic.UpperBound.OracleDenseH1Recut
open LeanCubic.UpperBound.OracleDenseBlockPrelim
open LeanCubic.UpperBound.OracleDenseF1Transfer
open LeanCubic.UpperBound.OracleDenseF1Complete
open LeanCubic.UpperBound.OracleDensePrelimV2
open LeanCubic.UpperBound.OracleDenseHandOff
open LeanCubic.UpperBound.OracleDenseF5Probe
open LeanCubic.UpperBound.OracleDenseF5ProbeBridge
open LeanCubic.UpperBound.OracleDenseF5Recut (spI spareHost mkF5Data shellByPos recHeld recMatch
  recHeld_of recMatch_of retBase homeB F5DoneShape F5Extra F5FragOK SmallEData)
open LeanCubic.UpperBound.OracleDenseC2Prelim (atom wI tI wO tO depot₀ AIdx c2Bank)
open Set MeasureTheory
open scoped BigOperators
open Classical
open LeanCubic.UpperBound.OracleDenseProp334 (LPlan LCert gTable)

variable {n K k : ℕ} {C_w : ℝ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k}
  {j₀ : ℕ} {r : PrelimV2Ready n K k} {st : DensePrelimState n K k} {ext : DenseAuditExtData n K k}
  {steps : Fin 2 → List (ChildStep n K k)} {recut : Fin 2 → Fin k → List CakeSlot}
  {β : Type*} [DecidableEq β] {blk : Fin k → β}


-- [OracleDenseFinePayExits 3741]
/-- The grants of the account on an exit's pool, in the form of the frag lemmas. -/
lemma poolAcctOf_grants {dem : Fin k → ℝ} {dst : Fin 2} {D : SmallEData k}
    (hF : FCtx C_w j₀ V inp r st ext steps recut dem dst D) :
    ∃ (hk : 1 ≤ k) (hP : IsConsecutiveShellPartition hk (atom r.lay.S (.sp (tI dst)))
      (shellByPos inp r.st dst)) (sR sS : Fin k → ℝ) (G' : Fin k → CakeSlot) (xR : ℝ),
      IsConsecutiveShellPartition (mkF5Data inp r hk dst steps recut hP sR sS D.cV dem).hk
        (mkF5Data inp r hk dst steps recut hP sR sS D.cV dem).shell G' ∧
      (poolAcctOf D).grants =
        poolGrants (mkF5Data inp r hk dst steps recut hP sR sS D.cV dem) G' xR := by
  obtain ⟨G', xR, hreb, hacct, hRR⟩ := hF.reb
  obtain ⟨hk, hP, sR, sS, hd⟩ := hF.data
  refine ⟨hk, hP, sR, sS, G', xR, ?_, ?_⟩
  · rw [← hd]; exact hreb.part
  · rw [← hd]
    funext l
    show D.acct.grants l ++ _ = _
    rw [hacct]
    rfl

-- [OracleDenseFinePayExits 3761]
/-- **The private-price exit pays.** A funded compression error that is the class's fit error is
paid from the pool, with the guarantee of the audit, within `(4/64)` of the level budget. -/
theorem fitExit_spec (hCw : C_w_f5_probe ≤ C_w) (hh : RunHyp C_w j₀ V inp blk r st ext steps recut)
    (hfine : r.lay.S.kind = .fine) {dem : Fin k → ℝ} {dst : Fin 2} {u : Fin k} {D : SmallEData k}
    (hF : FCtx C_w j₀ V inp r st ext steps recut dem dst D) (hfund : Funded dem u D)
    (hfitb : dem u = (OracleDenseStockPrelim.fitC inp r.full.sv (inp.cls u)).b * r.full.sv u) :
    ExitOK C_w V inp blk (4 / 64) (fitExit inp D) := by
  have hinp := hh.inp_valid
  have hr := hh.ready
  have hdense := hh.dense
  have hCw0 : 0 ≤ C_w := hh.hCw
  have hk : 1 ≤ k := le_trans (by norm_num) hinp.two_le_k
  have hk0 : 0 < k := hk
  have PF := hF.poolFacts hfine
  unfold fitExit
  rw [dite_eq_left hk0]
  have hDC := PF.C_eq
  obtain ⟨hpw2, hset2, hcov2, hdisj2, hrun⟩ := runOther_facts (D := D) PF.cover
    (by rw [hF.cV_eq, hDC]; simp [optSet, TK.slotListSet_singleton]) (hF.RV_eq _) hk
  set ro := runOther inp D r.lay.S.C0 with hro_def
  have hbank : ∀ a, inp.mval V a (TK.slotListSet [ro.1, ro.2]) = D.cV a + D.RV a := by
    intro a; rw [hset2]; exact PF.pool_val a
  have hposB : ∀ a, 0 < inp.mval V a (TK.slotListSet [r.lay.S.C0, D.R]) := fun a => by
    rw [PF.pool_val a]; exact PF.pos a
  -- the plan of Lemma D.1
  obtain ⟨hdu, hRu, hRc⟩ := hfund
  have hsv : ∀ a, r.full.sv a = inp.mval V a inp.W_slot.toSet := hr.sv_eq
  have hcomp : ∃ pl : LPlan k, LCert inp (fun a => inp.mval V a (TK.slotListSet [ro.1, ro.2])) pl ∧
      pl.sc = gTable V inp (poolAcctOf D).grants := by
    have hshort : ∀ a, inp.G.rowShortfall ((poolAcctOf D).effScore V inp) (poolAcctOf D).M_acct a ≤
        a_tol TK.A_trial k inp.j / k * inp.mval V a (TK.slotListSet [r.lay.S.C0, D.R]) := by
      intro a
      have h := PF.short a
      rw [PF.pool_val a]
      have hα0 : 0 ≤ a_tol TK.A_trial k inp.j / k := by
        have := a_tol_nonneg hk TK.A_trial inp.j
        have : (0 : ℝ) < k := by exact_mod_cast hk
        positivity
      have := (PF.pos a).le
      nlinarith
    have hb : (k : ℝ) * ypow k 2000 ≤
        r.full.sv (inp.clsRep (inp.cls u)) /
          inp.mval V (inp.clsRep (inp.cls u)) (TK.slotListSet [r.lay.S.C0, D.R]) *
          (OracleDenseStockPrelim.fitC inp r.full.sv (inp.cls u)).b := by
      have e1 : r.full.sv (inp.clsRep (inp.cls u)) = r.full.sv u := by
        rw [hsv, hsv]; exact (OracleDensePayPlan.mval_cls hinp rfl _).symm
      have e2 : inp.mval V (inp.clsRep (inp.cls u)) (TK.slotListSet [r.lay.S.C0, D.R]) =
          D.cV u + D.RV u := by
        rw [← OracleDensePayPlan.mval_cls hinp rfl _]; exact PF.pool_val u
      rw [e1, e2]
      have hB := PF.pos u
      have hKpos : 0 < KtaxF k := lt_of_lt_of_le one_pos (KtaxF_ge_one hk)
      have hfp := funded_pool (ypow_le_one hk 85) (PF.RV0 u) hRc
      have hK : KtaxF k * ypow k 1245 = 1 := by unfold KtaxF; field_simp [(ypow_pos hk 1245).ne']
      have e3 : ypow k 1330 = ypow k 85 * ypow k 1245 := ypow_add' k (by norm_num)
      have hkb := k_ypow2000_le hk
      have h1 : r.full.sv u * (OracleDenseStockPrelim.fitC inp r.full.sv (inp.cls u)).b =
          dem u := by
        rw [hfitb]; ring
      rw [div_mul_eq_mul_div, h1, le_div_iff₀ hB]
      -- `dem u = R_u / K_tax`, and `t (c + R) ≤ 2 R`
      have h2 : dem u = D.RV u * ypow k 1245 := by
        rw [hRu, show KtaxF k * dem u * ypow k 1245 = (KtaxF k * ypow k 1245) * dem u by ring,
          hK, one_mul]
      rw [h2]
      have hp1245 := (ypow_pos hk 1245).le
      have : (k : ℝ) * ypow k 2000 * (D.cV u + D.RV u) ≤
          ypow k 1330 / 2 * (D.cV u + D.RV u) := mul_le_mul_of_nonneg_right hkb hB.le
      rw [e3] at this
      nlinarith
    obtain ⟨pl, hcert, hsc⟩ := fitPlan_pool hinp hdense PF.valid PF.E_eq PF.G_eq hposB hshort hsv
      (inp.cls u) hb
    refine ⟨pl, ?_, hsc⟩
    have : (fun a => inp.mval V a (TK.slotListSet [ro.1, ro.2])) =
        fun a => inp.mval V a (TK.slotListSet [r.lay.S.C0, D.R]) := by
      funext a; rw [hset2]
    rw [this]; exact hcert
  have hpos : ∀ a, 0 < (poolAcctOf D).effVal V inp a := fun a => by
    rw [PF.effVal a]; exact PF.pos a
  have hsetE : TK.slotListSet [ro.1, ro.2] = TK.wslotSet (poolAcctOf D).E := by
    rw [hset2, PF.E_eq]; unfold TK.wslotSet; rw [OracleDenseAuditF5.map_slot_plain]
  have hrun' : ypow k 40 * inp.mval V inp.r_ref (TK.slotListSet [ro.1, ro.2]) ≤
      inp.mval V inp.r_ref ro.1.toSet := by rw [hset2]; exact hrun
  -- the frag of the grants
  obtain ⟨hk', hP, sR, sS, G', xR, hpart, hgr⟩ := poolAcctOf_grants hF
  have hfrag₀ : DenseGrantsFrag2 K inp.j inp.G inp.reader blk (poolAcctOf D).grants := by
    rw [hgr]
    refine frag_poolGrants hh hpart ?_
    rw [← hgr]
    exact GrantsPW.ofSetCover (OracleDenseAuditG3.SetCover.ofSlotCover PF.cover)
  have hread := readCost_le_of_frag2 hinp hfrag₀
  rw [hDC]
  show ExitOK C_w V inp blk (4 / 64) (payOnPool inp hk0 (poolAcctOf D) ro.1 ro.2)
  have hA1 := one_le_A hinp
  have hkA := k_le_A hinp
  have hact := active_le_A hinp
  refine SpecDep.mono (SpecDep.of_spec (payOnPool_spec C_w hCw0 hinp hdense hk0 PF.valid hpos hpw2
    hsetE hcov2 hrun' hcomp)) fun out q ⟨⟨hsem, hshape, hE⟩, hq⟩ => ⟨?_, ?_⟩
  · have hq' : (q : ℝ) ≤ (payOnPoolCost inp (poolAcctOf D) : ℝ) := by exact_mod_cast hq
    unfold payOnPoolCost at hq'
    push_cast at hq'
    have h1 := le_budget_of_A hCw hinp (q := (q : ℝ)) (by nlinarith)
    have hB0 := levelWorkBudget_nonneg hCw0 K inp.j
    linarith
  · refine auditPost_of_shape2 hk hsem hshape (fun acct kind hout => ?_) (fun pay hpf hpw => ?_)
      hfrag₀
    · have h1 := hE acct kind hout
      have h2 : (poolAcctOf D).E.length = 2 := by rw [PF.E_eq]; rfl
      have h3 := hundred_le_divSlotCap K inp.j
      rw [h2] at h1
      omega
    · rw [hgr] at hpw ⊢
      exact frag_poolGrants_pay2 hh hpart
        (blockRuns_payFam2 blk hk hh.contig hdisj2 hpf) (payLen_of_fam2 hpf) hpw

end

section
open LeanCubic.UpperBound.OracleDenseFinePayExits
open LeanCubic.UpperBound
open LeanCubic.UpperBound.TrialToolkit
open LeanCubic.UpperBound.OracleDenseTypes
open LeanCubic.UpperBound.OracleDenseAuditF5
open LeanCubic.UpperBound.OracleDenseAuditG3
open LeanCubic.UpperBound.OracleDenseG3Restore
open LeanCubic.UpperBound.OracleDenseG3F5Bridge
open LeanCubic.UpperBound.OracleDenseH1Recut
open LeanCubic.UpperBound.OracleDenseBlockPrelim
open LeanCubic.UpperBound.OracleDenseF1Transfer
open LeanCubic.UpperBound.OracleDenseF1Complete
open LeanCubic.UpperBound.OracleDensePrelimV2
open LeanCubic.UpperBound.OracleDenseHandOff
open LeanCubic.UpperBound.OracleDenseF5Probe
open LeanCubic.UpperBound.OracleDenseF5ProbeBridge
open LeanCubic.UpperBound.OracleDenseF5Recut (spI spareHost mkF5Data shellByPos recHeld recMatch
  recHeld_of recMatch_of retBase homeB F5DoneShape F5Extra F5FragOK SmallEData)
open LeanCubic.UpperBound.OracleDenseC2Prelim (atom wI tI wO tO depot₀ AIdx c2Bank)
open Set MeasureTheory
open scoped BigOperators
open Classical
open LeanCubic.UpperBound.OracleDenseF5Recut (famOf Xret)
open LeanCubic.UpperBound.OracleDenseProp334 (gTable exZ exBase)

variable {n K k : ℕ} {C_w : ℝ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k}
  {j₀ : ℕ} {r : PrelimV2Ready n K k} {st : DensePrelimState n K k} {ext : DenseAuditExtData n K k}
  {steps : Fin 2 → List (ChildStep n K k)} {recut : Fin 2 → Fin k → List CakeSlot}
  {β : Type*} [DecidableEq β] {blk : Fin k → β}


-- [OracleDenseFinePayExits 3897]
/-- **The backups and the hosts lie in the grants of the pool account.** -/
lemma exch_mem_pool (hh : RunHyp C_w j₀ V inp blk r st ext steps recut) {hk : 1 ≤ k}
    {dst : Fin 2}
    {hP : IsConsecutiveShellPartition hk (atom r.lay.S (.sp (tI dst))) (shellByPos inp r.st dst)}
    {sR sS c0 dem : Fin k → ℝ} (G' : Fin k → CakeSlot) (xR : ℝ) {i₁ i₂ : Fin 8} (hi : i₁ ≠ i₂)
    (h₁ : HostIdx dst i₁) (h₂ : HostIdx dst i₂) :
    (∀ t, atom r.lay.S (.home t 0) ∈
      poolGrants (mkF5Data inp r hk dst steps recut hP sR sS c0 dem) G' xR t) ∧
    atom r.lay.S (.sp i₁) ∈
      (poolGrants (mkF5Data inp r hk dst steps recut hP sR sS c0 dem) G' xR (depot₀ inp)).erase
        (atom r.lay.S (.home (depot₀ inp) 0)) ∧
    atom r.lay.S (.sp i₂) ∈
      ((poolGrants (mkF5Data inp r hk dst steps recut hP sR sS c0 dem) G' xR (depot₀ inp)).erase
        (atom r.lay.S (.home (depot₀ inp) 0))).erase (atom r.lay.S (.sp i₁)) := by
  have hinp := hh.inp_valid
  have hr := hh.ready
  set d := mkF5Data inp r hk dst steps recut hP sR sS c0 dem with hd_def
  set g := poolGrants d G' xR with hg_def
  set Fs : Fin k → CakeSlot := fun t => G' ((shellTitle (depot₀ inp)).symm t) with hFs_def
  set suf := r.st.anchorHost.suffixAt xR with hsuf
  set bk : Fin k → CakeSlot := fun t => atom r.lay.S (.home t 0) with hbk_def
  set H₁ := atom r.lay.S (.sp i₁)
  set H₂ := atom r.lay.S (.sp i₂)
  have hdec : ∀ t, (g t : Multiset CakeSlot) = (famOf r.lay Fs ∅ t : Multiset CakeSlot) +
      (XaOf inp r dst Fs suf d t : Multiset CakeSlot) + (recut dst t : Multiset CakeSlot) := by
    intro t
    rw [Multiset.coe_eq_coe.mpr (poolGrants_perm (steps := steps) (recut := recut) (hP := hP)
      (sR := sR) (sS := sS) (c0 := c0) (dem := dem) hinp hr G' xR t)]
    simp only [← Multiset.coe_add]
    rfl
  have hK0 : ∀ t, ({bk t} : Multiset CakeSlot) + (if t = depot₀ inp then ↑[H₁, H₂] else 0) ≤
      (g t : Multiset CakeSlot) := by
    intro t
    have h := famOf_out_le hr dst Fs suf d {t} hi h₁ h₂ t
    rw [ite_eq_left (Finset.mem_singleton_self t)] at h
    rw [hdec t]
    calc ({bk t} : Multiset CakeSlot) + (if t = depot₀ inp then ↑[H₁, H₂] else 0)
        ≤ (famOf r.lay Fs {t} t : Multiset CakeSlot) + {bk t} +
          (if t = depot₀ inp then ↑[H₁, H₂] else 0) := by
          rw [add_assoc]; exact Multiset.le_add_left _ _
      _ ≤ _ := h
      _ ≤ _ := Multiset.le_add_right _ _
  exact exch_mem hK0

-- [OracleDenseFinePayExits 4020]
/-- **A host is interchangeable with every home backup** in the readers of the backup's title and of
the depot: within `5 η c_a`, with `c_a = v_a(C₀)`. -/
lemma host_interchange (hinp : inp.Valid j₀ V) (hr : r.ValidOP j₀ V inp)
    (hfine : r.lay.S.kind = .fine) (s : Fin 8) (t : Fin k) {a : Fin k}
    (ha : a ∈ inp.G.readers t ∨ a ∈ inp.G.readers (depot₀ inp)) :
    |inp.mval V a (atom r.lay.S (.sp s)).toSet - inp.mval V a (atom r.lay.S (.home t 0)).toSet| ≤
      5 * ypow k 1411 * inp.mval V a r.lay.S.C0.toSet := by
  obtain ⟨h8, hsp⟩ := hr.stock_valid.hSpecialFromPublic
  have hat : atom r.lay.S (.sp s) = r.lay.S.publicStock ⟨s.val, Nat.lt_of_lt_of_le s.isLt h8⟩ :=
    hsp s
  have hhome : atom r.lay.S (.home t 0) = r.lay.S.homeBackup (t, 0) := rfl
  rw [hat, hhome]
  have h := v2_home_interchange hinp hr (t, 0)
    ⟨s.val, Nat.lt_of_lt_of_le s.isLt h8⟩ a (by
      rcases ha with ha | ha
      · exact Or.inl (BipOpenGraph.mem_readers.mp ha)
      · exact Or.inr (BipOpenGraph.mem_readers.mp ha))
  have he : r.P.e0 r.lay.S.kind = ypow k 1411 := by
    simp only [StockParams.e0, hfine]
    rw [hr.P_prec.2.1, OracleDenseC2Prelim.ηS, OracleDensePrelimV2.ypow_eq_yp]
  rw [he] at h
  exact h

end

section
open LeanCubic.UpperBound.OracleDenseFinePayExits
open LeanCubic.UpperBound
open LeanCubic.UpperBound.TrialToolkit
open LeanCubic.UpperBound.OracleDenseTypes
open LeanCubic.UpperBound.OracleDenseAuditF5
open LeanCubic.UpperBound.OracleDenseAuditG3
open LeanCubic.UpperBound.OracleDenseG3Restore
open LeanCubic.UpperBound.OracleDenseG3F5Bridge
open LeanCubic.UpperBound.OracleDenseH1Recut
open LeanCubic.UpperBound.OracleDenseBlockPrelim
open LeanCubic.UpperBound.OracleDenseF1Transfer
open LeanCubic.UpperBound.OracleDenseF1Complete
open LeanCubic.UpperBound.OracleDensePrelimV2
open LeanCubic.UpperBound.OracleDenseHandOff
open LeanCubic.UpperBound.OracleDenseF5Probe
open LeanCubic.UpperBound.OracleDenseF5ProbeBridge
open LeanCubic.UpperBound.OracleDenseF5Recut (spI spareHost mkF5Data shellByPos recHeld recMatch
  recHeld_of recMatch_of retBase homeB F5DoneShape F5Extra F5FragOK SmallEData)
open LeanCubic.UpperBound.OracleDenseC2Prelim (atom wI tI wO tO depot₀ AIdx c2Bank)
open Set MeasureTheory
open scoped BigOperators
open Classical
open LeanCubic.UpperBound.OracleDenseProp334 (gTable exZ exBase Placement PlOutcome)
open LeanCubic.UpperBound.OracleDenseNarrowPay (costNarrow)

variable {n K k : ℕ} {C_w : ℝ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k}
  {j₀ : ℕ} {r : PrelimV2Ready n K k} {st : DensePrelimState n K k} {ext : DenseAuditExtData n K k}
  {steps : Fin 2 → List (ChildStep n K k)} {recut : Fin 2 → Fin k → List CakeSlot}
  {β : Type*} [DecidableEq β] {blk : Fin k → β}


-- [OracleDenseFinePayExits 4071]
/-- **What the exchange needs of a signed attainer `u`**: the witness's hosts are two different
whole special slots at the depot of the retained layout, the arms lie in them and are worth the same
to the other row `ro`, the readings `zR` are the signed differences, `u` is linked to `ro`, the
demand of `u` is at most `N^5 |z_u|`, and every row linked to `ro` has demand at least `|z_a|`. -/
structure SigOK (V : Fin n → CakeValuation) (inp : EnclosedLevelInput n K k)
    (r : PrelimV2Ready n K k) (dst : Fin 2) (dem : Fin k → ℝ) (u : Fin k) (w : ExtraWit k)
    (zR : Fin k → ℝ) : Prop where
  hne : w.s₁ ≠ w.s₂
  h₁ : HostIdx dst w.s₁
  h₂ : HostIdx dst w.s₂
  X_sub : w.X.toSet ⊆ (atom r.lay.S (.sp w.s₁)).toSet
  Y_sub : w.Y.toSet ⊆ (atom r.lay.S (.sp w.s₂)).toSet
  eq : inp.mval V w.ro w.X.toSet = inp.mval V w.ro w.Y.toSet
  z_eq : ∀ a, zR a = inp.mval V a w.X.toSet - inp.mval V a w.Y.toSet
  reach : (OracleDensePrelim.linkGraph inp).Reachable u w.ro
  dem_le : dem u ≤ N_prec k ^ 5 * |zR u|
  cover : ∀ a, (OracleDensePrelim.linkGraph inp).Reachable a w.ro → |zR a| ≤ dem a

-- [OracleDenseFinePayExits 4149]
/-- `frag_exchHold2` for grants given by an equation. -/
lemma frag_exchHold_of_eq (hh : RunHyp C_w j₀ V inp blk r st ext steps recut) {hk : 1 ≤ k}
    {dst : Fin 2}
    {hP : IsConsecutiveShellPartition hk (atom r.lay.S (.sp (tI dst))) (shellByPos inp r.st dst)}
    {sR sS c0 dem : Fin k → ℝ} {G' : Fin k → CakeSlot} {xR : ℝ}
    (hpart : IsConsecutiveShellPartition (mkF5Data inp r hk dst steps recut hP sR sS c0 dem).hk
      (mkF5Data inp r hk dst steps recut hP sR sS c0 dem).shell G')
    {g : Fin k → List CakeSlot}
    (hgr : g = poolGrants (mkF5Data inp r hk dst steps recut hP sR sS c0 dem) G' xR)
    {i₁ i₂ : Fin 8} (hi : i₁ ≠ i₂) (h₁ : HostIdx dst i₁) (h₂ : HostIdx dst i₂) (X Y : CakeSlot)
    (Eh : Finset (Fin k)) (hEh : Eh.card ≤ 2) (own : Fin k ⊕ Fin 4 → Fin k)
    (hown : ∀ t, t ∉ Eh → own (.inl t) = t)
    {pay : Fin k → List CakeSlot}
    (hrunsP : blockRuns blk pay ≤ 2 * (Finset.univ.image blk).card)
    (hpaylen : ∀ l, (pay l).length ≤ 4)
    (hpw : GrantsPW fun l => OracleLastStep2.ownedHold
      (exBaseOf g (depot₀ inp) (fun t => atom r.lay.S (.home t 0)) (atom r.lay.S (.sp i₁))
        (atom r.lay.S (.sp i₂)))
      (exHosts g (depot₀ inp) (fun t => atom r.lay.S (.home t 0)) (atom r.lay.S (.sp i₁))
        (atom r.lay.S (.sp i₂)) X Y).piece own l ++ pay l) :
    DenseGrantsFrag2 K inp.j inp.G inp.reader blk fun l => OracleLastStep2.ownedHold
      (exBaseOf g (depot₀ inp) (fun t => atom r.lay.S (.home t 0)) (atom r.lay.S (.sp i₁))
        (atom r.lay.S (.sp i₂)))
      (exHosts g (depot₀ inp) (fun t => atom r.lay.S (.home t 0)) (atom r.lay.S (.sp i₁))
        (atom r.lay.S (.sp i₂)) X Y).piece own l ++ pay l := by
  subst hgr
  exact frag_exchHold2 hh hpart hi h₁ h₂ X Y Eh hEh own hown hrunsP hpaylen hpw

-- [OracleDenseFinePayExits 4177]
/-- **The signed exchange pays.** -/
theorem exchExit_spec (hCw : C_w_f5_probe ≤ C_w) (hh : RunHyp C_w j₀ V inp blk r st ext steps recut)
    (hfine : r.lay.S.kind = .fine)
    (hroute : inp.j = 1 ∨
      (inp.G.numEdges : ℝ) ≤ 500 * GlobalComplexity.budgetA K (inp.j - 1) ∨
      OracleEncBotFull.ActivePublicNotRetained K inp)
    {dem : Fin k → ℝ} {dst : Fin 2} {u : Fin k} {D : SmallEData k}
    (hF : FCtx C_w j₀ V inp r st ext steps recut dem dst D) (hfund : Funded dem u D)
    {w : ExtraWit k} {zR : Fin k → ℝ} (hs : SigOK V inp r dst dem u w zR) :
    ExitOK C_w V inp blk (4 / 64) (exchExit inp r D u w zR) := by
  classical
  have hinp := hh.inp_valid
  have hr := hh.ready
  have hdense := hh.dense
  have hCw0 : 0 ≤ C_w := hh.hCw
  have hk2 : 2 ≤ k := hinp.two_le_k
  have hk : 1 ≤ k := by omega
  have hk0 : 0 < k := hk
  have hk0R : (0 : ℝ) < k := by exact_mod_cast hk
  have PF := hF.poolFacts hfine
  have hDC := PF.C_eq
  have hcVa : ∀ a, D.cV a = inp.mval V a r.lay.S.C0.toSet := by
    intro a; rw [hF.cV_eq, hDC]; simp [optSet, TK.slotListSet_singleton]
  obtain ⟨hpw2, hset2, hcov2, hdisj2, hrun⟩ := runOther_facts (D := D) PF.cover (hcVa _)
    (hF.RV_eq _) hk
  have hbank : ∀ a, inp.mval V a (TK.slotListSet [(runOther inp D r.lay.S.C0).1,
      (runOther inp D r.lay.S.C0).2]) = D.cV a + D.RV a := by
    intro a; rw [hset2]; exact PF.pool_val a
  have hposB : ∀ a, 0 < inp.mval V a (TK.slotListSet [r.lay.S.C0, D.R]) := fun a => by
    rw [PF.pool_val a]; exact PF.pos a
  -- the signed differences in units of the pool
  have hz_eq : ∀ a, zPoolE D zR a = (inp.mval V a w.Y.toSet - inp.mval V a w.X.toSet) /
      (D.cV a + D.RV a) := by
    intro a
    show -zR a / (D.cV a + D.RV a) = _
    rw [hs.z_eq a]; ring
  have hzcls : ∀ x y, inp.cls x = inp.cls y → zPoolE D zR x = zPoolE D zR y := by
    intro x y hxy
    rw [hz_eq x, hz_eq y, hcVa x, hcVa y, hF.RV_eq x, hF.RV_eq y]
    simp only [OracleDenseCompCalExit.mval_cls hxy]
  have hzro : zPoolE D zR w.ro = 0 := by rw [hz_eq, hs.eq, sub_self, zero_div]
  have hexZ : ∀ a, exZ V inp [(runOther inp D r.lay.S.C0).1, (runOther inp D r.lay.S.C0).2]
      (exHostsOf inp r D w) a = zPoolE D zR a := by
    intro a
    unfold exZ
    rw [hbank a, hz_eq a]
    rfl
  -- the signal of the attaining row
  obtain ⟨hdu, hRu, hRc⟩ := hfund
  have hB := PF.pos u
  have hK : KtaxF k * ypow k 1245 = 1 := by unfold KtaxF; field_simp [(ypow_pos hk 1245).ne']
  have hN : N_prec k ^ 5 * ypow k 5 = 1 := by
    rw [← ypow_def, ← mul_pow, mul_inv_cancel₀ (by unfold N_prec; positivity), one_pow]
  have hzu : ypow k 1335 / 2 ≤ |zPoolE D zR u| := by
    have habs : |zPoolE D zR u| = |zR u| / (D.cV u + D.RV u) := by
      show |-zR u / (D.cV u + D.RV u)| = _
      rw [abs_div, abs_neg, abs_of_pos hB]
    rw [habs, le_div_iff₀ hB]
    have hfp := funded_pool (ypow_le_one hk 85) (PF.RV0 u) hRc
    have h5 := (ypow_pos hk 5).le
    have h1245 := (ypow_pos hk 1245).le
    have h1 : dem u * ypow k 5 ≤ |zR u| := by
      have := mul_le_mul_of_nonneg_right hs.dem_le h5
      calc dem u * ypow k 5 ≤ N_prec k ^ 5 * |zR u| * ypow k 5 := this
        _ = (N_prec k ^ 5 * ypow k 5) * |zR u| := by ring
        _ = |zR u| := by rw [hN, one_mul]
    have h2 : dem u = D.RV u * ypow k 1245 := by
      rw [hRu, show KtaxF k * dem u * ypow k 1245 = (KtaxF k * ypow k 1245) * dem u by ring,
        hK, one_mul]
    have e : ypow k 1335 = ypow k 85 * ypow k 1245 * ypow k 5 := by
      rw [← ypow_add' k (rfl : 85 + 1245 = 1330), ← ypow_add' k (by norm_num : 1330 + 5 = 1335)]
    rw [e]
    have h3 : ypow k 1245 * ypow k 5 * (ypow k 85 * (D.cV u + D.RV u)) ≤
        ypow k 1245 * ypow k 5 * (2 * D.RV u) :=
      mul_le_mul_of_nonneg_left hfp (by positivity)
    rw [h2] at h1
    nlinarith
  have hg : ypow k 1336 ≤ |zPoolE D zR u| / k := by
    have hy := k_mul_y hk
    rw [← ypow_one] at hy
    have e : ypow k 1336 = ypow k 1335 * ypow k 1 := ypow_add' k (by norm_num)
    rw [e, le_div_iff₀ hk0R]
    have hp := (ypow_pos hk 1335).le
    have : ypow k 1335 * ypow k 1 * k = ypow k 1335 * (k * ypow k 1) := by ring
    rw [this, hy]
    linarith
  have hgpos : 0 < |zPoolE D zR u| / k := lt_of_lt_of_le (ypow_pos hk 1336) hg
  have hzne : zPoolE D zR u ≠ zPoolE D zR w.ro := by
    rw [hzro]; intro h; rw [h, abs_zero] at hzu; linarith [ypow_pos hk 1335]
  obtain ⟨R_B, R_T, hret, hreachB, x, hx, y, hy, hxy⟩ :=
    exists_retained_pair_reach hzcls hs.reach hzne
  have hRex : ∃ R_T, RetOK inp w.ro (zPoolE D zR) (|zPoolE D zR u| / k) R_T := by
    refine ⟨R_T, R_B, hret, fun y' hy' => (hreachB y' hy').symm.trans hs.reach, ?_⟩
    rw [hzro, sub_zero] at hxy
    have hgle : |zPoolE D zR u| / k ≤ |zPoolE D zR x - zPoolE D zR y| := by
      rw [div_le_iff₀ hk0R]; linarith
    rcases le_total (zPoolE D zR y) (zPoolE D zR x) with h | h
    · exact ⟨y, hy, x, hx, by rwa [abs_of_nonneg (sub_nonneg.mpr h)] at hgle⟩
    · exact ⟨x, hx, y, hy, by rwa [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h)] at hgle⟩
  -- reduce the exit
  unfold exchExit
  rw [dite_eq_left hk0, hDC]
  dsimp only
  rw [dite_eq_left hRex]
  obtain ⟨R_B', hret', hreach', i₁, hi₁, i₂, hi₂, hrange⟩ := Classical.choose_spec hRex
  -- the memberships of the backups and the hosts
  obtain ⟨hk', hPs, sR, sS, G', xR, hpart, hgr⟩ := poolAcctOf_grants hF
  obtain ⟨hbk, hH₁, hH₂⟩ := exch_mem_pool hh (hk := hk') (hP := hPs) (sR := sR) (sS := sS)
    (c0 := D.cV) (dem := dem) G' xR hs.hne hs.h₁ hs.h₂
  rw [← hgr] at hbk hH₁ hH₂
  -- the placement is valid
  have hpos : ∀ a, 0 < (poolAcctOf D).effVal V inp a := fun a => by
    rw [PF.effVal a]; exact PF.pos a
  have hsetE : TK.slotListSet [(runOther inp D r.lay.S.C0).1, (runOther inp D r.lay.S.C0).2] =
      TK.wslotSet (poolAcctOf D).E := by
    rw [hset2, PF.E_eq]; unfold TK.wslotSet; rw [OracleDenseAuditF5.map_slot_plain]
  have hsub : TK.slotListSet [(runOther inp D r.lay.S.C0).1, (runOther inp D r.lay.S.C0).2] ⊆
      inp.W_slot.toSet := by
    rw [← hcov2.cover]; exact Set.subset_union_right
  have hpieces := piecesValid_exch (W := inp.W_slot)
    (P := [(runOther inp D r.lay.S.C0).1, (runOther inp D r.lay.S.C0).2]) hcov2 hbk hH₁ hH₂
    (X := w.X) (Y := w.Y) (fun _ => hs.X_sub) (fun _ => hs.Y_sub)
  set lam := lamOf K k (|zPoolE D zR u| / k) with hlam_def
  set R_T' := Classical.choose hRex with hRT'
  set P := exchPlacementR hk0 (poolAcctOf D) (runOther inp D r.lay.S.C0).1
    [(runOther inp D r.lay.S.C0).2] (exHostsOf inp r D w) R_T' (lam / (100 * ((K : ℝ) + 1))) lam
    with hP_def
  have hPv : P.Valid V inp := ⟨PF.valid, hpos, hpw2, hsetE, hsub, hpieces⟩
  -- the readings of the exchange
  have hM := OracleDensePrelim.perfectMatchings_nonempty hinp
  have hM₀ : inp.G.IsPerfectMatching (poolAcctOf D).M_acct := by
    have := PF.valid.matching; rw [PF.G_eq] at this; exact this
  have hold₀ := slotListSet_hold₀ hbk hH₁ hH₂ (X := w.X) (Y := w.Y) (fun _ => hs.X_sub)
    (fun _ => hs.Y_sub)
  have ht₀ : ∀ a, inp.G.rowShortfall (exBase V inp [(runOther inp D r.lay.S.C0).1,
      (runOther inp D r.lay.S.C0).2] (exHostsOf inp r D w)) (poolAcctOf D).M_acct a ≤
      3 / 4 * (a_tol TK.A_trial k inp.j / k) := by
    intro a
    have hfun : exBase V inp [(runOther inp D r.lay.S.C0).1, (runOther inp D r.lay.S.C0).2]
        (exHostsOf inp r D w) = fun a t => gTable V inp (poolAcctOf D).grants a t /
          inp.mval V a (TK.slotListSet [r.lay.S.C0, D.R]) := by
      funext a t
      unfold exBase
      rw [hset2]
      congr 1
      exact congrFun (congrFun (gTable_congr hold₀) a) t
    rw [hfun]
    exact pool_table_short PF.valid PF.E_eq PF.G_eq hposB
      (fun a => by rw [PF.pool_val a]; exact PF.short a) a
  have hzB : ∀ a ∈ R_B', |exZ V inp [(runOther inp D r.lay.S.C0).1,
      (runOther inp D r.lay.S.C0).2] (exHostsOf inp r D w) a| ≤ ypow k 1245 := by
    intro a ha
    rw [hexZ a]
    have hBa := PF.pos a
    have habs : |zPoolE D zR a| = |zR a| / (D.cV a + D.RV a) := by
      show |-zR a / (D.cV a + D.RV a)| = _
      rw [abs_div, abs_neg, abs_of_pos hBa]
    rw [habs, div_le_iff₀ hBa]
    have h1 := hs.cover a (hreach' a ha)
    have h2 := PF.dem_le a
    have h3 := PF.cV0 a
    have h1245 := (ypow_pos hk 1245).le
    have h4 : KtaxF k * |zR a| ≤ D.cV a + D.RV a := by
      have := mul_le_mul_of_nonneg_left h1 (lt_of_lt_of_le one_pos (KtaxF_ge_one hk)).le
      linarith
    have := mul_le_mul_of_nonneg_left h4 h1245
    have e : ypow k 1245 * (KtaxF k * |zR a|) = |zR a| := by
      rw [← mul_assoc, mul_comm (ypow k 1245), hK, one_mul]
    linarith
  have hint : ∀ (s : Fin 8) (Z : CakeSlot), (Z.toSet ⊆ (atom r.lay.S (.sp s)).toSet) →
      ∀ a t, a ∈ inp.G.readers t ∨ a ∈ inp.G.readers (depot₀ inp) →
      |inp.mval V a (TK.slotListSet (restAround (atom r.lay.S (.sp s)) Z)) +
        inp.mval V a Z.toSet - inp.mval V a (atom r.lay.S (.home t 0)).toSet| ≤
      20 * ypow k 1411 / 4 * inp.mval V a (TK.slotListSet [(runOther inp D r.lay.S.C0).1,
        (runOther inp D r.lay.S.C0).2]) := by
    intro s Z hZ a t ha
    rw [mval_restAround (fun _ => hZ) a, hbank a]
    have h1 := host_interchange hinp hr hfine s t ha
    have h2 : inp.mval V a r.lay.S.C0.toSet ≤ D.cV a + D.RV a := by
      rw [← hcVa a]; linarith [PF.RV0 a]
    have h3 := (ypow_pos hk 1411).le
    have h4 : 5 * ypow k 1411 * inp.mval V a r.lay.S.C0.toSet ≤
        5 * ypow k 1411 * (D.cV a + D.RV a) := mul_le_mul_of_nonneg_left h2 (by positivity)
    linarith
  have hlampos : 0 < lam := by
    rw [hlam_def]; unfold lamOf; exact div_pos (div_pos hgpos (by positivity)) (by positivity)
  have hthr := OracleDenseSmallEPay.exchange_thresholds hk2 hinp.K_lt (g := |zPoolE D zR u| / k)
    hgpos.le (e_h := 20 * ypow k 1411) (by have := (ypow_pos hk 1411).le; positivity)
    ((exch_floor_arith hk).trans (mul_le_mul_of_nonneg_right hg (ypow_pos hk 5).le))
  have hpays : P.Pays V inp hM := by
    refine exchange_pays_rd hinp hdense hroute hk0 hPv hM (by rw [hset2]; exact hrun)
      (C_star := TK.C_star_trial) (by unfold TK.C_star_trial; norm_num)
      (OracleDenseFineCycleStage.scaleConditions_inp hinp hdense) hret' hgpos
      ⟨i₁, hi₁, i₂, hi₂, by rw [hexZ, hexZ]; exact hrange⟩ rfl
      (div_pos hlampos (by positivity)) le_rfl
      (by have := (ypow_pos hk 1411).le; positivity)
      (fun a t ha => hint w.s₁ w.X hs.X_sub a t ha) (fun a t ha => hint w.s₂ w.Y hs.Y_sub a t ha)
      hthr.1 hthr.2 hM₀ ht₀ hzB (by have := a_tol_nonneg hk TK.A_trial inp.j; positivity)
      (ypow_pos hk 1245).le (exch_aff_arith hk inp.j)
  have hspec := runPlacementOrd_spec2 C_w hCw0 hinp hdense hPv
    (S₂ := (runOther inp D r.lay.S.C0).2) rfl (stockOrder k).symm
  -- the extended invariant of every candidate's holdings
  have hfragC : ∀ c (pay : Fin k → List CakeSlot),
      blockRuns blk pay ≤ 2 * (Finset.univ.image blk).card → (∀ l, (pay l).length ≤ 4) →
      GrantsPW (fun l => P.hold c l ++ pay l) →
      DenseGrantsFrag2 K inp.j inp.G inp.reader blk (fun l => P.hold c l ++ pay l) := by
    intro c pay hrunsP hpaylen hpw
    obtain ⟨Eh, hEh, hown⟩ := exOwnR_inl (exHostsOf inp r D w) R_T' c
    exact frag_exchHold_of_eq hh hpart hgr hs.hne hs.h₁ hs.h₂ w.X w.Y Eh hEh _ hown hrunsP
      hpaylen hpw
  have hfrag₀ : DenseGrantsFrag2 K inp.j inp.G inp.reader blk (poolAcctOf D).grants := by
    rw [hgr]
    refine frag_poolGrants hh hpart ?_
    rw [← hgr]
    exact GrantsPW.ofSetCover (OracleDenseAuditG3.SetCover.ofSlotCover PF.cover)
  have hreadC : ∀ c, (OracleDenseProp334.readCost inp (P.hold c) : ℝ) ≤
      21002 * GlobalComplexity.budgetA K (inp.j - 1) := by
    intro c
    have hpw0 := GrantsPW.ofSetCover (OracleDenseAuditG3.SetCover.ofSlotCover (hPv.cover c))
    have hpw : GrantsPW (fun l => P.hold c l ++ ([] : List CakeSlot)) := by simpa using hpw0
    have h := readCost_le_of_frag2 hinp (hfragC c (fun _ => []) (blockRuns_nil_le blk hk hh.contig)
      (fun _ => by simp) hpw)
    simpa using h
  have hA1 := one_le_A hinp
  have hkA := k_le_A hinp
  have hact := active_le_A hinp
  refine SpecDep.map (SpecDep.of_spec hspec) fun o q ⟨⟨hsem, hpaysI, hshape, hE⟩, hq⟩ =>
    ⟨?_, ?_⟩
  · have hq' : (q : ℝ) ≤ (costNarrow inp P : ℝ) := by exact_mod_cast hq
    obtain ⟨c₁, -, hc₁⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Option (Fin k × Fin k)))
      ⟨none, Finset.mem_univ _⟩ (fun c => OracleDenseProp334.readCost inp (P.hold c))
    have hmax : (P.maxRead inp : ℝ) ≤ 21002 * GlobalComplexity.budgetA K (inp.j - 1) := by
      unfold Placement.maxRead; rw [hc₁]; exact hreadC c₁
    have h0 := hreadC P.c₀
    have e1 : P.others.length = 1 := rfl
    have e2 : P.pool.length = 2 := rfl
    unfold costNarrow Placement.payQ at hq'
    rw [e1, e2] at hq'
    push_cast at hq'
    have h1 := le_budget_of_A hCw hinp (q := (q : ℝ)) (by nlinarith)
    have hB0 := levelWorkBudget_nonneg hCw0 K inp.j
    linarith
  · cases o with
    | done out =>
        show AuditPost C_w V inp blk out
        obtain ⟨c, hc⟩ := hshape
        rw [Equiv.symm_symm] at hc
        refine auditPost_of_shape2 hk hsem hc (fun acct kind hout => ?_)
          (fun pay hpf hpw => hfragC c pay (blockRuns_payFam2 blk hk hh.contig hdisj2 hpf)
            (payLen_of_fam2 hpf) hpw) hfrag₀
        have h1 := hE out rfl acct kind hout
        have h2 : P.acct.E.length = 2 := by
          show (poolAcctOf D).E.length = 2; rw [PF.E_eq]; rfl
        have h3 := hundred_le_divSlotCap K inp.j
        rw [h2] at h1
        omega
    | declined =>
        exfalso
        obtain ⟨out, hout⟩ := hpaysI hM hpays
        cases hout

end

section
open LeanCubic.UpperBound.OracleDenseFinePayExits
open LeanCubic.UpperBound
open LeanCubic.UpperBound.TrialToolkit
open LeanCubic.UpperBound.OracleDenseTypes
open LeanCubic.UpperBound.OracleDenseAuditF5
open LeanCubic.UpperBound.OracleDenseAuditG3
open LeanCubic.UpperBound.OracleDenseG3Restore
open LeanCubic.UpperBound.OracleDenseG3F5Bridge
open LeanCubic.UpperBound.OracleDenseH1Recut
open LeanCubic.UpperBound.OracleDenseBlockPrelim
open LeanCubic.UpperBound.OracleDenseF1Transfer
open LeanCubic.UpperBound.OracleDenseF1Complete
open LeanCubic.UpperBound.OracleDensePrelimV2
open LeanCubic.UpperBound.OracleDenseHandOff
open LeanCubic.UpperBound.OracleDenseF5Probe
open LeanCubic.UpperBound.OracleDenseF5ProbeBridge
open LeanCubic.UpperBound.OracleDenseF5Recut (spI spareHost mkF5Data shellByPos recHeld recMatch
  recHeld_of recMatch_of retBase homeB F5DoneShape F5Extra F5FragOK SmallEData)
open LeanCubic.UpperBound.OracleDenseC2Prelim (atom wI tI wO tO depot₀ AIdx c2Bank)
open Set MeasureTheory
open scoped BigOperators
open Classical

variable {n K k : ℕ} {C_w : ℝ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k}
  {j₀ : ℕ} {r : PrelimV2Ready n K k} {st : DensePrelimState n K k} {ext : DenseAuditExtData n K k}
  {steps : Fin 2 → List (ChildStep n K k)} {recut : Fin 2 → Fin k → List CakeSlot}
  {β : Type*} [DecidableEq β] {blk : Fin k → β}


-- [OracleDenseFinePayExits 4581]
/-- **The hypotheses of the fine runner** beyond `RunHyp`: fine stock, a compression error that is
`0` or the class's fit error, child readers linked to their rows, and the route of the exchange's
charging. -/
structure FineHyp (V : Fin n → CakeValuation) (inp : EnclosedLevelInput n K k)
    (r : PrelimV2Ready n K k) (st : DensePrelimState n K k) : Prop where
  fine : r.lay.S.kind = .fine
  fitB : ∀ i, st.bErr i = 0 ∨
    st.bErr i = (OracleDenseStockPrelim.fitC inp r.full.sv (inp.cls i)).b * r.full.sv i
  link : ∀ a i, (OracleDensePrelim.linkGraph inp).Reachable i (rch st a i)
  route : inp.j = 1 ∨
    (inp.G.numEdges : ℝ) ≤ 500 * GlobalComplexity.budgetA K (inp.j - 1) ∨
    OracleEncBotFull.ActivePublicNotRetained K inp

-- [OracleDenseFinePayExits 4594]
/-- **The validity of the callbacks of the fine runner**: the auxiliary and extra demands fit the
anchor, every positive extra demand has a good witness, and the auxiliary and calibrated exits meet
their obligations. -/
structure FineCb.Valid (C_w : ℝ) (j₀ : ℕ) (V : Fin n → CakeValuation)
    (inp : EnclosedLevelInput n K k) (blk : Fin k → β) (r : PrelimV2Ready n K k)
    (st : DensePrelimState n K k) (ext : DenseAuditExtData n K k)
    (steps : Fin 2 → List (ChildStep n K k)) (recut : Fin 2 → Fin k → List CakeSlot)
    (cb : FineCb n K k) : Prop where
  aux_nonneg : ∀ i, 0 ≤ cb.aux_p i
  aux_le : ∀ i, KtaxF k * cb.aux_p i ≤ Fm k * inp.mval V i inp.W_slot.toSet / (200 * k)
  extra_nonneg : ∀ i, 0 ≤ cb.extraD i
  extra_le : ∀ i, KtaxF k * cb.extraD i ≤ Fm k * inp.mval V i inp.W_slot.toSet / (200 * k)
  extra_wit : ∀ i, 0 < cb.extraD i → WitOK V inp r (cb.extraW i) i (cb.extraD i)
  aux_spec : ∀ (res : RecutProbeRes k), res.Valid V inp st ext (spareHost r) steps recut →
    ∀ (u : Fin k) (D : SmallEData k),
    FCtx C_w j₀ V inp r st ext steps recut (demF st res cb) cb.defaultDst D →
    Funded (demF st res cb) u D → cb.aux_p u = demF st res cb u →
    ExitOK C_w V inp blk (4 / 64) (cb.runAux D u)
  cal_spec : ∀ (dem : Fin k → ℝ) (dst : Fin 2) (u : Fin k) (D : SmallEData k),
    (∀ a, cb.aux_p a ≤ dem a) → FCtx C_w j₀ V inp r st ext steps recut dem dst D →
    (∀ a, KtaxF k * dem a < ypow k 83 * D.cV a) →
    D.RV u < 1 / 4 * D.acct.effVal V inp u → ExitOK C_w V inp blk (4 / 64) (cb.runCal D)

-- [OracleDenseFinePayExits 4615]
/-- The admissible hosts are whole at the depot of the retained layout. -/
lemma host_mem_placed (hr : r.ValidOP j₀ V inp) {dst : Fin 2} {s : Fin 8} (hs : HostIdx dst s) :
    atom r.lay.S (.sp s) ∈ (r.st.layout dst).placed (depot₀ inp) := by
  rw [hr.placed_eq dst, ← hr.lay_d]
  refine List.mem_append_left _ (OracleDensePrelimV2.held_mem_placed ?_)
  simp only [HostIdx, List.mem_cons, List.not_mem_nil, or_false] at hs
  fin_cases dst <;> rcases hs with rfl | rfl | rfl | rfl | rfl <;> rfl

-- [OracleDenseFinePayExits 4623]
/-- The admissible hosts lie in the working slot. -/
lemma host_sub_W (hr : r.ValidOP j₀ V inp) {dst : Fin 2} {s : Fin 8} (hs : HostIdx dst s) :
    (atom r.lay.S (.sp s)).toSet ⊆ inp.W_slot.toSet := by
  have hcov := hr.st_valid.cover dst
  have hmem := host_mem_placed hr hs
  rw [← hcov.cover]
  refine Set.subset_union_of_subset_left ?_ _
  refine Set.subset_iUnion_of_subset (depot₀ inp) ?_
  intro x hx
  exact mem_sls.mpr ⟨_, hmem, hx⟩

-- [OracleDenseFinePayExits 4634]
/-- **The witness of a signed attainer is good.** -/
lemma sigWit_ok (hh : RunHyp C_w j₀ V inp blk r st ext steps recut) (hfh : FineHyp V inp r st)
    {cb : FineCb n K k} (hcb : FineCb.Valid C_w j₀ V inp blk r st ext steps recut cb)
    {res : RecutProbeRes k} (hres : res.Valid V inp st ext (spareHost r) steps recut) {u : Fin k}
    (hpos : 0 < demF st res cb u) (hDt : DtOf res cb.extraD u = demF st res cb u) :
    WitOK V inp r (sigWit cb res (demF st res cb) u) u (demF st res cb u) := by
  have hr := hh.ready
  have hk : 1 ≤ k := le_trans (by norm_num) hh.inp_valid.two_le_k
  by_cases hx : cb.extraD u = demF st res cb u
  · have hw : sigWit cb res (demF st res cb) u = cb.extraW u := by
      unfold sigWit; rw [ite_eq_left hx]
    rw [hw, ← hx]
    exact hcb.extra_wit u (by rw [hx]; exact hpos)
  · have hD : res.D_tr u = demF st res cb u := by
      unfold DtOf at hDt
      rcases max_choice (res.D_tr u) (cb.extraD u) with h | h
      · rw [h] at hDt; exact hDt
      · rw [h] at hDt; exact absurd hDt hx
    obtain ⟨w, hw, hro, -, hXW, hYS, -, heq, hle⟩ := hres.wit_spec u (by rw [hD]; exact hpos)
    have hsw : sigWit cb res (demF st res cb) u =
        ⟨w.lay, w.r_other, wI w.lay, spI w.lay, w.X, w.Y⟩ := by
      unfold sigWit; rw [ite_eq_right hx, hw]
    rw [hsw]
    have hCp : C_probe k ≤ N_prec k ^ 5 := by
      unfold C_probe
      rw [← ypow_def, inv_pow, inv_inv]
      have hN : (1 : ℝ) ≤ N_prec k := by
        unfold N_prec; have : (1 : ℝ) ≤ k := by exact_mod_cast hk
        linarith
      exact pow_le_pow_right₀ hN (by norm_num)
    refine ⟨(spI_ne_wI w.lay).symm, ?_, ?_, ?_, ?_, heq, ?_, ?_⟩
    · have : ∀ l : Fin 2, HostIdx l.rev (wI l) := by unfold HostIdx; decide
      exact this w.lay
    · have : ∀ l : Fin 2, HostIdx l.rev (spI l) := by unfold HostIdx; decide
      exact this w.lay
    · show w.X.toSet ⊆ (atom r.lay.S (.sp (wI w.lay))).toSet
      rw [← hr.W_slot w.lay, ← hh.same.W_slot w.lay]; exact hXW
    · exact hYS
    · rw [hro]; exact hfh.link w.lay u
    · rw [← hD]
      exact hle.trans (mul_le_mul_of_nonneg_right hCp (abs_nonneg _))

-- [OracleDenseFinePayExits 4715]
/-- **An excessive signed difference is a fresh measurement.** The other row values the two arms
equally, so one arm's share differs by at least half the signed difference between the two rows. -/
lemma excDisc_post (hinp : inp.Valid j₀ V) (hr : r.ValidOP j₀ V inp) {w : ExtraWit k} {i : Fin k}
    {Dv : ℝ} (hw : WitOK V inp r w i Dv) {fX fY : Fin n → ℝ}
    (hfX : ∀ a, fX (inp.reader a) = inp.mval V a w.X.toSet)
    (hfY : ∀ a, fY (inp.reader a) = inp.mval V a w.Y.toSet) {a : Fin k}
    (ha : Fm k * r.full.sv a / (200 * k) < KtaxF k * |fX (inp.reader a) - fY (inp.reader a)|) :
    AuditPost C_w V inp blk (excDisc inp r.full.sv w fX fY a) := by
  have hk : 1 ≤ k := le_trans (by norm_num) hinp.two_le_k
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hKpos : 0 < KtaxF k := lt_of_lt_of_le one_pos (KtaxF_ge_one hk)
  have hXW : w.X.toSet ⊆ inp.W_slot.toSet := hw.X_sub.trans (host_sub_W hr hw.h₁)
  have hYW : w.Y.toSet ⊆ inp.W_slot.toSet := hw.Y_sub.trans (host_sub_W hr hw.h₂)
  have hsa : r.full.sv a = inp.mval V a inp.W_slot.toSet := hr.sv_eq a
  have hsr : r.full.sv w.ro = inp.mval V w.ro inp.W_slot.toSet := hr.sv_eq w.ro
  have hpa : 0 < inp.mval V a inp.W_slot.toSet := hinp.mval_pos a
  have hpr : 0 < inp.mval V w.ro inp.W_slot.toSet := hinp.mval_pos w.ro
  set xa := inp.mval V a w.X.toSet / inp.mval V a inp.W_slot.toSet
  set ya := inp.mval V a w.Y.toSet / inp.mval V a inp.W_slot.toSet
  set xr := inp.mval V w.ro w.X.toSet / inp.mval V w.ro inp.W_slot.toSet
  set yr := inp.mval V w.ro w.Y.toSet / inp.mval V w.ro inp.W_slot.toSet
  have hxyr : xr = yr := by simp only [xr, yr, hw.eq]
  have hgap : Fm k / (200 * k * KtaxF k) < |xa - ya| := by
    have h1 : |xa - ya| = |inp.mval V a w.X.toSet - inp.mval V a w.Y.toSet| /
        inp.mval V a inp.W_slot.toSet := by
      simp only [xa, ya]; rw [← sub_div, abs_div, abs_of_pos hpa]
    rw [h1, lt_div_iff₀ hpa, ← hfX a, ← hfY a]
    rw [hsa] at ha
    have : Fm k / (200 * k * KtaxF k) * inp.mval V a inp.W_slot.toSet =
        (Fm k * inp.mval V a inp.W_slot.toSet / (200 * k)) / KtaxF k := by
      field_simp
    rw [this, div_lt_iff₀ hKpos]
    linarith
  have htri : |xa - ya| ≤ |xa - xr| + |ya - yr| := by
    have : xa - ya = (xa - xr) - (ya - yr) := by rw [hxyr]; ring
    rw [this]; exact abs_sub _ _
  have hhalf : Fm k / (200 * k * KtaxF k) = 2 * (Fm k / (400 * k * KtaxF k)) := by
    field_simp; ring
  have hg := exc_gap hk
  have hdisc : (N_prec k)⁻¹ ^ c_disc = ypow k 18000 := disc_eq k
  have hfrag : DenseOutFrag2 K inp.j inp.G inp.reader blk (excDisc inp r.full.sv w fX fY a) := by
    unfold excDisc; split_ifs <;> exact denseOutFrag2_discrepancy _ _ _ _ _ _ _ _
  refine ⟨?_, hfrag, fun acct kind h => ?_⟩
  · unfold excDisc
    rw [hfX a, hfX w.ro, hfY a, hfY w.ro, hsa, hsr]
    split_ifs with hc
    · refine ⟨hXW, ?_⟩
      rw [hdisc]
      have : Fm k / (400 * k * KtaxF k) ≤ |xa - xr| := by linarith
      linarith
    · refine ⟨hYW, ?_⟩
      rw [hdisc]
      push Not at hc
      have : Fm k / (400 * k * KtaxF k) ≤ |ya - yr| := by linarith
      linarith
  · unfold excDisc at h; split_ifs at h

-- [OracleDenseFinePayExits 4771]
/-- **The signed stage meets the guarantee** within the budget of the stage on the marks. -/
theorem signedStage_spec (hCw : C_w_f5_probe ≤ C_w)
    (hh : RunHyp C_w j₀ V inp blk r st ext steps recut) (hfh : FineHyp V inp r st)
    {cb : FineCb n K k} (hcb : FineCb.Valid C_w j₀ V inp blk r st ext steps recut cb)
    {res : RecutProbeRes k} (hres : res.Valid V inp st ext (spareHost r) steps recut) (hk : 1 ≤ k)
    {marks : Fin k → ℝ}
    (hm : ∀ a, MarkOKD V inp r.st.anchorHost (KtaxF k) (demF st res cb) a (marks a))
    {u₀ : Fin k} (hu₀ : u₀ = topOf hk (demF st res cb) marks) (hpos : 0 < demF st res cb u₀)
    (hDt : DtOf res cb.extraD u₀ = demF st res cb u₀) :
    SpecDep V (fun out q => ((k + q : ℕ) : ℝ) ≤ (10 / 64 : ℝ) * levelWorkBudget C_w K inp.j ∧
      AuditPost C_w V inp blk out) (signedStage inp r st steps recut cb res hk marks u₀) := by
  have hinp := hh.inp_valid
  have hr := hh.ready
  have hCw0 : 0 ≤ C_w := hh.hCw
  have hCw' : OracleDenseF5Recut.C_w_f5_recut ≤ C_w := by
    refine le_trans ?_ hCw
    unfold OracleDenseF5Recut.C_w_f5_recut C_w_f5_probe; norm_num
  have hKpos : 0 < KtaxF k := lt_of_lt_of_le one_pos (KtaxF_ge_one hk)
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hB0 := levelWorkBudget_nonneg hCw0 K inp.j
  set dem := demF st res cb with hdem_def
  set w := sigWit cb res dem u₀ with hw_def
  have hw : WitOK V inp r w u₀ (dem u₀) := sigWit_ok hh hfh hcb hres hpos hDt
  have hN5 : (1 : ℝ) ≤ N_prec k ^ 5 := by
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have hN : (1 : ℝ) ≤ N_prec k := by unfold N_prec; nlinarith
    exact one_le_pow₀ hN
  -- the base demand
  have hDt0 : ∀ a, 0 ≤ DtOf res cb.extraD a := fun a => (hres.D_nonneg a).trans (le_max_left _ _)
  have hDtfit : ∀ a, KtaxF k * DtOf res cb.extraD a ≤
      Fm k * inp.mval V a inp.W_slot.toSet / (200 * k) := by
    intro a
    unfold DtOf
    rw [mul_max_of_nonneg _ _ hKpos.le]
    exact max_le (hres.D_fit a) (hcb.extra_le a)
  have hdem0 : ∀ a, 0 ≤ dem a := fun a => (hDt0 a).trans (le_demOf_D a)
  unfold signedStage
  refine (SpecDep.of_spec (readSlot_spec V inp w.X)).bind fun fX mX ⟨hfX, hmX⟩ => ?_
  refine (SpecDep.of_spec (readSlot_spec V inp w.Y)).bind fun fY mY ⟨hfY, hmY⟩ => ?_
  by_cases hbad : ∃ a, Fm k * r.full.sv a / (200 * k) <
      KtaxF k * |fX (inp.reader a) - fY (inp.reader a)|
  · rw [dite_eq_left hbad]
    refine .pure ⟨?_, excDisc_post hinp hr hw hfX hfY hbad.choose_spec⟩
    have h := le_budget_of_A hCw hinp (q := ((k + (mX + (mY + 0)) : ℕ) : ℝ)) (by
      have hkA := k_le_A hinp
      have hA1 := one_le_A hinp
      have : ((k + (mX + (mY + 0)) : ℕ) : ℝ) ≤ 3 * k := by
        have : k + (mX + (mY + 0)) ≤ 3 * k := by omega
        exact_mod_cast this
      linarith)
    linarith
  rw [dite_eq_right hbad]
  push Not at hbad
  set zR : Fin k → ℝ := fun a => fX (inp.reader a) - fY (inp.reader a) with hzR_def
  have hzR : ∀ a, zR a = inp.mval V a w.X.toSet - inp.mval V a w.Y.toSet := fun a => by
    simp only [zR, hfX a, hfY a]
  set Dt' := extDt inp res cb w.ro zR with hDt'_def
  set dem' := demOf st Dt' cb.aux_p with hdem'_def
  have hdemeq : ∀ a, dem' a = max (dem a)
      (if (OracleDensePrelim.linkGraph inp).Reachable a w.ro then |zR a| else 0) :=
    fun a => demOf_extDt st res cb w.ro zR a
  have hle : ∀ a, dem a ≤ dem' a := fun a => by rw [hdemeq a]; exact le_max_left _ _
  have hD' : ∀ i, res.D_tr i ≤ Dt' i := fun i => (le_max_left _ _).trans (le_max_left _ _)
  have hext0 : ∀ a, 0 ≤ (if (OracleDensePrelim.linkGraph inp).Reachable a w.ro then |zR a|
      else 0) := fun a => by split_ifs <;> simp
  have hDt'0 : ∀ a, 0 ≤ Dt' a := fun a => (hDt0 a).trans (le_max_left _ _)
  have hzfit : ∀ a, KtaxF k * |zR a| ≤ Fm k * inp.mval V a inp.W_slot.toSet / (200 * k) := by
    intro a; rw [← hr.sv_eq a]; exact hbad a
  have hDt'fit : ∀ a, KtaxF k * Dt' a ≤ Fm k * inp.mval V a inp.W_slot.toSet / (200 * k) := by
    intro a
    show KtaxF k * max (DtOf res cb.extraD a) _ ≤ _
    rw [mul_max_of_nonneg _ _ hKpos.le]
    refine max_le (hDtfit a) ?_
    split_ifs
    · exact hzfit a
    · rw [mul_zero]; exact div_nonneg (mul_nonneg (Fm_pos hk).le (hinp.mval_pos a).le)
        (by positivity)
  have hhost' : ∀ a, KtaxF k * dem' a ≤ inp.mval V a r.st.anchorHost.toSet := by
    intro a
    have hfit : KtaxF k * dem' a ≤ Fm k * inp.mval V a inp.W_slot.toSet / (200 * k) := by
      show KtaxF k * max (max (Dt' a) (st.bErr a)) (cb.aux_p a) ≤ _
      rw [mul_max_of_nonneg _ _ hKpos.le, mul_max_of_nonneg _ _ hKpos.le]
      exact max_le (max_le (hDt'fit a) (hh.same.bErr_fitOP' hr a)) (hcb.aux_le a)
    have hA := v2_anchor_val hinp hr a
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have hFW : 0 ≤ Fm k * inp.mval V a inp.W_slot.toSet :=
      mul_nonneg (Fm_pos hk).le (hinp.mval_pos a).le
    have : Fm k * inp.mval V a inp.W_slot.toSet / (200 * k) ≤
        99 / 100 * (Fm k * inp.mval V a inp.W_slot.toSet) := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    exact hfit.trans (this.trans hA)
  refine (SpecDep.of_spec (extMarks_spec (V := V) (inp := inp) r.st.anchorHost hKpos hdem0 hle hm
    hhost')).bind fun marks' mE ⟨⟨hm', hkeep, hmono⟩, hmE⟩ => ?_
  have hzero : ∀ a, ¬ 0 < dem a → marks a ≤ marks u₀ := by
    intro a ha
    rw [(hm a).2 ha]
    exact ((hm u₀).1 hpos).1
  obtain ⟨huf, hufpos, hufcase⟩ := final_attainer hk hu₀ hpos hle hkeep hmono hzero
  set uf := if marks' u₀ = marks' (topOf hk dem' marks') then u₀ else topOf hk dem' marks'
    with huf_def
  -- what the exchange needs of the final attainer
  have hreachf : (OracleDensePrelim.linkGraph inp).Reachable uf w.ro := by
    rcases hufcase with h | h
    · rw [h]; exact hw.reach
    · by_contra hn
      rw [hdemeq uf, ite_eq_right hn, max_eq_left (hdem0 uf)] at h
      exact lt_irrefl _ h
  have hsig : SigOK V inp r w.lay.rev dem' uf w zR := by
    refine ⟨hw.hne, hw.h₁, hw.h₂, hw.X_sub, hw.Y_sub, hw.eq, hzR, hreachf, ?_, ?_⟩
    · rcases hufcase with h | h
      · rw [h, hdemeq u₀, ite_eq_left hw.reach]
        refine max_le ?_ ?_
        · have := hw.le; rw [← hzR] at this; exact this
        · have := abs_nonneg (zR u₀); nlinarith
      · rw [hdemeq uf, ite_eq_left hreachf] at h ⊢
        have hmx : max (dem uf) |zR uf| = |zR uf| := by
          rcases max_choice (dem uf) |zR uf| with h' | h'
          · rw [h'] at h; exact absurd h (lt_irrefl _)
          · exact h'
        rw [hmx]
        have := abs_nonneg (zR uf); nlinarith
    · intro a ha
      rw [hdemeq a, ite_eq_left ha]
      exact le_max_right _ _
  refine (afterMarksF_spec hCw' hh hcb.aux_le hres hk hD' hDt'0 hDt'fit hm' w.lay.rev uf huf
    (fun _ => hufpos) (some (w, zR))
    (fun D hF hd hq => hcb.cal_spec dem' w.lay.rev uf D (fun a => le_demOf_aux a) hF hd hq) (fun h => by cases h)
    (fun h => by cases h)
    (fun w' zR' hsome D hF hfund => by
      cases hsome
      exact exchExit_spec hCw hh hfh.fine hfh.route hF hfund hsig)
    (k + (mX + (mY + mE))) (by omega)).mono fun out q ⟨hq, hpost⟩ => ⟨?_, hpost⟩
  have e : k + (mX + (mY + (mE + q))) = k + (mX + (mY + mE)) + q := by omega
  rw [e]; exact hq

-- [OracleDenseFinePayExits 4907]
/-- **Section F.5 after the probe, with the funded payments.** -/
theorem afterProbeF_spec (hCw : C_w_f5_probe ≤ C_w)
    (hh : RunHyp C_w j₀ V inp blk r st ext steps recut) (hfh : FineHyp V inp r st)
    {cb : FineCb n K k} (hcb : FineCb.Valid C_w j₀ V inp blk r st ext steps recut cb)
    {res : RecutProbeRes k} (hres : res.Valid V inp st ext (spareHost r) steps recut) :
    SpecDep V (fun out q => (q : ℝ) ≤ (10 / 64 : ℝ) * levelWorkBudget C_w K inp.j ∧
      AuditPost C_w V inp blk out) (afterProbeF inp r st steps recut cb res) := by
  have hinp := hh.inp_valid
  have hr := hh.ready
  have hk : 1 ≤ k := le_trans (by norm_num) hinp.two_le_k
  have hCw' : OracleDenseF5Recut.C_w_f5_recut ≤ C_w := by
    refine le_trans ?_ hCw
    unfold OracleDenseF5Recut.C_w_f5_recut C_w_f5_probe; norm_num
  have hKpos : 0 < KtaxF k := lt_of_lt_of_le one_pos (KtaxF_ge_one hk)
  have hDt0 : ∀ a, 0 ≤ DtOf res cb.extraD a := fun a => (hres.D_nonneg a).trans (le_max_left _ _)
  have hDtfit : ∀ a, KtaxF k * DtOf res cb.extraD a ≤
      Fm k * inp.mval V a inp.W_slot.toSet / (200 * k) := by
    intro a
    unfold DtOf
    rw [mul_max_of_nonneg _ _ hKpos.le]
    exact max_le (hres.D_fit a) (hcb.extra_le a)
  have hdem0 : ∀ a, 0 ≤ demF st res cb a := fun a => (hDt0 a).trans (le_demOf_D a)
  have hhost : ∀ a, KtaxF k * demF st res cb a ≤ inp.mval V a r.st.anchorHost.toSet := by
    intro a
    have hfit : KtaxF k * demF st res cb a ≤ Fm k * inp.mval V a inp.W_slot.toSet / (200 * k) := by
      show KtaxF k * max (max (DtOf res cb.extraD a) (st.bErr a)) (cb.aux_p a) ≤ _
      rw [mul_max_of_nonneg _ _ hKpos.le, mul_max_of_nonneg _ _ hKpos.le]
      exact max_le (max_le (hDtfit a) (hh.same.bErr_fitOP' hr a)) (hcb.aux_le a)
    have hA := v2_anchor_val hinp hr a
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have hFW : 0 ≤ Fm k * inp.mval V a inp.W_slot.toSet :=
      mul_nonneg (Fm_pos hk).le (hinp.mval_pos a).le
    have : Fm k * inp.mval V a inp.W_slot.toSet / (200 * k) ≤
        99 / 100 * (Fm k * inp.mval V a inp.W_slot.toSet) := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    exact hfit.trans (this.trans hA)
  unfold afterProbeF
  rw [dite_eq_left hk]
  refine (SpecDep.of_spec (markDem_spec V inp r.st.anchorHost hKpos.le hdem0 hhost)).bind
    fun marks m₀ ⟨hm, hm₀⟩ => ?_
  have hm₀' : ((m₀ : ℕ) : ℝ) ≤ k := by exact_mod_cast hm₀
  set u₀ := topOf hk (demF st res cb) marks with hu₀
  by_cases hsg : 0 < demF st res cb u₀ ∧ cb.aux_p u₀ ≠ demF st res cb u₀ ∧
      st.bErr u₀ ≠ demF st res cb u₀
  · rw [ite_eq_left hsg]
    have hDt : DtOf res cb.extraD u₀ = demF st res cb u₀ := by
      rcases demOf_cases (st := st) (Dt := DtOf res cb.extraD) (aux := cb.aux_p) u₀ with
        h | h | h
      · exact absurd h.symm hsg.2.1
      · exact absurd h.symm hsg.2.2
      · exact h.symm
    refine (signedStage_spec hCw hh hfh hcb hres hk hm rfl hsg.1 hDt).mono
      fun out q ⟨hq, hpost⟩ => ⟨?_, hpost⟩
    have : ((m₀ + q : ℕ) : ℝ) ≤ ((k + q : ℕ) : ℝ) := by exact_mod_cast Nat.add_le_add_right hm₀ q
    exact this.trans hq
  · rw [ite_eq_right hsg]
    have hupos : (∃ a, 0 < demF st res cb a) → 0 < demF st res cb u₀ := fun hex =>
      (topOf_spec hk _ marks hex).1
    refine (afterMarksF_spec hCw' hh hcb.aux_le hres hk (Dt := DtOf res cb.extraD)
      (fun i => le_max_left _ _) hDt0 hDtfit hm cb.defaultDst u₀ rfl hupos none
      (fun D hF hd hq => hcb.cal_spec _ cb.defaultDst u₀ D (fun a => le_demOf_aux a) hF hd hq)
      (fun _ D hF hfund hA => hcb.aux_spec res hres u₀ D hF hfund hA)
      (fun _ D hF hfund hA => by
        refine fitExit_spec hCw hh hfh.fine hF hfund ?_
        have hpos : 0 < demF st res cb u₀ := hfund.1
        have hA' : cb.aux_p u₀ ≠ demF st res cb u₀ := hA
        have hb : st.bErr u₀ = demF st res cb u₀ := by
          by_contra hb
          exact hsg ⟨hpos, hA', hb⟩
        show demF st res cb u₀ = _
        rcases hfh.fitB u₀ with h0 | h1
        · exfalso; rw [h0] at hb; rw [← hb] at hpos; exact lt_irrefl _ hpos
        · rw [← hb, h1])
      (fun _ _ h => by cases h) k (by omega)).mono fun out q ⟨hq, hpost⟩ => ⟨?_, hpost⟩
    have : ((m₀ + q : ℕ) : ℝ) ≤ ((k + q : ℕ) : ℝ) := by exact_mod_cast Nat.add_le_add_right hm₀ q
    exact this.trans hq

-- [OracleDenseFinePayExits 4987]
/-- **The fine runner meets its guarantee**: within `(16/64)` of the level budget, every outcome
has the guarantee of the audit, given the probe's hypotheses, the fine regime and valid
callbacks. -/
theorem runProbeAndF5Fine_spec (hCw : C_w_f5_probe ≤ C_w)
    (hh : RunHyp C_w j₀ V inp blk r st ext steps recut) (hfh : FineHyp V inp r st)
    {cb : FineCb n K k} (hcb : FineCb.Valid C_w j₀ V inp blk r st ext steps recut cb) :
    SpecDep V (fun out q => (q : ℝ) ≤ (16 / 64 : ℝ) * levelWorkBudget C_w K inp.j ∧
      AuditPost C_w V inp blk out) (runProbeAndF5Fine inp r st ext steps recut cb) := by
  have hB0 : 0 ≤ levelWorkBudget C_w K inp.j := levelWorkBudget_nonneg hh.hCw K inp.j
  unfold runProbeAndF5Fine
  refine (runF5RecutProbe_spec hCw hh.probeHyp).bind fun o m ⟨hm, hpost⟩ => ?_
  cases o with
  | inl out =>
      refine .pure ⟨?_, hpost⟩
      have : ((m + 0 : ℕ) : ℝ) = m := by simp
      rw [this]; linarith
  | inr res =>
      refine (afterProbeF_spec hCw hh hfh hcb hpost).mono fun out q ⟨hq, hout⟩ => ⟨?_, hout⟩
      push_cast
      linarith

end

/-! ## Part 3: The audit core on the trial

The audit core lifts the children's discrepancies, recuts both layouts and restores them. We want
it on the refined state of the trial. As in `OracleDenseFineRootTail`, the restorations read the
state's pieces, reserves and children, and their extended invariant comes from the children of the
state (`OracleDenseFineRootTail.recutCtxS`). The pieces of the trial are those of its layout data
and its backups. The backups are at most `10 m` further pieces, and the trial's leftover has at
most `10 m` more slots than the stock's, so the level's own pieces still fit `2000 m + 500`
(`ownPieces_layoutOP`, `frag2_exitOP`). -/

section
open LeanCubic.UpperBound.OracleDensePrelimV2
open LeanCubic.UpperBound
open LeanCubic.UpperBound.TrialToolkit
open LeanCubic.UpperBound.OracleDenseTypes
open LeanCubic.UpperBound.OracleDenseH1Recut
open LeanCubic.UpperBound.OracleDenseBlockPrelim
open Set MeasureTheory
open scoped BigOperators

open OracleDenseC2Prelim

variable {n k : ℕ} {P : StockParams (Fin k) (Fin k)}


-- [OracleDensePrelimV2 3318]
/-- **The runs of the level's own pieces** (Appendix H.1). Let the joint blocks be intervals of
the stock's order, at most `B_*` of them. The pieces that layout `a` places, together with further
grants `ex` made of one family cut consecutively in the stock's order (with exceptions `Ee`) and
further pieces `Xe`, satisfy the hypotheses `hPElen`, `hPEe` and `hPEruns` of
`denseGrantsFrag2_of_layout`, as long as `Ee` and `Xe` fit the remaining allowance. -/
theorem ownPieces_layoutOP {K j : ℕ} {β : Type*} [DecidableEq β] {blk : Fin k → β} (hk : 1 ≤ k)
    {B : EntranceBank n (Fin k)} {V : Fin n → CakeValuation} {ne : Bool} {L : LayV2 k P}
    (hL : LayOKX L B V ne) (hPk : P.k = k)
    (hpos : ∀ t, ((stockPos P t : Fin P.k) : ℕ) = (stockOrder k t : ℕ))
    (hbase : IsConsecutiveShellPartition hk (atom L.S .baseR)
      fun p => L.base ((stockOrder k).symm p))
    (a : Fin 2) (hsg : IsConsecutiveShellPartition hk (atom L.S (.sp (tI a)))
      fun i => L.sg a (shellTitle L.d i))
    (hdep : L.depT.length ≤ 614 * P.m + 24)
    (hB : (Finset.univ.image blk).card ≤ Bmax K) (hc : ContigBlk (blk ∘ (stockOrder k).symm))
    {Te : CakeSlot} {Fe : Fin k → CakeSlot} (hFe : IsConsecutiveShellPartition hk Te Fe)
    (Ee : Finset (Fin k)) (Xe : Fin k → List CakeSlot)
    (hpw : GrantsPW fun l => placedL L a l ++ (famGrants Fe (stockOrder k) Ee l ++ Xe l))
    (hbud : 1216 * P.m + 32 + Ee.card + ∑ l, (Xe l).length ≤ ownX K j) :
    ∃ eo : Fin k → ℕ,
      (∀ l, (placedL L a l).length + (famGrants Fe (stockOrder k) Ee l ++ Xe l).length ≤ P0 + eo l) ∧
      ∑ l, eo l ≤ ownX K j ∧
      blockRuns blk (fun l => placedL L a l ++ (famGrants Fe (stockOrder k) Ee l ++ Xe l)) ≤
        ownRuns K j := by
  classical
  have hS := hL.stock
  set σ := stockOrder k
  set ex : Fin k → List CakeSlot := fun l => famGrants Fe σ Ee l ++ Xe l with hexdef
  set p0 : Fin k → List CakeSlot := fun t => [L.base t]
  set p1 : Fin k → List CakeSlot := fun t => if t = L.d then [] else [L.sg a t]
  set p2 : Fin k → List CakeSlot := fun t =>
    if UnpromT L.S t then [atom L.S (.home t 0), atom L.S (.home t 1)] else []
  set p3 : Fin k → List CakeSlot := fun t => famGrants Fe σ Ee t
  set pX : Fin k → List CakeSlot := partX L a Xe
  have hperm : ∀ t, (placedL L a t ++ ex t).Perm (p0 t ++ (p1 t ++ (p2 t ++ (p3 t ++ pX t)))) :=
    fun t => pieces_perm L a ex Xe t _ rfl
  have hR := hpw.perm hperm
  obtain ⟨h0, h1r, -⟩ := hR.split
  obtain ⟨h1, h2r, -⟩ := h1r.split
  obtain ⟨h2, h3r, -⟩ := h2r.split
  obtain ⟨h3, hX, -⟩ := h3r.split
  -- the families
  have r0 : blockRuns blk p0 ≤ (Finset.univ.image blk).card := by
    have e : p0 = famGrants (fun p => L.base (σ.symm p)) σ ∅ := funext fun t =>
      (famGrants_base L.base t).symm
    have := blockRuns_famGrants_le hbase blk σ hc ∅
    rw [e]; simpa using this
  have r1 : blockRuns blk p1 ≤ (Finset.univ.image blk).card + 1 := by
    have e : p1 = famGrants (skipFam (fun i => L.sg a (shellTitle L.d i)) (σ L.d)) σ {σ L.d} :=
      funext fun t => (famGrants_shell (hk := hk) L.d (L.sg a) t).symm
    have := blockRuns_famGrants_le (skipFam_consec hsg (σ L.d)) blk σ hc {σ L.d}
    rw [e]; simpa using this
  have r2 : blockRuns blk p2 ≤ (Finset.univ.image blk).card + (promTitles L.S).card := by
    have hU : ∀ t, TK.slotListSet (p2 t) =
        TK.slotListSet (famGrants (pairSlot L.S hPk) σ ((promTitles L.S).image σ) t) := by
      intro t
      have hmem : σ t ∈ (promTitles L.S).image σ ↔ ¬ UnpromT L.S t := by
        simp [promTitles, σ]
      simp only [p2, famGrants]
      by_cases hu : UnpromT L.S t
      · rw [ite_eq_left hu, ite_eq_right (fun h => (hmem.mp h) hu), TK.slotListSet_singleton,
          ← homes_pairSlot hL.adj hPk hpos t]
        rw [TK.slotListSet_cons, TK.slotListSet_singleton]
        show (L.S.homeBackup (t, 0)).toSet ∪ (L.S.homeBackup (t, 1)).toSet = _
        rw [hS.hUnpromotedEq _ hu.1, hS.hUnpromotedEq _ hu.2]
      · rw [ite_eq_right hu, ite_eq_left (hmem.mpr hu)]
    have e : blockRuns blk p2 =
        blockRuns blk (famGrants (pairSlot L.S hPk) σ ((promTitles L.S).image σ)) :=
      blockRuns_congr blk fun b => by simp only [grantUnion, hU]
    have := blockRuns_famGrants_le (pairSlot_consec hL.adj hPk hk) blk σ hc
      ((promTitles L.S).image σ)
    rw [e]
    exact this.trans (Nat.add_le_add_left Finset.card_image_le _)
  have r3 : blockRuns blk p3 ≤ (Finset.univ.image blk).card + Ee.card :=
    blockRuns_famGrants_le hFe blk σ hc Ee
  have rX : blockRuns blk pX ≤ ∑ t, (pX t).length := blockRuns_le_length blk hX
  have hsX : ∑ t, (pX t).length ≤ 7 + L.depT.length + 2 * (promTitles L.S).card +
      2 * L.S.numForeground + ∑ t, (Xe t).length := sum_partX_le L a Xe
  have hprom := card_promTitles_le hS
  have hnf := nf_le_m hS
  -- the sums
  have hruns : blockRuns blk (fun l => placedL L a l ++ ex l) ≤
      blockRuns blk p0 + (blockRuns blk p1 + (blockRuns blk p2 + (blockRuns blk p3 +
        blockRuns blk pX))) := by
    rw [blockRuns_perm blk hperm]
    have a0 := blockRuns_append_le blk hR
    have a1 := blockRuns_append_le blk h1r
    have a2 := blockRuns_append_le blk h2r
    have a3 := blockRuns_append_le blk h3r
    omega
  refine ⟨fun t => (pX t).length, fun l => ?_, ?_, ?_⟩
  · have hl : (placedL L a l).length + (ex l).length = (p0 l).length + ((p1 l).length +
        ((p2 l).length + ((p3 l).length + (pX l).length))) := by
      have := (hperm l).length_eq
      simpa only [List.length_append] using this
    have hp1 : (p1 l).length ≤ 1 := by simp only [p1]; split_ifs <;> simp
    have hp2 : (p2 l).length ≤ 2 := by simp only [p2]; split_ifs <;> simp
    have hp3 : (p3 l).length ≤ 1 := famGrants_length_le Fe σ Ee l
    have hp0 : (p0 l).length = 1 := rfl
    show (placedL L a l).length + (ex l).length ≤ P0 + (pX l).length
    unfold P0
    omega
  · show ∑ t, (pX t).length ≤ ownX K j
    omega
  · have hB4 : 4 * (Finset.univ.image blk).card ≤ 16 * (Bmax K + 1) := by
      have := Nat.mul_le_mul_left 4 hB
      generalize Bmax K = Bm at this ⊢
      omega
    show blockRuns blk (fun l => placedL L a l ++ ex l) ≤ ownRuns K j
    unfold ownRuns
    generalize Bmax K = Bm at hB4 ⊢
    generalize ownX K j = X at hbud ⊢
    omega

end



section CoreOP

open OracleDenseC2Prelim
open LeanCubic.UpperBound.OracleDenseFinePrelim (PayFam payFam_nil grantsPW_replace
  grantsPW_append_empties lastE0 sum_lastE0 e0 e0_toSet frag2_of_equiv)
open LeanCubic.UpperBound.OracleDenseAuditF5 (ypow)
open LeanCubic.UpperBound.OracleDenseAuditG3 (titleReaders outGrants DenseAuditExtValid listGrants)
open LeanCubic.UpperBound.OracleDenseG3F5Bridge (liftRecordDiscrepancy layReserve)
open LeanCubic.UpperBound.OracleDenseF1Transfer (intactGrants)
open LeanCubic.UpperBound.OracleDenseF1Complete
open LeanCubic.UpperBound.OracleDenseF5ProbeBridge (SamePhys)
open LeanCubic.UpperBound.OracleDenseFineRootTail (Coarse recutCtxS stHandOff)

variable {n K k : ℕ} {C_w : ℝ} {j₀ : ℕ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k}

/-- **The grants of a restored layout of the trial satisfy the extended invariant.** The layout's
pieces, the recut grants of a child, further pieces `Xe` (at most `774 m + 467` of them) and a
payment `pay` that is one family in the stock's order satisfy `DenseGrantsFrag2` at level `j`,
whenever they are disjoint. -/
theorem frag2_exitOP (hinp : inp.Valid j₀ V) (hdense : inp.j ≤ GlobalComplexity.levelsH K)
    {β : Type*} [DecidableEq β] {blk : Fin k → β}
    (hB : (Finset.univ.image blk).card ≤ Bmax K) (hc : ContigBlk (blk ∘ (stockOrder k).symm))
    {r : PrelimV2Ready n K k} (hr : r.ValidOP j₀ V inp) (a : Fin 2)
    {child : EnclosedLevelInput n K k} {recut Xe : Fin k → List CakeSlot}
    (hctx : OracleDenseFinePrelim.RecutCtx C_w j₀ V inp blk child recut)
    (hXe : ∑ l, (Xe l).length ≤ 774 * GlobalComplexity.stockM K inp.j + 467)
    (hk : 1 ≤ k) {pay : Fin k → List CakeSlot} (hpay : PayFam hk (stockOrder k) pay)
    (hpw : GrantsPW fun l => ((r.st.layout a).placed l ++ (recut l ++ Xe l)) ++ pay l) :
    DenseGrantsFrag2 K inp.j inp.G inp.reader blk
      (fun l => ((r.st.layout a).placed l ++ (recut l ++ Xe l)) ++ pay l) := by
  set Xp : Fin k → List CakeSlot := fun l => pubOf r l ++ Xe l with hXp
  have hperm0 : ∀ l, (((r.st.layout a).placed l ++ (recut l ++ Xe l)) ++ pay l).Perm
      ((placedL r.lay a l ++ (recut l ++ Xp l)) ++ pay l) := by
    intro l
    rw [hr.placed_eq a l, ← Multiset.coe_eq_coe]
    simp only [hXp, ← Multiset.coe_add]
    abel
  have hpw0 := hpw.perm hperm0
  refine OracleDenseF5Recut.frag2_perm ?_ hperm0
  obtain ⟨X, F, hF, hset, hlen⟩ := hpay
  set L' := r.lay with hL'
  set σ := stockOrder k
  set ex : Fin k → List CakeSlot := fun l => famGrants F σ ∅ l ++ (Xp l ++ lastE0 k l) with hex
  have hfam : ∀ l, famGrants F σ ∅ l = [F (σ l)] := fun l => by simp [famGrants]
  have hpw1 : GrantsPW fun l => (placedL L' a l ++ (recut l ++ Xp l)) ++ [F (σ l)] :=
    grantsPW_replace hpw0 fun l => (hset l).symm
  have hpw2 : GrantsPW fun l => ((placedL L' a l ++ (recut l ++ Xp l)) ++ [F (σ l)]) ++ lastE0 k l :=
    grantsPW_append_empties hpw1 fun l T hT => by
      unfold lastE0 at hT
      split_ifs at hT
      · rw [List.mem_singleton.mp hT]; exact e0_toSet
      · simp at hT
  have hpwg' : GrantsPW fun l => placedL L' a l ++ (recut l ++ ex l) := by
    refine hpw2.perm fun l => ?_
    simp only [hex, hfam, List.append_assoc]
    rw [← Multiset.coe_eq_coe]
    simp only [← Multiset.coe_add, ← Multiset.cons_coe, ← Multiset.singleton_add, Multiset.coe_nil,
      add_zero]
    abel
  have hpwPE : GrantsPW fun l => placedL L' a l ++ (famGrants F σ ∅ l ++ (Xp l ++ lastE0 k l)) :=
    grantsPW_drop_mid (A := placedL L' a) (B := recut) (C := ex) (by
      refine hpwg'.perm fun l => ?_
      rfl)
  have hm : r.P.m = GlobalComplexity.stockM K inp.j := hr.P_m
  have hX : ownX K inp.j = 2000 * GlobalComplexity.stockM K inp.j + 500 := by
    unfold ownX; rw [min_eq_left hdense]
  have hd : r.lay.d = depot₀ inp := hr.lay_d
  have hsg : IsConsecutiveShellPartition hk (atom L'.S (.sp (tI a)))
      fun i => L'.sg a (shellTitle L'.d i) := by
    show IsConsecutiveShellPartition hk (atom r.lay.S (.sp (tI a)))
      fun i => r.lay.sg a (shellTitle r.lay.d i)
    rw [hd]; exact (hr.shells a).2 hk
  have hE0 := sum_lastE0 k
  have hpub := hr.pub_len
  obtain ⟨eo, hPElen, hPEe, hPEruns⟩ := ownPieces_layoutOP (K := K) (j := inp.j) hk
    hr.lay_ok hr.P_k hr.pos_eq (hr.base_raw hk) a hsg hr.depT_len
    hB hc hF ∅ (fun l => Xp l ++ lastE0 k l) hpwPE (by
      rw [hX, hm, Finset.card_empty]
      have : ∑ l, (Xp l ++ lastE0 k l).length =
          ∑ l, (pubOf r l).length + ∑ l, (Xe l).length + ∑ l, (lastE0 k l).length := by
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]; simp [hXp, add_assoc]
      rw [this]
      rw [hm] at hpub
      omega)
  obtain ⟨s, rest, hrec, hshr, hfr, hpost⟩ := hctx.steps
  have hmain := denseGrantsFrag2_of_layout hinp hdense hctx.child_valid hctx.child_j hctx.child_G
    hctx.coarse hrec hshr blk hfr hpost (placedL L' a) ex hpwg' eo hPElen hPEe hPEruns
  refine frag2_of_equiv hmain (fun l => ?_) (fun l => ?_)
  · have h0 : TK.slotListSet (lastE0 k l) = ∅ := by
      unfold lastE0; split_ifs
      · rw [TK.slotListSet_singleton, e0_toSet]
      · rw [TK.slotListSet_nil]
    simp only [hex, hfam, TK.slotListSet_append, TK.slotListSet_singleton, h0, Set.union_empty,
      hset]
    ac_rfl
  · have h1 := hlen l
    simp only [hex, hfam, List.length_append, List.length_singleton]
    have h2 : (lastE0 k l).length = if (σ l).val = k - 1 then 1 else 0 := by
      unfold lastE0; split_ifs <;> simp
    omega

/-- **A restored layout of the trial satisfies the extended invariant.** -/
theorem frag2_restoreOP (hinp : inp.Valid j₀ V) (hdense : inp.j ≤ GlobalComplexity.levelsH K)
    {β : Type*} [DecidableEq β] {blk : Fin k → β}
    (hB : (Finset.univ.image blk).card ≤ Bmax K) (hc : ContigBlk (blk ∘ (stockOrder k).symm))
    {r : PrelimV2Ready n K k} (hr : r.ValidOP j₀ V inp) (a : Fin 2)
    {child : EnclosedLevelInput n K k} {recut : Fin k → List CakeSlot}
    (hctx : OracleDenseFinePrelim.RecutCtx C_w j₀ V inp blk child recut)
    (hk : 1 ≤ k) {ex : Fin k → List CakeSlot} (hex : ExShape hk (stockOrder k) ex)
    (hpw : GrantsPW fun l => (r.st.layout a).placed l ++ (recut l ++ ex l)) :
    DenseGrantsFrag2 K inp.j inp.G inp.reader blk
      fun l => (r.st.layout a).placed l ++ (recut l ++ ex l) := by
  obtain ⟨fam, extra, hfe, hfam, hextra⟩ := hex
  have hpay : PayFam hk (stockOrder k) fam := by
    rcases hfam with h0 | ⟨Cs, sub, hsub, hf⟩
    · have e : fam = fun _ => [] := funext h0
      rw [e]; exact payFam_nil hk
    · exact ⟨Cs, sub, hsub, fun l => by rw [hf l, TK.slotListSet_singleton],
        fun l => by rw [hf l]; simp⟩
  have hperm : ∀ l, ((r.st.layout a).placed l ++ (recut l ++ ex l)).Perm
      (((r.st.layout a).placed l ++ (recut l ++ extra l)) ++ fam l) := by
    intro l
    rw [hfe l, ← Multiset.coe_eq_coe]
    simp only [← Multiset.coe_add]
    abel
  have hpw' := hpw.perm hperm
  have hXe : ∑ l, (extra l).length ≤ 774 * GlobalComplexity.stockM K inp.j + 467 := by omega
  have hmain := frag2_exitOP hinp hdense hB hc hr a hctx hXe hk hpay hpw'
  exact frag2_of_equiv hmain (fun l => OracleDenseAuditG3.slotListSet_perm (hperm l))
    (fun l => (hperm l).length_eq.le)

/-- **The intact grants of a state with the trial's pieces satisfy the extended invariant.** -/
theorem frag2_intactOP (hinp : inp.Valid j₀ V) (hdense : inp.j ≤ GlobalComplexity.levelsH K)
    {β : Type*} [DecidableEq β] {blk : Fin k → β}
    (hB : (Finset.univ.image blk).card ≤ Bmax K) (hc : ContigBlk (blk ∘ (stockOrder k).symm))
    {r : PrelimV2Ready n K k} (hr : r.ValidOP j₀ V inp) {st : DensePrelimState n K k}
    (hst : st.Valid j₀ V inp) (hsame : SamePhys r st) (hco : Coarse inp st)
    {steps : Fin 2 → List (ChildStep n K k)} (hch : ChildrenOK C_w j₀ V inp blk st steps)
    (a : Fin 2) {recut : Fin k → List CakeSlot} (hok : RecutOK V st blk a (steps a) recut) :
    DenseGrantsFrag2 K inp.j inp.G inp.reader blk (intactGrants st a recut) := by
  have hk : 1 ≤ k := le_trans (by norm_num) hinp.two_le_k
  have hpw := recut_grantsPW hst (hch.record a) hok
  rw [hsame.placed a] at hpw
  have hpw' : GrantsPW fun l => (r.st.layout a).placed l ++ (recut l ++ []) := by
    refine hpw.perm fun l => ?_; simp
  have h := frag2_restoreOP hinp hdense hB hc hr a (recutCtxS hst hco hch a hok) hk
    (exShape_nil hk (stockOrder k)) hpw'
  have e : intactGrants st a recut = fun l => (r.st.layout a).placed l ++ (recut l ++ []) := by
    funext l; simp [intactGrants, hsame.placed a]
  rw [e]; exact h

/-- **The restoration of a layout of the trial asks at most `22300 A_{j-1}` queries.** -/
lemma settleRecutOP_cost_le (hinp : inp.Valid j₀ V) (hdense : inp.j ≤ GlobalComplexity.levelsH K)
    {β : Type*} [DecidableEq β] {blk : Fin k → β}
    (hB : (Finset.univ.image blk).card ≤ Bmax K) (hc : ContigBlk (blk ∘ (stockOrder k).symm))
    {r : PrelimV2Ready n K k} (hr : r.ValidOP j₀ V inp) {st : DensePrelimState n K k}
    (hst : st.Valid j₀ V inp) (hsame : SamePhys r st) (hco : Coarse inp st)
    {steps : Fin 2 → List (ChildStep n K k)}
    (hch : ChildrenOK C_w j₀ V inp blk st steps) (a : Fin 2)
    {recut : Fin k → List CakeSlot} (hok : RecutOK V st blk a (steps a) recut) :
    ((restoreReadSum inp (keptHeld (steps a)).length recut +
      (4 * k + 2 * inp.activeEdges.card + 1) : ℕ) : ℝ) ≤
      22300 * GlobalComplexity.budgetA K (inp.j - 1) := by
  set A := GlobalComplexity.budgetA K (inp.j - 1) with hAdef
  have hA1 := one_le_A hinp
  have hkA := k_le_A hinp
  have hact := active_le_A hinp
  have hk : 1 ≤ k := le_trans (by norm_num) hinp.two_le_k
  have hpw := recut_grantsPW hst (hch.record a) hok
  rw [hsame.placed a] at hpw
  have hpw' : GrantsPW fun l => (r.st.layout a).placed l ++ (recut l ++ []) := by
    refine hpw.perm fun l => ?_; simp
  have hfrag : DenseGrantsFrag2 K inp.j inp.G inp.reader blk
      (fun l => (r.st.layout a).placed l ++ (recut l ++ [])) :=
    frag2_restoreOP hinp hdense hB hc hr a (recutCtxS hst hco hch a hok) hk
      (exShape_nil hk (stockOrder k)) hpw'
  have hread := sum_titleReaders_le_of_frag2 hinp hfrag
  have hsum : ∑ l, (recut l).length * (titleReaders inp l).card ≤
      ∑ l, ((r.st.layout a).placed l ++ (recut l ++ [])).length * (titleReaders inp l).card := by
    refine Finset.sum_le_sum fun l _ => Nat.mul_le_mul_right _ ?_
    simp
  have hsumR : ((∑ l, (recut l).length * (titleReaders inp l).card : ℕ) : ℝ) ≤ 21002 * A := by
    have h1 : ((∑ l, (recut l).length * (titleReaders inp l).card : ℕ) : ℝ) ≤
        ((∑ l, ((r.st.layout a).placed l ++ (recut l ++ [])).length *
          (titleReaders inp l).card : ℕ) : ℝ) := by exact_mod_cast hsum
    have : (Dcoef + 10002) * A = 21002 * A := by unfold Dcoef; ring
    linarith
  have hH : (keptHeld (steps a)).length ≤ divSlotCap K (inp.j + 1) :=
    keptHeld_length_le (le_trans (by norm_num) (hundred_le_divSlotCap K _)) (hch.Elen a)
  have hHk : (((keptHeld (steps a)).length * k : ℕ) : ℝ) ≤ A := by
    have h1 := k_mul_divSlotCap_le hinp.K_cutoff hinp.k_le (j := inp.j)
      (le_trans hdense (Nat.le_succ _))
    have h2 : divSlotCap K (inp.j + 1) ≤ divSlotCap K inp.j := by
      have := divSlotCap_step (K := K) (j := inp.j) hdense
      omega
    have h3 : (keptHeld (steps a)).length * k ≤ 2 * k * (divSlotCap K inp.j + 1) := by
      have := Nat.mul_le_mul_right k (hH.trans h2)
      nlinarith
    have h3R : (((keptHeld (steps a)).length * k : ℕ) : ℝ) ≤
        ((2 * k * (divSlotCap K inp.j + 1) : ℕ) : ℝ) := by exact_mod_cast h3
    linarith
  unfold restoreReadSum
  push_cast
  push_cast at hHk hsumR
  nlinarith

/-- **A restored layout of the trial has the guarantee of the audit.** -/
theorem settleRecutOP_spec (hCw : 0 ≤ C_w) (hinp : inp.Valid j₀ V)
    (hdense : inp.j ≤ GlobalComplexity.levelsH K)
    {β : Type*} [DecidableEq β] {blk : Fin k → β}
    (hB : (Finset.univ.image blk).card ≤ Bmax K) (hc : ContigBlk (blk ∘ (stockOrder k).symm))
    {r : PrelimV2Ready n K k} (hr : r.ValidOP j₀ V inp) {st : DensePrelimState n K k}
    (hst : st.Valid j₀ V inp) {ext : OracleDenseAuditG3.DenseAuditExtData n K k}
    (hext : DenseAuditExtValid j₀ V inp st ext) (hsame : SamePhys r st) (hco : Coarse inp st)
    {steps : Fin 2 → List (ChildStep n K k)}
    (hch : ChildrenOK C_w j₀ V inp blk st steps) (a : Fin 2)
    {recut : Fin k → List CakeSlot} (hok : RecutOK V st blk a (steps a) recut) :
    SpecDep V (fun o q => (q : ℝ) ≤ 22300 * GlobalComplexity.budgetA K (inp.j - 1) ∧
      (∀ out, o = some out → AuditPost C_w V inp blk out) ∧
      (o = none → KeepFails V inp st a (steps a) recut))
      (settleRecut inp st ext (stockOrder k) a (steps a) recut) := by
  have hk : 1 ≤ k := le_trans (by norm_num) hinp.two_le_k
  have hres : ∀ a, (st.layout a).reserve.length ≤ 1 := by
    intro a; rw [hsame.reserve a, hr.reserve_eq a]; split_ifs <;> simp
  have hcost := settleRecutOP_cost_le hinp hdense hB hc hr hst hsame hco hch a hok
  have hmain := settleRecut_spec hCw hinp hdense hst hext a (hres a) hk
    (stockOrder k) (hch.record a) hok.1
  have hnone : RWTree.Spec V (fun o => o = none → KeepFails V inp st a (steps a) recut)
      (restoreReadSum inp (keptHeld (steps a)).length recut +
        (4 * k + 2 * inp.activeEdges.card + 1))
      (settleRecut inp st ext (stockOrder k) a (steps a) recut) := by
    by_cases h : KeepFails V inp st a (steps a) recut
    · refine hmain.mono_post ?_
      intro _ _ _
      exact h
    · unfold KeepFails at h
      push Not at h
      obtain ⟨t, p, ht, hp, hbank, hkeep⟩ := h
      have hR := recut_restoreHyp hCw hinp hst hext a (hres a) (hch.record a) ht
        hp (hok.1 t ht)
      have hh : keptHeld (steps a) = p.held := by
        unfold keptHeld; rw [ht]; dsimp only; rw [hp]
      rw [hh]
      unfold settleRecut
      rw [ht]
      dsimp only
      rw [hp]
      exact (restoreAndSettleOrd_isSome hinp hdense (stockOrder k) hR hbank hkeep).mono_post
        fun o ho hn => by rw [hn] at ho; cases ho
  refine (SpecDep.of_spec (OracleDenseNarrowPay.spec_and hmain hnone)).mono
    fun o q ⟨⟨ho, hkf⟩, hq⟩ => ⟨?_, fun out hout => ?_, hkf⟩
  · exact le_trans (by exact_mod_cast hq) hcost
  · obtain ⟨hsem, ⟨ex, hg, hex⟩, hE⟩ := ho out hout
    have hfun : outGrants out = fun l => (r.st.layout a).placed l ++ (recut l ++ ex l) :=
      funext fun l => by rw [hg l]; simp [intactGrants, hsame.placed a]
    have hpw := grantsPW_outGrants hsem
    rw [hfun] at hpw
    refine ⟨hsem, ?_, fun acct kind h => ?_⟩
    · unfold DenseOutFrag2
      rw [hfun]
      exact frag2_restoreOP hinp hdense hB hc hr a (recutCtxS hst hco hch a hok) hk hex hpw
    · have h1 := hE acct kind h
      have h2 : (keptHeld (steps a)).length ≤ divSlotCap K (inp.j + 1) :=
        keptHeld_length_le (le_trans (by norm_num) (hundred_le_divSlotCap K _)) (hch.Elen a)
      have h3 := three_mul_succ_divSlotCap_le (K := K) hdense
      have h4 : 3 * ((keptHeld (steps a)).length + 1) ≤ 3 * (divSlotCap K (inp.j + 1) + 1) := by
        omega
      omega

/-- **The stages of the audit on a state with the trial's pieces.** -/
theorem runDenseF1CoreOP_spec (hCw : 0 ≤ C_w) (hinp : inp.Valid j₀ V)
    (hdense : inp.j ≤ GlobalComplexity.levelsH K)
    {β : Type*} [DecidableEq β] {blk : Fin k → β}
    (hB : (Finset.univ.image blk).card ≤ Bmax K) (hc : ContigBlk (blk ∘ (stockOrder k).symm))
    {r : PrelimV2Ready n K k} (hr : r.ValidOP j₀ V inp) {st : DensePrelimState n K k}
    (hst : st.Valid j₀ V inp) {ext : OracleDenseAuditG3.DenseAuditExtData n K k}
    (hext : DenseAuditExtValid j₀ V inp st ext) (hsame : SamePhys r st) (hco : Coarse inp st)
    (first : Fin 2)
    (handoff : (Fin 2 → Fin k → List CakeSlot) → RWTree n (EnclosedLevelOutcome k))
    {steps : Fin 2 → List (ChildStep n K k)} (hch : ChildrenOK C_w j₀ V inp blk st steps) :
    SpecDep V (fun o q => (q : ℝ) ≤ 45000 * GlobalComplexity.budgetA K (inp.j - 1) ∧
      CorePost C_w V inp blk (stHandOff st ext first handoff) steps o)
      (runDenseF1Core inp (stHandOff st ext first handoff) blk steps) := by
  set ho := stHandOff st ext first handoff with hho
  set A := GlobalComplexity.budgetA K (inp.j - 1) with hAdef
  have hA1 := one_le_A hinp
  have hst' : ho.st.Valid j₀ V inp := hst
  have hext' : DenseAuditExtValid j₀ V inp ho.st ho.ext := hext
  have hch' : ChildrenOK C_w j₀ V inp blk ho.st steps := hch
  have hrecut : SpecDep V (fun recut q => (q : ℝ) ≤ 30 * A ∧
      ∀ a, RecutOK V ho.st blk a (steps a) (recut a))
      (runFin 2 fun a => recutLayout ho.st blk a (steps a)) := by
    have hs := spec_runFin (V := V) 2 (fun a r => RecutOK V ho.st blk a (steps a) r)
      (fun a => recutCost (ho.st.layout a).child.G (ho.st.layout a).child.reader blk
        (listGrants (steps a)))
      (fun a => recutLayout ho.st blk a (steps a)) (fun a => recutLayout_spec blk a (hch'.record a))
    refine (SpecDep.of_spec hs).mono fun recut q ⟨hr', hq⟩ => ⟨?_, hr'⟩
    have h0 := recutLayout_cost_le hinp hdense hst' 0 blk (hch'.record 0) (hch'.frag 0)
    have h1 := recutLayout_cost_le hinp hdense hst' 1 blk (hch'.record 1) (hch'.frag 1)
    have hqR : (q : ℝ) ≤ ((∑ a : Fin 2, recutCost (ho.st.layout a).child.G
        (ho.st.layout a).child.reader blk (listGrants (steps a)) : ℕ) : ℝ) := by
      exact_mod_cast hq
    rw [Fin.sum_univ_two] at hqR
    push_cast at hqR
    linarith
  have hset : ∀ a {recut : Fin k → List CakeSlot}, RecutOK V ho.st blk a (steps a) recut →
      SpecDep V (fun o q => (q : ℝ) ≤ 22300 * A ∧
        (∀ out, o = some out → AuditPost C_w V inp blk out) ∧
        (o = none → KeepFails V inp ho.st a (steps a) recut))
        (settleRecut inp ho.st ho.ext ho.stockOrd a (steps a) recut) :=
    fun a _ hok => settleRecutOP_spec hCw hinp hdense hB hc hr hst hext hsame hco hch a hok
  unfold runDenseF1Core
  refine (lift_post hinp hst' hext' blk 0 (hch'.record 0)).bind fun o₀ m₀ ⟨hm₀, ho₀, hn₀⟩ => ?_
  rcases o₀ with _ | out
  · refine (lift_post hinp hst' hext' blk 1 (hch'.record 1)).bind fun o₁ m₁ ⟨hm₁, ho₁, hn₁⟩ => ?_
    rcases o₁ with _ | out
    · refine hrecut.bind fun recut m₂ ⟨hm₂, hok⟩ => ?_
      refine (hset ho.first (hok ho.first)).bind fun r₁ m₃ ⟨hm₃, hr₁, hf₁⟩ => ?_
      rcases r₁ with _ | out
      · refine (hset ho.first.rev (hok ho.first.rev)).map fun r₂ m₄ ⟨hm₄, hr₂, hf₂⟩ => ?_
        rcases r₂ with _ | out
        · refine ⟨?_, fun a => ⟨hok a, ?_, ?_⟩⟩
          · push_cast
            linarith
          · fin_cases a
            · exact hn₀ rfl
            · exact hn₁ rfl
          · rcases fin2_eq_or_rev a ho.first with rfl | rfl
            · exact hf₁ rfl
            · exact hf₂ rfl
        · refine ⟨?_, hr₂ out rfl⟩
          push_cast
          linarith
      · refine .pure ⟨?_, hr₁ out rfl⟩
        push_cast
        linarith
    · refine .pure ⟨?_, ho₁ out rfl⟩
      push_cast
      linarith
  · refine .pure ⟨?_, ho₀ out rfl⟩
    push_cast
    linarith

end CoreOP


/-! ## Part 4: The trial as a ready hand-off

We record the trial as a ready hand-off of version 2 (`rOP`): its state, audit extension and
records, the trial's layout data over the stage's parameters, and the readings and calibration of
the ready hand-off. Two facts of the trial are not recorded in `OPTrialOut.Valid`: the state and
the extension are assembled from the two layout records, and the records are valid. We read them
off the trial's leaves (`leavesV_rootOPTrial`). With them, the trial meets `ValidOP`
(`rOP_valid`), `ZeroMErrHyp` (`zeroMErrHyp_rOP`) and links every row to its child's representative
(`childLink_rOP`). -/

section TrialReady

open OracleDenseC2Prelim OracleDensePrelim OracleDensePrelimFull OracleDenseStockPrelim
open LeanCubic.UpperBound.OracleDenseFineRootOP
open LeanCubic.UpperBound.OracleDenseFinePrelim (FinePrelimReady)
open LeanCubic.UpperBound.OracleDenseFineRootComplete (OPReg AuxAllBig)
open LeanCubic.UpperBound.OracleDenseMasterV3 (LeavesV leavesV_layoutTree specDep_and_leavesV)

variable {n K k : ℕ}

/-- The layout data of the trial. -/
noncomputable def layT (inp : EnclosedLevelInput n K k) (r : FinePrelimReady n K k)
    (s₀ : Fin r.v2.lay.S.numForeground) (J : Finset (Fin k)) (hk : 1 ≤ k) (X : OPTrialOut n K k) :
    LayV2 k (stockP inp hk) :=
  layOP inp hk r.v2.full.sv (stockOf inp r hk) r.v2.lay.sg X.base (rootSite inp r s₀ J) X.depT J
    (opHead inp J)

/-- **The trial as a ready hand-off of version 2.** -/
noncomputable def rOP (inp : EnclosedLevelInput n K k) (r : FinePrelimReady n K k)
    (s₀ : Fin r.v2.lay.S.numForeground) (J : Finset (Fin k)) (hk : 1 ≤ k) (X : OPTrialOut n K k) :
    PrelimV2Ready n K k where
  st := X.st
  ext := X.ext
  «meta» := r.v2.«meta»
  P := stockP inp hk
  lay := layT inp r s₀ J hk X
  full := X.full
  lays := X.lays
  fgRead := r.v2.fgRead
  zHost := r.v2.zHost
  cal := r.v2.cal

/-- **What the trial's leaves record**: the enriched state is that of the trial's layout data, the
state and the audit extension are assembled from the two layout records, and the records are valid
when the working slots are positive. -/
def TrialLeaf (V : Fin n → CakeValuation) (inp : EnclosedLevelInput n K k)
    (r : FinePrelimReady n K k) (s₀ : Fin r.v2.lay.S.numForeground) (J : Finset (Fin k)) :
    EnclosedLevelOutcome k ⊕ OPTrialOut n K k → Prop
  | .inl _ => True
  | .inr X => ∀ hk : 1 ≤ k, (∃ vWs, X.full = mkFullOP inp hk r.v2.full.sv (stockOf inp r hk)
        r.v2.lay.sg X.base (rootSite inp r s₀ J) X.depT J (opHead inp J) vWs) ∧
      X.st = mkStockState inp X.full X.lays ∧
      X.ext = mkExtV2 inp X.full X.lays (g3Kind (stockOf inp r hk).kind)
        (armPairs (stockOf inp r hk)) (r.v2.cal.map (·.Z)) (depot₀ inp) ∧
      ((∀ a i, 0 < (V (inp.reader i)).val (X.full.st.layout a).child.W_slot.toSet) →
        LaysValid V inp X.full X.lays)

variable {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k}

lemma leavesV_opAfter (hk : 1 ≤ k) (sv : Fin k → ℝ) (S : PreparedStock (stockP inp hk))
    (sg : Fin 2 → Fin k → CakeSlot) (site : Fin S.numForeground → Fin 2 → Fin k)
    (calib : Option CakeSlot) (J : Finset (Fin k)) (h₀ : Fin k) (base : Fin k → CakeSlot)
    (depT : List (CakeSlot × ℝ)) (vWs : Fin 2 → ℝ) :
    LeavesV V (fun X : OPTrialOut n K k =>
        X.full = mkFullOP inp hk sv S sg base site depT J h₀ vWs ∧ X.base = base ∧
        X.depT = depT ∧ X.st = mkStockState inp X.full X.lays ∧
        X.ext = mkExtV2 inp X.full X.lays (g3Kind S.kind) (armPairs S) calib (depot₀ inp) ∧
        ((∀ a i, 0 < (V (inp.reader i)).val (X.full.st.layout a).child.W_slot.toSet) →
          LaysValid V inp X.full X.lays))
      (opAfter inp hk sv S sg site calib J h₀ base depT vWs) := by
  unfold opAfter
  refine (leavesV_layoutTree _ _ _ _).bind fun R0 hR0 =>
    (leavesV_layoutTree _ _ _ _).map fun R1 hR1 => ⟨rfl, rfl, rfl, rfl, rfl, fun hW a => ?_⟩
  fin_cases a
  · exact hR0 (hW 0)
  · exact hR1 (hW 1)

/-- **The leaves of the root trial** record what `TrialLeaf` says. -/
lemma leavesV_rootOPTrial (r : FinePrelimReady n K k) (s₀ : Fin r.v2.lay.S.numForeground)
    (J : Finset (Fin k)) :
    LeavesV V (TrialLeaf V inp r s₀ J) (rootOPTrial inp r s₀ J) := by
  unfold rootOPTrial
  split_ifs with hk
  · unfold opTrial
    refine (LeavesV.triv _).bind fun _ _ => (LeavesV.triv _).bind fun baseC _ =>
      (LeavesV.triv _).bind fun res _ => ?_
    cases res with
    | some τ => exact .pure trivial
    | none =>
        refine (LeavesV.triv _).bind fun vWs _ => (leavesV_opAfter hk _ _ _ _ _ _ _ _ _ _).map
          fun X hX hk' => ?_
        obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hX
        refine ⟨⟨vWs, ?_⟩, h4, h5, h6⟩
        rw [h1, h2, h3]
  · exact .pure trivial

variable {j₀ : ℕ} {r : FinePrelimReady n K k} {s₀ : Fin r.v2.lay.S.numForeground}
  {J : Finset (Fin k)}

/-- The backups of the trial are its public backups. -/
lemma pubOf_rOP (hk : 1 ≤ k) {X : OPTrialOut n K k}
    (hX : X.Valid j₀ V inp hk r.v2.full.sv (stockOf inp r hk) r.v2.lay.sg (rootSite inp r s₀ J) J
      (opHead inp J)) :
    pubOf (rOP inp r s₀ J hk X) = pubAt (stockOf inp r hk) J (opHead inp J) := by
  funext t
  unfold pubOf
  show ((X.st.layout 0).placed t).drop (placedL (layT inp r s₀ J hk X) 0 t).length = _
  rw [hX.placed 0, placedOP_eq]
  exact List.drop_left

/-- **The trial meets `ValidOP`.** -/
theorem rOP_valid (hinp : inp.Valid j₀ V)
    (hr : r.Valid j₀ V inp) (hreg : OPReg inp r s₀ J) (hk : 1 ≤ k) {X : OPTrialOut n K k}
    (hX : X.Valid j₀ V inp hk r.v2.full.sv (stockOf inp r hk) r.v2.lay.sg (rootSite inp r s₀ J) J
      (opHead inp J))
    (hleaf : TrialLeaf V inp r s₀ J (.inr X)) :
    (rOP inp r s₀ J hk X).ValidOP j₀ V inp := by
  obtain ⟨⟨vWs, hfull⟩, hst, hext, hlays⟩ := hleaf hk
  set S := stockOf inp r hk with hSdef
  have hsv : X.full.sv = r.v2.full.sv := by rw [hfull]; rfl
  have hS := stockOf_valid hinp hr hk
  have hadj := stockOf_adj hinp hr hk
  have hcnt : 9 + J.card ≤ S.publicStockCount := pubCount_ge hr hreg
  have hL := layOKOP_mk hk hS hadj hX.cuts hX.dep hcnt
  have hJm := J_card_le hr hreg
  have hm : (stockP inp hk).m = r.v2.P.m := by
    rw [stockP_m hk, mS_eq hinp, hr.v2.P_m]
  have hcore := hX.core
  have hpub := pubOf_rOP hk hX
  exact
    { st_valid := hX.st_valid
      ext_valid := hX.ext_valid
      meta_valid := hr.v2.meta_valid
      P_m := (stockP_m hk).trans (mS_eq hinp)
      P_m_le := ⟨(stockP inp hk).hm1, (stockP inp hk).hmk⟩
      P_frame := ⟨rfl, rfl, rfl⟩
      P_prec := ⟨rfl, rfl, rfl⟩
      P_k := rfl
      pos_eq := fun _ => rfl
      sv_eq := fun i => by show X.full.sv i = _; rw [hsv]; exact hr.v2.sv_eq i
      stock_valid := by show PreparedStockValid (c2Bank inp X.full.sv) V _ _; rw [hsv]; exact hS
      loc_adj := hadj
      lay_ok := by
        show LayOKX (layT inp r s₀ J hk X) (c2Bank inp X.full.sv) V (neOf S)
        rw [hsv]
        exact ⟨hL.hk, hL.stock, hL.adj, hL.sgT, hL.sgD, hL.sgU, hL.baseS, hL.baseD, hL.baseU,
          hL.ne_eq⟩
      lay_d := rfl
      lay_F := rfl
      placed_eq := fun a t => by
        show (X.st.layout a).placed t = placedL (layT inp r s₀ J hk X) a t ++
          pubOf (rOP inp r s₀ J hk X) t
        rw [hpub, hX.placed a, placedOP_eq]
        rfl
      W_slot := hX.W_slot
      shells := fun a => ⟨hX.shells a, fun _ => hX.cuts.sgRaw a⟩
      shell_val := hX.cuts.sgV
      base_raw := fun _ => hX.cuts.baseRaw
      anchor := hX.anchor
      reserve_eq := fun a => by
        show (X.st.layout a).reserve = if S.kind = .equal then [] else [S.C0]
        rw [hX.reserve a]
        unfold neOf
        cases S.kind <;> rfl
      reserve_small := hr.v2.reserve_small
      c0_eq := fun i => by
        show X.st.c0 i = S.bVal i * _
        rw [hX.c0 i, hr.v2.sv_eq]
      fgRead_eq := hr.v2.fgRead_eq
      cal_fine := fun h => by
        show CalOK (c2Bank inp X.full.sv) V _ _ _ _
        rw [hsv]
        exact hr.v2.cal_fine h
      cal_none := hr.v2.cal_none
      ext_stock := by
        refine ⟨?_, ?_, ?_, fun _ => ?_, hX.ktax⟩ <;> rw [show (rOP inp r s₀ J hk X).ext = X.ext from rfl,
          hext] <;> rfl
      full_core := ⟨_, hcore⟩
      fit := by show FitV2 inp X.full.sv; rw [hsv]; exact hr.v2.fit
      bErr_strict := hX.bErr_fit
      cap_eq := fun a i => by
        show X.ext.commonCap a i = inp.G.openRowMax (inp.score V (X.st.layout a).placed) i
        have hR := hlays (fun a i => c2_W_pos hinp hcore a i)
        rw [hext, hst]
        show LayRec.cap inp (X.lays a) i = _
        unfold LayRec.cap
        exact openRowMax_congr fun l hl =>
          LayRec.sc_eq hinp (hR a) (c2_placed_pw hcore a) hl
      matched_free := hX.matched_free
      entry_matching := hX.entry_matching
      depT_len := by
        show X.depT.length ≤ 614 * (stockP inp hk).m + 24
        have h1 : X.depT.length = (loOP S inp.W_slot J (opHead inp J)).length := by
          rw [← hX.dep, List.length_map]
        have h2 : (loOP S inp.W_slot J (opHead inp J)).length ≤
            604 * (stockP inp hk).m + 24 + J.card := loOP_length hS hadj inp.W_slot
        rw [hm]
        rw [h1]
        omega
      pub_len := by
        rw [hpub]
        show ∑ t, (pubAt S J (opHead inp J) t).length ≤ 10 * (stockP inp hk).m
        have e : ∀ t, (pubAt S J (opHead inp J) t).length =
            if t ∈ J.erase (opHead inp J) then 1 else 0 := fun t => length_pubAt t
        rw [Finset.sum_congr rfl fun t _ => e t, Finset.sum_ite_mem, Finset.univ_inter,
          Finset.sum_const, smul_eq_mul, mul_one]
        have := Finset.card_erase_le (s := J) (a := opHead inp J)
        rw [hm]; omega
      pub_atom := fun t T hT x => by
        rw [hpub] at hT
        unfold pubAt at hT
        split_ifs at hT with ht
        · rw [List.mem_singleton.mp hT]
          exact pubSlot_disj_atom hS hcnt t x
        · simp at hT }

end TrialReady


/-! ## Part 5: What the trial's hand-off guarantees

The trial's specification (`OracleDenseFineRootOP.rootOPTrial_spec`) and its leaves give every
hypothesis of the later stages: the trial meets `ValidOP`, the refinement's `ZeroMErrHyp`, every
row is linked to its child's representative, and the children's partitions are coarser than the
call's (`rootOPTrial_specOP`). After the refinement of the matched entries, the refined state
places the trial's pieces and has no compression error at the root (`zOKO_of_post`). -/

section TrialSpecOP

open OracleDenseC2Prelim OracleDensePrelim OracleDensePrelimFull OracleDenseStockPrelim
open LeanCubic.UpperBound.OracleDenseFineRootOP
open LeanCubic.UpperBound.OracleDenseFinePrelim (FinePrelimReady)
open LeanCubic.UpperBound.OracleDenseFineRootComplete (OPReg AuxAllBig)
open LeanCubic.UpperBound.OracleDenseMasterV3 (LeavesV specDep_and_leavesV zeroMErrHyp_mk)
open LeanCubic.UpperBound.OracleDenseSmallEPay (ZeroMErrHyp ZeroMErrPost)
open LeanCubic.UpperBound.OracleDenseFineRootTail (Coarse)
open LeanCubic.UpperBound.OracleDenseEqualCompComplete (ChildLink)
open LeanCubic.UpperBound.OracleDenseF5ProbeBridge (SamePhys)
open LeanCubic.UpperBound.OracleDenseAuditG3 (DenseAuditExtData DenseAuditExtValid)
open LeanCubic.UpperBound.OracleDenseAuditF5 (Fm Fm_pos)
open LeanCubic.UpperBound.OracleDenseF1Transfer (KtaxF)

variable {n K k : ℕ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {j₀ : ℕ}
  {r : FinePrelimReady n K k} {s₀ : Fin r.v2.lay.S.numForeground} {J : Finset (Fin k)}

/-- **What the trial hands on**, beyond `RootOPValid`. -/
structure TrialOK (j₀ : ℕ) (V : Fin n → CakeValuation) (inp : EnclosedLevelInput n K k)
    (r : FinePrelimReady n K k) (s₀ : Fin r.v2.lay.S.numForeground) (J : Finset (Fin k))
    (hk : 1 ≤ k) (X : OPTrialOut n K k) : Prop where
  trial : X.Valid j₀ V inp hk r.v2.full.sv (stockOf inp r hk) r.v2.lay.sg (rootSite inp r s₀ J) J
    (opHead inp J)
  ready : (rOP inp r s₀ J hk X).ValidOP j₀ V inp
  zhyp : ZeroMErrHyp V inp (rOP inp r s₀ J hk X)
  link : ChildLink inp X.st
  coarse : Coarse inp X.st

/-- The trial's leaves give `ZeroMErrHyp`, the links and the coarse partitions. -/
theorem trialOK_of (hinp : inp.Valid j₀ V) (hr : r.Valid j₀ V inp) (hreg : OPReg inp r s₀ J)
    (hk : 1 ≤ k) {X : OPTrialOut n K k}
    (hX : X.Valid j₀ V inp hk r.v2.full.sv (stockOf inp r hk) r.v2.lay.sg (rootSite inp r s₀ J) J
      (opHead inp J))
    (hleaf : TrialLeaf V inp r s₀ J (.inr X)) : TrialOK j₀ V inp r s₀ J hk X := by
  have hrO := rOP_valid hinp hr hreg hk hX hleaf
  obtain ⟨⟨vWs, hfull⟩, hst, hext, hlays⟩ := hleaf hk
  have hcore := hX.core
  have hR := hlays (fun a i => c2_W_pos hinp hcore a i)
  refine ⟨hX, hrO, zeroMErrHyp_mk hinp hcore (r := rOP inp r s₀ J hk X) hR hst hext, ?_, ?_⟩
  · intro a i
    show (linkGraph inp).Reachable i (OracleDenseF1Transfer.rch X.st a i)
    rw [hst, hfull]
    show (linkGraph inp).Reachable i (rootRep (root inp) (rootCls (root inp) i))
    rw [rootRep_rootCls]
    exact root_reach hinp.rep_cls i
  · intro a x y hxy
    rw [hst, hfull]
    exact OracleDenseH1Recut.prelim_child_coarse hinp r.v2.full.sv (normTable inp r.v2.full.sv)
      (optMatch inp (normTable inp r.v2.full.sv)) (subs inp r.v2.full.sv)
      (atom (stockOf inp r hk) (.sp (wI a))) (vWs a) hxy

/-- **The root trial meets its specification and hands on `TrialOK`.** -/
theorem rootOPTrial_specOP {C_w : ℝ} (hCw : (10 ^ 7 : ℝ) ≤ C_w) (hinp : inp.Valid j₀ V)
    (hdense : inp.j ≤ GlobalComplexity.levelsH K) (hr : r.Valid j₀ V inp)
    (hreg : OPReg inp r s₀ J) :
    SpecDep V (fun o q => (q : ℝ) ≤ (1 / 64 : ℝ) * levelWorkBudget C_w K inp.j ∧
        (∀ out, o = .inl out → ∃ D i₁ i₂, out = .discrepancy D i₁ i₂ ∧ out.Sem C_w V inp) ∧
        (∀ X, o = .inr X → ∀ hk : 1 ≤ k, TrialOK j₀ V inp r s₀ J hk X))
      (rootOPTrial inp r s₀ J) := by
  refine (specDep_and_leavesV (rootOPTrial_spec hCw hinp hdense hr hreg)
    (leavesV_rootOPTrial (V := V) r s₀ J)).mono fun o q ⟨⟨hq, h1, h2⟩, hl⟩ =>
      ⟨hq, h1, fun X hX hk => ?_⟩
  subst hX
  obtain ⟨hk', hXv⟩ := h2 X rfl
  exact trialOK_of hinp hr hreg hk hXv hl

/-- **What the refined state of the trial guarantees** at the root: it is valid with a valid audit
extension, a debit-free title in every row, no compression error, the trial's pieces, and children
that differ from the trial's only in their tables. -/
structure ZOKO (j₀ : ℕ) (V : Fin n → CakeValuation) (inp : EnclosedLevelInput n K k)
    (rO : PrelimV2Ready n K k) (st : DensePrelimState n K k) (ext : DenseAuditExtData n K k) :
    Prop where
  st_valid : st.Valid j₀ V inp
  ext_valid : DenseAuditExtValid j₀ V inp st ext
  free : ∀ a i, ∃ x₀, (i, x₀) ∈ inp.G.edges ∧ ext.debits a i x₀ = []
  b0 : ∀ i, st.bErr i = 0
  same : SamePhys rO st
  child_eq : ∀ a, (st.layout a).child =
    { (rO.st.layout a).child with A_mod := (st.layout a).child.A_mod }

/-- **The refined state meets `ZOKO`** at the root. -/
theorem zOKO_of_post {C_w : ℝ} {β : Type*} [DecidableEq β] {blk : Fin k → β}
    (hinp : inp.Valid j₀ V) {rO : PrelimV2Ready n K k} (hrO : rO.ValidOP j₀ V inp)
    (hroot : j₀ = inp.j) {st : DensePrelimState n K k} {ext : DenseAuditExtData n K k}
    (h : ZeroMErrPost C_w j₀ V inp rO blk (.inr (st, ext))) : ZOKO j₀ V inp rO st ext := by
  obtain ⟨hst, hext, hfree, -, hroot0, hphys, hanc, hc0, -⟩ := h
  have hk : 1 ≤ k := le_trans (by norm_num) hinp.two_le_k
  have hb0 := hroot0 hroot
  have hceq : ∀ a, (st.layout a).child =
      { (rO.st.layout a).child with A_mod := (st.layout a).child.A_mod } :=
    fun a => (hphys a).2.2.2
  refine ⟨hst, hext, hfree, hb0, ?_, hceq⟩
  refine ⟨fun a => (hphys a).1, fun a => (hphys a).2.1, fun a => (hphys a).2.2.1,
    fun a => by rw [hceq a], fun a => by rw [hceq a]; exact ⟨rfl, rfl⟩, ⟨hanc, hc0⟩,
    fun i => ?_⟩
  rw [hb0 i, mul_zero, hrO.sv_eq]
  have := hinp.mval_pos i
  have := OracleDenseAuditF5.Fm_pos hk
  have : (0 : ℝ) < k := by exact_mod_cast hk
  positivity

/-- The refined children keep the links of the trial's children. -/
lemma ZOKO.link {rO : PrelimV2Ready n K k} {st : DensePrelimState n K k}
    {ext : DenseAuditExtData n K k} (h : ZOKO j₀ V inp rO st ext) (hl : ChildLink inp rO.st) :
    ChildLink inp st := by
  intro a i
  unfold OracleDenseF1Transfer.rch
  rw [h.child_eq a]
  exact hl a i

/-- The refined children keep the coarse partitions of the trial's children. -/
lemma ZOKO.coarse {rO : PrelimV2Ready n K k} {st : DensePrelimState n K k}
    {ext : DenseAuditExtData n K k} (h : ZOKO j₀ V inp rO st ext) (hc : Coarse inp rO.st) :
    Coarse inp st := by
  intro a x y hxy
  rw [h.child_eq a]
  exact hc a x y hxy

/-- The refined children keep the loop invariant of the trial's children. -/
lemma ZOKO.loopI {rO : PrelimV2Ready n K k} {st : DensePrelimState n K k}
    {ext : DenseAuditExtData n K k} (h : ZOKO j₀ V inp rO st ext)
    (hcls : ∀ a, OracleDenseMaster.LoopI K (rO.st.layout a).child) (a : Fin 2) :
    OracleDenseMaster.LoopI K (st.layout a).child := by
  rw [h.child_eq a]
  exact hcls a

end TrialSpecOP


/-! ## Part 6: The funded one-piece exit and the callbacks of the runner

At the funded exit of an auxiliary demand, Section F.5 hands over close shares on a small held
chart. We grant the held chart and the reserve to the depot and keep the anchor `R` as the whole
held chart (`anchOf`, the account `anchAcct` of `OracleDenseSmallEPayExits`). The fixed holdings of
the one-piece placement are these grants without `P = P_{s₀}` at `h₀` and without the backup of
every other head (`opBaseOf`), and the funded exit of `OracleDenseFineRootOP` pays the placement
from `R` (`opExit`). The calibrated exit is never reached in this regime. -/

section OPExitDefs

open LeanCubic.UpperBound.OracleDenseFineRootOP
open LeanCubic.UpperBound.OracleDenseFinePrelim (FinePrelimReady)
open LeanCubic.UpperBound.OracleDenseF5Recut (SmallEData)
open LeanCubic.UpperBound.OracleDenseFinePayExits (FineCb ExtraWit nilF)
open LeanCubic.UpperBound.OracleDenseFineRootFinish (opAuxJ)

variable {n K k : ℕ}

open Classical in
/-- **The fixed holdings of the one-piece placement**: the grants `g` without `P` at `h₀` and
without the backup of every other head of `J`. -/
noncomputable def opBaseOf (r : FinePrelimReady n K k) (s₀ : Fin r.v2.lay.S.numForeground)
    (J : Finset (Fin k)) (h₀ : Fin k) (g : Fin k → List CakeSlot) (l : Fin k) : List CakeSlot :=
  if l = h₀ then (g l).erase (r.v2.lay.S.fgLeft s₀)
  else if l ∈ J.erase h₀ then (g l).erase (pubSlot r.v2.lay.S J h₀ l) else g l

/-- **The account on the anchor alone**: the grants of the close-shares account with the held
chart and the reserve at the depot, and the anchor as the whole held chart. -/
def anchOf (inp : EnclosedLevelInput n K k) (D : SmallEData k) : EnclosedAccount k :=
  ⟨fun l => D.acct.grants l ++ (if l = D.d.depot then D.d.retRest else []),
    [OracleDenseProp334.tailEntry D.R], inp.G, D.d.M⟩

/-- The data of the exit, with the account on the anchor. -/
def anchD (inp : EnclosedLevelInput n K k) (D : SmallEData k) : SmallEData k :=
  { D with acct := anchOf inp D }

/-- **The funded one-piece exit** (Sections E.4 and F.5). -/
noncomputable def opExit (inp : EnclosedLevelInput n K k) (r : FinePrelimReady n K k)
    (s₀ : Fin r.v2.lay.S.numForeground) (J : Finset (Fin k)) (D : SmallEData k) (u : Fin k) :
    RWTree n (EnclosedLevelOutcome k) :=
  runOPPubExit inp r s₀ J (opBaseOf r s₀ J (opHead inp J) (anchOf inp D).grants) (anchD inp D) u

/-- **The callbacks of the one-piece runner**: the auxiliary demand on the readers of `J`, no extra
demand, the funded one-piece exit, and a calibrated exit that is never reached. -/
noncomputable def opCbF (inp : EnclosedLevelInput n K k) (r : FinePrelimReady n K k)
    (s₀ : Fin r.v2.lay.S.numForeground) (J : Finset (Fin k)) : FineCb n K k where
  aux_p := opAuxJ inp r s₀ J
  extraD := fun _ => 0
  extraW := fun _ => ⟨0, inp.r_ref, 0, 0, inp.W_slot, inp.W_slot⟩
  defaultDst := 0
  runAux := opExit inp r s₀ J
  runCal := fun _ => .pure (nilF inp)

end OPExitDefs

/-! ## Part 7: The funded one-piece exit meets its obligation

We want the funded exit of `OracleDenseFineRootOP` to run on the account on the anchor, and that
exit asks for the facts of `OPExitCtx`. We read all of them off the context of the fine runner
(`opExitCtx_of`). The anchor funds the arm difference of every reader of a head, so the facts of
Section E.4 and the bank ratio of equation (2942) hold on the trial (`bank_ratio_F`, `opFacts_F`).
By the bank ratio, the reserve is negligible beside the anchor, which is the room that the account
on the anchor needs (`anchOf_valid`). The grants of this account decompose like those of the
retained account, and `P` sits at `h₀` and every backup at its head among the further pieces
(`anch_decomp`). So, the saved placement holds the grants up to order (`hold₀_perm`). This gives
the decomposition of the working slot (`piecesValid_of_coverL`) and the affordable matching of
the saved table. Every candidate moves at most `1 + |J|` pieces, so its holdings decompose in the
same way, which gives their extended invariant. With `C_w ≥ 10^6` the exit fits `4/64` of the
level budget (`runOPPubExit_spec4`, `opExit_spec`). The calibrated exit is out of reach, since the
regime's witness reads a head of `J` (`opCal_absurd`). -/

section OPExitProofs

open OracleDenseC2Prelim
open LeanCubic.UpperBound.OracleDenseFineRootOP
open LeanCubic.UpperBound.OracleDenseFinePrelim (FinePrelimReady)
open LeanCubic.UpperBound.OracleDenseF5Recut (SmallEData spareHost)
open LeanCubic.UpperBound.OracleDenseFinePayExits (FineCb ExtraWit nilF Funded ExitOK demF)
open LeanCubic.UpperBound.OracleDenseFineRootFinish (opAuxJ opAuxJ_of_mem opReg_nonempty)
open LeanCubic.UpperBound.OracleDenseFineRootComplete (OPReg AuxAllBig)
open LeanCubic.UpperBound.OracleDenseFineRootNonNeutral (pairD resC)
open LeanCubic.UpperBound.OracleDenseFineCycleStage (eOut bankRatio)
open LeanCubic.UpperBound.OracleDenseF5Probe (RecutProbeRes C_w_f5_probe)
open LeanCubic.UpperBound.OracleDenseAuditG3 (DenseAuditExtData)
open LeanCubic.UpperBound.OracleDenseAuditF5 (ypow ypow_pos ypow_anti ypow_one_le ypow_add')
open LeanCubic.UpperBound.OracleDenseF1Transfer (KtaxF)

variable {n K k : ℕ} {C_w : ℝ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k}
  {j₀ : ℕ} {r : FinePrelimReady n K k} {s₀ : Fin r.v2.lay.S.numForeground} {J : Finset (Fin k)}
  {β : Type*} [DecidableEq β] {blk : Fin k → β}

/-- **The reserve of the ready hand-off**: `c_a^0 = v_a(C₀)`. -/
lemma c0_eq_C0V2 {r : PrelimV2Ready n K k} (hinp : inp.Valid j₀ V) (hr : r.Valid j₀ V inp)
    (a : Fin k) : r.st.c0 a = inp.mval V a r.lay.S.C0.toSet := by
  have hb : r.lay.S.bVal a = inp.mval V a r.lay.S.C0.toSet / inp.mval V a inp.W_slot.toSet := by
    rw [hr.stock_valid.hbVal a, OracleDenseC2Prelim.c2Bank_normVal hr.sv_eq
      (OracleDenseC2Prelim.sv_pos hinp hr.sv_eq)]
  rw [hr.c0_eq a, hb, div_mul_cancel₀ _ (hinp.mval_pos a).ne']

/-- **The reserve of an exit of the trial is the recorded one**: `D.cV a = c_a^0`. -/
lemma cV_rOP (hinp : inp.Valid j₀ V) (hr : r.Valid j₀ V inp) (hfine : r.v2.lay.S.kind = .fine)
    (hk : 1 ≤ k) {X : OPTrialOut n K k} {st : DensePrelimState n K k}
    {ext : DenseAuditExtData n K k} {steps : Fin 2 → List (ChildStep n K k)}
    {recut : Fin 2 → Fin k → List CakeSlot} {dem : Fin k → ℝ} {dst : Fin 2} {D : SmallEData k}
    (hF : FCtx C_w j₀ V inp (rOP inp r s₀ J hk X) st ext steps recut dem dst D) (a : Fin k) :
    D.cV a = resC r a := by
  have PF := hF.poolFacts hfine
  rw [hF.cV_eq a, PF.C_eq, show resC r a = r.v2.st.c0 a from rfl,
    c0_eq_C0V2 hinp hr.v2 a]
  simp [OracleDenseAuditF5.optSet, TK.slotListSet_singleton]
  rfl

/-- **The calibrated exit is out of reach of the one-piece tail.** At that exit every demand is
below `N^{-83}` times the reserve, while the regime's witness reads a head of `J` and a difference
above `e_out` times her reserve. -/
theorem opCal_absurd (hinp : inp.Valid j₀ V) (hdense : inp.j ≤ GlobalComplexity.levelsH K)
    (hr : r.Valid j₀ V inp) (hfine : r.v2.lay.S.kind = .fine) (hreg : OPReg inp r s₀ J)
    (hk : 1 ≤ k) {X : OPTrialOut n K k}
    {st : DensePrelimState n K k}
    {ext : DenseAuditExtData n K k} {steps : Fin 2 → List (ChildStep n K k)}
    {recut : Fin 2 → Fin k → List CakeSlot} {dem : Fin k → ℝ} {dst : Fin 2} {D : SmallEData k}
    (hle : ∀ a, opAuxJ inp r s₀ J a ≤ dem a)
    (hF : FCtx C_w j₀ V inp (rOP inp r s₀ J hk X) st ext steps recut dem dst D)
    (hq : ∀ a, KtaxF k * dem a < ypow k 83 * D.cV a) : False := by
  obtain ⟨h, hJ⟩ := opReg_nonempty hinp hdense hreg
  obtain ⟨w, hwr, hwgt⟩ := hreg.large h hJ
  have hwJ : w ∈ J.biUnion inp.G.readers := Finset.mem_biUnion.mpr ⟨h, hJ, hwr⟩
  have h1 := hle w
  rw [opAuxJ_of_mem hwJ] at h1
  have h2 := hq w
  rw [cV_rOP hinp hr hfine hk hF w] at h2
  have hc0 : 0 ≤ resC r w := by
    rw [show resC r w = r.v2.st.c0 w from rfl, c0_eq_C0V2 hinp hr.v2 w]
    exact (V _).val_nonneg _
  have hK : KtaxF k * ypow k 1245 = 1 := by
    unfold KtaxF; field_simp [(ypow_pos hk 1245).ne']
  have e1 : eOut k = ypow k 747 := (OracleDensePrelimV2.ypow_eq_yp k 747).symm
  have hKe : 1 ≤ KtaxF k * eOut k := by
    rw [e1, ← hK]
    exact mul_le_mul_of_nonneg_left (ypow_anti hk (by norm_num))
      (by unfold KtaxF; exact inv_nonneg.mpr (ypow_pos hk 1245).le)
  have hy83 : ypow k 83 ≤ 1 := OracleDenseAuditF5.ypow_le_one hk 83
  have hKpos : 0 ≤ KtaxF k := by unfold KtaxF; exact inv_nonneg.mpr (ypow_pos hk 1245).le
  have h3 : KtaxF k * (eOut k * resC r w) ≤ KtaxF k * |pairD r s₀ w| :=
    mul_le_mul_of_nonneg_left hwgt.le hKpos
  have h4 : KtaxF k * |pairD r s₀ w| ≤ KtaxF k * dem w := mul_le_mul_of_nonneg_left h1 hKpos
  have h5 : ypow k 83 * resC r w ≤ KtaxF k * eOut k * resC r w := by
    have : ypow k 83 ≤ KtaxF k * eOut k := hy83.trans hKe
    exact mul_le_mul_of_nonneg_right this hc0
  nlinarith

/-- **The bank ratio from one funded witness**, on an exit of the trial (equation (2942) of the
paper; the proof is that of `OracleDenseFineRootFinish.bank_ratio_of_wit`). -/
theorem bank_ratio_F (hinp : inp.Valid j₀ V) (hr : r.Valid j₀ V inp)
    (hfine : r.v2.lay.S.kind = .fine) (hk : 1 ≤ k) {X : OPTrialOut n K k}
    {st : DensePrelimState n K k} {ext : DenseAuditExtData n K k}
    {steps : Fin 2 → List (ChildStep n K k)} {recut : Fin 2 → Fin k → List CakeSlot}
    {dem : Fin k → ℝ} {dst : Fin 2} {D : SmallEData k}
    (hF : FCtx C_w j₀ V inp (rOP inp r s₀ J hk X) st ext steps recut dem dst D)
    {w : Fin k} (hw : eOut k * resC r w < |pairD r s₀ w|)
    (hfw : KtaxF k * |pairD r s₀ w| ≤ D.RV w) (i : Fin k) : resC r i ≤ bankRatio k * D.RV i := by
  -- the anchor exceeds `c_w / N^{498}` in her row
  have hcw : D.cV w < ypow k 498 * D.RV w := by
    rw [cV_rOP hinp hr hfine hk hF w]
    have e1 : eOut k = ypow k 747 := (OracleDensePrelimV2.ypow_eq_yp k 747).symm
    have e2 : ypow k 1245 = ypow k 747 * ypow k 498 := ypow_add' k (by norm_num)
    have hK : KtaxF k = (ypow k 1245)⁻¹ := rfl
    rw [e1] at hw
    rw [hK] at hfw
    have hy7 := ypow_pos hk 747
    have hy4 := ypow_pos hk 498
    have h1 : |pairD r s₀ w| ≤ ypow k 1245 * D.RV w := by
      rw [inv_mul_le_iff₀ (ypow_pos hk 1245)] at hfw; exact hfw
    rw [e2] at h1
    have h2 : ypow k 747 * resC r w < ypow k 747 * (ypow k 498 * D.RV w) := by nlinarith
    exact lt_of_mul_lt_mul_left h2 hy7.le
  -- the shares and the account
  obtain ⟨G', xR, -, -, hheld, hC, hR, -⟩ := hF.extra
  obtain ⟨hE, -, hpos, hsh⟩ := hF.sem
  have hU := OracleDenseCompCalExit.effVal_sharesClose (V := V) (inp := inp) hE
  have hs : ∀ a, TK.wslotEffVal (V (inp.reader a)) D.held ≤ ypow k 996 * D.acct.effVal V inp a := by
    intro a
    rw [hheld, OracleDenseAuditF5.effVal_zeroStat]
    exact hF.smallE a
  have hci : ∀ a, inp.mval V a (OracleDenseAuditF5.optSet D.C) = D.cV a :=
    fun a => (hF.cV_eq a).symm
  have hRi : ∀ a, inp.mval V a D.R.toSet = D.RV a := fun a => (hF.RV_eq a).symm
  obtain ⟨-, hshC, hshR⟩ := hsh i w
  rw [hci, hci] at hshC
  rw [hRi, hRi] at hshR
  have hU' : ∀ a, D.acct.effVal V inp a = TK.wslotEffVal (V (inp.reader a)) D.held + D.cV a +
      D.RV a := fun a => by rw [hU a, hci a, hRi a]
  have hmain := OracleDenseFineRootTail.bank_ratio_arith (ypow_pos hk 498).le
    ((ypow_anti hk (show 1 ≤ 498 by norm_num)).trans (ypow_one_le hk))
    ((ypow_anti hk (show 1 ≤ 996 by norm_num)).trans (ypow_one_le hk))
    (ypow_pos hk 19000).le ((ypow_anti hk (show 1 ≤ 19000 by norm_num)).trans (ypow_one_le hk))
    (hpos i) (hpos w) (hU' i) (hs i) hcw hshC hshR
  rw [← cV_rOP hinp hr hfine hk hF i]
  refine hmain.trans (mul_le_mul_of_nonneg_right ?_ ?_)
  · unfold bankRatio
    rw [← OracleDensePrelimV2.ypow_eq_yp, ← OracleDensePrelimV2.ypow_eq_yp]
    have h1 : 4 * ypow k 19000 ≤ ypow k 3652 := by
      have := (ypow_anti hk (show 3653 ≤ 19000 by norm_num)).trans
        (OracleDenseAuditF5.ypow_succ_le hk 3652)
      have := (ypow_pos hk 3652).le
      linarith
    show ypow k 498 + 4 * OracleDenseAuditF5.gGap k ≤ _
    unfold OracleDenseAuditF5.gGap
    linarith
  · have hc0 : 0 ≤ D.cV i := by rw [← hci]; exact (V _).val_nonneg _
    by_contra hneg
    push Not at hneg
    have : (ypow k 498 + 4 * ypow k 19000) * D.RV i < 0 :=
      mul_neg_of_pos_of_neg (by have := ypow_pos hk 498; have := ypow_pos hk 19000; linarith) hneg
    linarith

/-- **The facts of the funded one-piece exit**, on an exit of the trial. -/
theorem opFacts_F (hinp : inp.Valid j₀ V) (hdense : inp.j ≤ GlobalComplexity.levelsH K)
    (hr : r.Valid j₀ V inp) (hfine : r.v2.lay.S.kind = .fine) (hreg : OPReg inp r s₀ J)
    (hk : 1 ≤ k) {X : OPTrialOut n K k}
    {st : DensePrelimState n K k} {ext : DenseAuditExtData n K k}
    {steps : Fin 2 → List (ChildStep n K k)} {recut : Fin 2 → Fin k → List CakeSlot}
    {dem : Fin k → ℝ} {dst : Fin 2} {u : Fin k} {D : SmallEData k}
    (hle : ∀ a, opAuxJ inp r s₀ J a ≤ dem a)
    (hF : FCtx C_w j₀ V inp (rOP inp r s₀ J hk X) st ext steps recut dem dst D)
    (hfund : Funded dem u D) (hA : opAuxJ inp r s₀ J u = dem u) :
    OracleDenseFineRootFinish.OPFacts V inp r s₀ J u D := by
  have hK : 0 < KtaxF k := lt_of_lt_of_le one_pos (OracleDensePrelimV2.KtaxF_ge_one hk)
  have PF := hF.poolFacts hfine
  have hfa : ∀ a ∈ J.biUnion inp.G.readers, KtaxF k * |pairD r s₀ a| ≤ D.RV a := by
    intro a ha
    have h1 := hle a
    rw [opAuxJ_of_mem ha] at h1
    exact (mul_le_mul_of_nonneg_left h1 hK.le).trans (PF.dem_le a)
  have hmem : u ∈ J.biUnion inp.G.readers := by
    by_contra hn
    have h0 := hfund.1
    rw [← hA, OracleDenseFineRootFinish.opAuxJ_of_not_mem hn] at h0
    exact lt_irrefl 0 h0
  obtain ⟨hh, hhJ⟩ := opReg_nonempty hinp hdense hreg
  obtain ⟨w, hwr, hwgt⟩ := hreg.large hh hhJ
  have hwJ : w ∈ J.biUnion inp.G.readers := Finset.mem_biUnion.mpr ⟨hh, hhJ, hwr⟩
  refine ⟨?_, ?_, hfa, cV_rOP hinp hr hfine hk hF, fun a =>
    bank_ratio_F hinp hr hfine hk hF hwgt (hfa w hwJ) a⟩
  · obtain ⟨l, hl, hu⟩ := Finset.mem_biUnion.mp hmem
    exact ⟨l, hl, hu⟩
  · rw [hfund.2.1, ← hA, opAuxJ_of_mem hmem]

/-- **The room of the account on the anchor** when the reserve is at most `N^{-22} / 125` times the
anchor (the arithmetic of `OracleDenseSmallEPayExits.anchRoom_of`). -/
lemma anchRoomOP (hk : 1 ≤ k) {α s c E R : ℝ} (hα : ypow k 22 ≤ α) (hα1 : α ≤ 1)
    (hs0 : 0 ≤ s) (hc0 : 0 ≤ c) (hR0 : 0 ≤ R)
    (hs : s ≤ 4 * ypow k 996 * R) (hc' : c ≤ ypow k 22 * R / 125) (hE : ypow k 84 * E ≤ s) :
    α / 2 * (s + c) + 24 * OracleDenseAuditF5.θf k * (c + R) + 2 * E + c ≤ α / 2 * R := by
  unfold OracleDenseAuditF5.θf
  have e1 : ypow k 83 = ypow k 22 * ypow k 61 := ypow_add' k (by norm_num)
  have e3 : ypow k 996 = ypow k 84 * (ypow k 22 * ypow k 890) := by
    rw [← ypow_add' k (rfl : 22 + 890 = 912), ← ypow_add' k (by norm_num : 84 + 912 = 996)]
  have h61 : ypow k 61 ≤ 1 / 1000 := (ypow_anti hk (by norm_num)).trans (ypow_one_le hk)
  have h890 : ypow k 890 ≤ 1 / 1000 := (ypow_anti hk (by norm_num)).trans (ypow_one_le hk)
  have h22 := ypow_pos hk 22
  have h84 := ypow_pos hk 84
  have h61p := (ypow_pos hk 61).le
  have h890p := (ypow_pos hk 890).le
  have h22le := OracleDenseAuditF5.ypow_le_one hk 22
  have h84le := OracleDenseAuditF5.ypow_le_one hk 84
  rw [e1]
  rw [e3] at hs
  generalize ypow k 22 = y at *
  generalize ypow k 61 = p at *
  generalize ypow k 890 = r at *
  generalize ypow k 84 = f at *
  have hyR : 0 ≤ y * R := mul_nonneg h22.le hR0
  have hs' : s ≤ y * R / 125 := by
    have h1 : f * (y * r) ≤ 1 * (y * r) := mul_le_mul_of_nonneg_right h84le (by positivity)
    have h2 : r * (y * R) ≤ 1 / 1000 * (y * R) := mul_le_mul_of_nonneg_right h890 hyR
    have h3 : f * (y * r) * R ≤ y * r * R := by nlinarith
    nlinarith
  have hE'' : E ≤ y * R / 250 := by
    have hE' : E ≤ 4 * (y * r) * R := by
      have h1 : s ≤ 4 * (y * r) * R := by
        have : f * (y * r) ≤ 1 * (y * r) := mul_le_mul_of_nonneg_right h84le (by positivity)
        nlinarith
      have : f * E ≤ f * (4 * (y * r) * R) := by nlinarith
      exact le_of_mul_le_mul_left this h84
    have h2 : r * (y * R) ≤ 1 / 1000 * (y * R) := mul_le_mul_of_nonneg_right h890 hyR
    nlinarith
  have hθ : 24 * (y * p) * (c + R) ≤ y * R / 20 := by
    have h1 : c + R ≤ 2 * R := by nlinarith
    have h2 : p * (y * R) ≤ 1 / 1000 * (y * R) := mul_le_mul_of_nonneg_right h61 hyR
    have h3 : 24 * (y * p) * (c + R) ≤ 24 * (y * p) * (2 * R) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    nlinarith
  have hsc : α / 2 * (s + c) ≤ y * R / 125 := by
    have h1 : s + c ≤ 2 * (y * R / 125) := by linarith
    have h2 : α / 2 * (s + c) ≤ 1 / 2 * (s + c) :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    linarith
  have hαR : y / 2 * R ≤ α / 2 * R := mul_le_mul_of_nonneg_right (by linarith) hR0
  nlinarith

/-- **The account on the anchor of an exit of the trial**: the rebalanced grants with the held
chart and the reserve at the depot, and the anchor as the held chart. -/
lemma anchOf_eq {X : OPTrialOut n K k} {hk : 1 ≤ k} {st : DensePrelimState n K k}
    {ext : DenseAuditExtData n K k} {steps : Fin 2 → List (ChildStep n K k)}
    {recut : Fin 2 → Fin k → List CakeSlot} {dem : Fin k → ℝ} {dst : Fin 2} {D : SmallEData k}
    (hF : FCtx C_w j₀ V inp (rOP inp r s₀ J hk X) st ext steps recut dem dst D) :
    ∃ G' xR, OracleDenseAuditF5.RebalOK V inp D.d G' xR ∧ D.R = D.d.anchor xR ∧
      anchOf inp D = OracleDenseSmallEPayExits.anchAcct inp.G D.d G' xR := by
  obtain ⟨G', xR, hreb, hacct, hRR⟩ := hF.reb
  refine ⟨G', xR, hreb, hRR, ?_⟩
  unfold anchOf OracleDenseSmallEPayExits.anchAcct OracleDenseSmallEPayExits.anchGrants
  rw [hacct, hRR]
  rfl

/-- **The account on the anchor of a funded exit is valid**, with a positive value in every row:
the bank ratio makes the reserve negligible beside the anchor. -/
theorem anchOf_valid (hinp : inp.Valid j₀ V) (hdense : inp.j ≤ GlobalComplexity.levelsH K)
    (hr : r.Valid j₀ V inp) (hfine : r.v2.lay.S.kind = .fine) (hk : 1 ≤ k)
    {X : OPTrialOut n K k} {st : DensePrelimState n K k} {ext : DenseAuditExtData n K k}
    {steps : Fin 2 → List (ChildStep n K k)} {recut : Fin 2 → Fin k → List CakeSlot}
    {dem : Fin k → ℝ} {dst : Fin 2} {D : SmallEData k}
    (hF : FCtx C_w j₀ V inp (rOP inp r s₀ J hk X) st ext steps recut dem dst D)
    (hratio : ∀ a, resC r a ≤ bankRatio k * D.RV a) :
    (anchOf inp D).Valid V inp ∧ ∀ a, 0 < inp.mval V a D.R.toSet := by
  have PF := hF.poolFacts hfine
  have hyp := hF.hyp
  have hcR : ∀ a, D.cV a ≤ ypow k 22 * D.RV a / 125 := by
    intro a
    have h1 := hratio a
    rw [← cV_rOP hinp hr hfine hk hF a] at h1
    have hb : bankRatio k ≤ ypow k 22 / 125 := by
      unfold bankRatio
      rw [← OracleDensePrelimV2.ypow_eq_yp, ← OracleDensePrelimV2.ypow_eq_yp]
      have e : ypow k 498 = ypow k 22 * ypow k 476 := ypow_add' k (by norm_num)
      have h476 : ypow k 476 ≤ 1 / 1000 := (ypow_anti hk (by norm_num)).trans (ypow_one_le hk)
      have h3652 : ypow k 3652 ≤ ypow k 498 := ypow_anti hk (by norm_num)
      have h22 := (ypow_pos hk 22).le
      have : ypow k 22 * ypow k 476 ≤ ypow k 22 * (1 / 1000) := mul_le_mul_of_nonneg_left h476 h22
      linarith
    calc D.cV a ≤ bankRatio k * D.RV a := h1
      _ ≤ ypow k 22 / 125 * D.RV a := mul_le_mul_of_nonneg_right hb (PF.RV0 a)
      _ = _ := by ring
  have hRpos : ∀ a, 0 < D.RV a := by
    intro a
    have h1 := PF.pos a
    have h2 := hcR a
    have h3 := PF.RV0 a
    have h22 := OracleDenseAuditF5.ypow_le_one hk 22
    have h22p := (ypow_pos hk 22).le
    by_contra hn
    have h4 : D.RV a = 0 := le_antisymm (not_lt.mp hn) h3
    rw [h4] at h1 h2
    linarith
  refine ⟨?_, fun a => by rw [← hF.RV_eq a]; exact hRpos a⟩
  obtain ⟨G', xR, hreb, hRR, heq⟩ := anchOf_eq hF
  obtain ⟨-, -, -, -, -, -, -, hRdem⟩ := hF.extra
  rw [heq]
  refine OracleDenseSmallEPayExits.anchAcct_valid hyp hinp hdense hreb
    (fun a => by rw [← hRR]; exact hRdem a) fun a => ?_
  -- the room
  have hα := OracleDenseF5ProbeBridge.atol_ge hinp
  have hα1 : a_tol TK.A_trial k inp.j / k ≤ 1 := by
    have h := OracleDensePayPlan.a_tol_le hk inp.j
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have h0 := OracleDenseAuditF5.a_tol_nonneg hk TK.A_trial inp.j
    rw [div_le_one (by positivity)]
    nlinarith
  have hcV : inp.mval V a (OracleDenseAuditF5.optSet D.d.C) = D.cV a := by
    obtain ⟨-, -, -, -, -, hC, -, -⟩ := hF.extra
    rw [hF.cV_eq a, hC]
  have hRV : inp.mval V a (D.d.anchor xR).toSet = D.RV a := by rw [← hRR, hF.RV_eq a]
  have hpwE : (D.d.E.map TK.WeightedSlot.slot).Pairwise fun S T => Disjoint S.toSet T.toSet := by
    have := hyp.cover.rest_pw
    unfold OracleDenseAuditF5.F5Data.retRest at this
    exact (OracleDenseAuditF5.pwDisj_append_iff.mp this).1
  have hE84 : ypow k 84 * OracleDenseSmallEPayExits.ePh V inp D.d a ≤
      TK.wslotEffVal (V (inp.reader a)) D.d.E :=
    OracleDenseG3F5Bridge.held_effVal_ge hyp.held (V (inp.reader a)) hpwE
  have hs0 := OracleDenseG3Restore.held_effVal_nonneg hyp.held hk (V (inp.reader a))
  have hsm := hF.smallE a
  rw [PF.U_eq a, hyp.sRec a] at hsm
  have hs : TK.wslotEffVal (V (inp.reader a)) D.d.E ≤ 4 * ypow k 996 * D.RV a := by
    have h1 := hcR a
    have h22 := OracleDenseAuditF5.ypow_le_one hk 22
    have hcR1 : D.cV a ≤ D.RV a := by
      have := (ypow_pos hk 22).le
      have := PF.RV0 a
      nlinarith
    have h996 : ypow k 996 ≤ 1 / 1000 := (ypow_anti hk (by norm_num)).trans (ypow_one_le hk)
    have h996p := (ypow_pos hk 996).le
    nlinarith [PF.cV0 a, PF.RV0 a]
  rw [hcV, hRV]
  exact anchRoomOP hk hα hα1 hs0 (PF.cV0 a) (PF.RV0 a) hs (hcR a) hE84

/-- **The decomposition of the working slot from an account whose grants are fixed and movable
pieces**, as `OracleDenseFineNeutralPay.piecesValid_of_cover`, with movable pieces of any length. -/
theorem piecesValid_of_coverL {ι : Type} [Fintype ι] {W : CakeSlot} {base : Fin k → List CakeSlot}
    {piece : ι → List CakeSlot} {own : ι → Fin k} {rest : List CakeSlot}
    (h : SlotCover W (OracleLastStep2.ownedHold base piece own) rest) :
    OracleLastStep2.PiecesValid (W.toSet \ TK.slotListSet rest) base piece := by
  classical
  set L : Fin k → List ι := fun t => (Finset.univ.filter fun i => own i = t).toList with hL
  have hg : ∀ t, OracleLastStep2.ownedHold base piece own t = base t ++ (L t).flatMap piece :=
    fun t => rfl
  have hpw : ∀ t, (base t ++ (L t).flatMap piece).Pairwise fun S T => Disjoint S.toSet T.toSet :=
    fun t => by rw [← hg]; exact h.grants_pw t
  have hLi : ∀ i, i ∈ L (own i) := fun i =>
    Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)
  have hmem : ∀ i, ∀ Y ∈ piece i, Y ∈ OracleLastStep2.ownedHold base piece own (own i) := by
    intro i Y hY
    rw [hg]
    exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨i, hLi i, hY⟩)
  have hsubB : ∀ t, TK.slotListSet (base t) ⊆
      TK.slotListSet (OracleLastStep2.ownedHold base piece own t) := fun t => by
    rw [hg, TK.slotListSet_append]; exact Set.subset_union_left
  have hsubP : ∀ i, TK.slotListSet (piece i) ⊆
      TK.slotListSet (OracleLastStep2.ownedHold base piece own (own i)) := fun i z hz => by
    obtain ⟨T, hT, hz⟩ := mem_sls.mp hz
    exact mem_sls.mpr ⟨T, hmem i T hT, hz⟩
  have hfm : ∀ t, ((L t).flatMap piece).Pairwise fun S T => Disjoint S.toSet T.toSet :=
    fun t => (List.pairwise_append.mp (hpw t)).2.1
  refine ⟨fun t => (List.pairwise_append.mp (hpw t)).1, fun t₁ t₂ hne =>
    (h.grants_disj hne).mono (hsubB t₁) (hsubB t₂), fun i => ?_, fun i₁ i₂ hne => ?_,
    fun t i => ?_, ?_⟩
  · exact (List.pairwise_flatMap.mp (hfm (own i))).1 i (hLi i)
  · by_cases ho : own i₁ = own i₂
    · have h2 := (List.pairwise_flatMap.mp (hfm (own i₁))).2
      have hi₂ : i₂ ∈ L (own i₁) := by rw [ho]; exact hLi i₂
      exact disj_lists (OracleDenseFinePrelim.pw_forall
        (fun a b hab x hx y hy => (hab y hy x hx).symm) h2 (hLi i₁) hi₂ hne)
    · exact (h.grants_disj ho).mono (hsubP i₁) (hsubP i₂)
  · by_cases ho : own i = t
    · have hcross := (List.pairwise_append.mp (hpw t)).2.2
      exact disj_lists fun T₁ hT₁ T₂ hT₂ => hcross T₁ hT₁ T₂
        (List.mem_flatMap.mpr ⟨i, by rw [← ho]; exact hLi i, hT₂⟩)
    · exact (h.grants_disj (Ne.symm ho)).mono (hsubB t) (hsubP i)
  · have hU : (⋃ t, TK.slotListSet (OracleLastStep2.ownedHold base piece own t)) =
        W.toSet \ TK.slotListSet rest := by
      have hd : Disjoint (⋃ t, TK.slotListSet
          (OracleLastStep2.ownedHold base piece own t)) (TK.slotListSet rest) := by
        rw [Set.disjoint_iUnion_left]; exact h.grants_rest_disj
      rw [← h.cover, Set.union_sdiff_right, hd.sdiff_eq_left]
    rw [← hU]
    ext z
    simp only [Set.mem_union, Set.mem_iUnion, OracleLastStep2.slotListSet_ownedHold]
    constructor
    · rintro (⟨t, hz⟩ | ⟨i, hz⟩)
      · exact ⟨t, Or.inl hz⟩
      · exact ⟨own i, Or.inr ⟨i, rfl, hz⟩⟩
    · rintro ⟨t, hz | ⟨i, -, hz⟩⟩
      · exact Or.inl ⟨t, hz⟩
      · exact Or.inr ⟨i, hz⟩

/-- A cover survives reordering the grants of every title. -/
lemma slotCover_of_perm {W : CakeSlot} {g g' : Fin k → List CakeSlot} {rest : List CakeSlot}
    (h : SlotCover W g rest) (hp : ∀ t, (g' t).Perm (g t)) : SlotCover W g' rest := by
  have hs : ∀ t, TK.slotListSet (g' t) = TK.slotListSet (g t) := fun t =>
    OracleDenseAuditG3.slotListSet_perm (hp t)
  refine ⟨fun t => (hp t).pairwise_iff (fun h => h.symm) |>.mpr (h.grants_pw t), h.rest_pw,
    fun t₁ t₂ hne => ?_, fun t => ?_, ?_⟩
  · show Disjoint _ _
    rw [hs, hs]; exact h.grants_disj hne
  · rw [hs]; exact h.grants_rest_disj t
  · simp only [hs]; exact h.cover

/-- Erasing a member of the middle part of a decomposition. -/
lemma perm_erase_mid [DecidableEq CakeSlot] {F A R : List CakeSlot} {x : CakeSlot} (hx : x ∈ A) :
    ((F ++ A ++ R).erase x).Perm (F ++ A.erase x ++ R) := by
  have h1 : (F ++ A ++ R).Perm (x :: (F ++ A.erase x ++ R)) := by
    have hA : A.Perm (x :: A.erase x) := List.perm_cons_erase hx
    have h2 : (F ++ A ++ R).Perm (F ++ (x :: A.erase x) ++ R) :=
      ((List.Perm.append_left F hA).append_right R)
    refine h2.trans ?_
    simp only [List.append_assoc, List.cons_append]
    exact List.perm_middle.trans (List.Perm.refl _)
  have h3 := h1.erase x
  rwa [List.erase_cons_head] at h3

/-- A list flattened along a list of indices, as a multiset. -/
lemma coe_flatMap {ι : Type} (L : List ι) (f : ι → List CakeSlot) :
    ((L.flatMap f : List CakeSlot) : Multiset CakeSlot) = (L.map fun i => (f i : Multiset CakeSlot)).sum := by
  induction L with
  | nil => rfl
  | cons a L ih => rw [List.flatMap_cons, ← Multiset.coe_add, ih, List.map_cons, List.sum_cons]

/-- **`P_{s₀}` is a further piece of the head `h₀`** in the trial. -/
lemma P_mem_Xret (hk : 1 ≤ k) (X : OPTrialOut n K k) (a : Fin 2) (Fs : Fin k → CakeSlot)
    (suf : CakeSlot) :
    r.v2.lay.S.fgLeft s₀ ∈ Xret inp (rOP inp r s₀ J hk X) a Fs suf (opHead inp J) := by
  unfold Xret
  refine List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ ?_))
  refine List.mem_map.mpr ⟨.arm s₀ 0, List.mem_filter.mpr ⟨?_, ?_⟩, ?_⟩
  · exact List.mem_flatMap.mpr ⟨s₀, List.mem_finRange _, by simp⟩
  · simp [armSite, armSiteOf, rOP, layT, layOP, mkLayOP, rootSite, opSite]
  · rfl

/-- **The backup of a head is a further piece of that head** in the trial. -/
lemma pub_mem_Xret (hk : 1 ≤ k) {X : OPTrialOut n K k}
    (hX : X.Valid j₀ V inp hk r.v2.full.sv (stockOf inp r hk) r.v2.lay.sg (rootSite inp r s₀ J) J
      (opHead inp J)) (a : Fin 2) (Fs : Fin k → CakeSlot) (suf : CakeSlot) {l : Fin k}
    (hl : l ∈ J.erase (opHead inp J)) :
    pubSlot r.v2.lay.S J (opHead inp J) l ∈ Xret inp (rOP inp r s₀ J hk X) a Fs suf l := by
  unfold Xret
  refine List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _
    (List.mem_append_right _ ?_)))
  rw [pubOf_rOP hk hX, pubAt_of_mem hl]
  exact List.mem_singleton_self _

/-- **The decomposition of the grants of the account on the anchor**: up to order, every title
holds its family pieces, further pieces `A l` and its recut grants. The further pieces have at most
`1027 m + 35` slots in all, and contain `P_{s₀}` at `h₀` and the backup of every other head. -/
theorem anch_decomp (hdense : inp.j ≤ GlobalComplexity.levelsH K) (hk : 1 ≤ k) {X : OPTrialOut n K k}
    (hX : X.Valid j₀ V inp hk r.v2.full.sv (stockOf inp r hk) r.v2.lay.sg (rootSite inp r s₀ J) J
      (opHead inp J))
    {st : DensePrelimState n K k} {ext : DenseAuditExtData n K k}
    {steps : Fin 2 → List (ChildStep n K k)} {recut : Fin 2 → Fin k → List CakeSlot}
    (hh : RunHyp C_w j₀ V inp blk (rOP inp r s₀ J hk X) st ext steps recut)
    {dem : Fin k → ℝ} {D : SmallEData k}
    (hF : FCtx C_w j₀ V inp (rOP inp r s₀ J hk X) st ext steps recut dem 0 D) :
    ∃ (Fs : Fin k → CakeSlot) (Ts : CakeSlot) (A : Fin k → List CakeSlot),
      IsConsecutiveShellPartition hk Ts (fun i => Fs (shellTitle (rOP inp r s₀ J hk X).lay.d i)) ∧
      (∀ l, ((anchOf inp D).grants l).Perm
        (OracleDenseF5Recut.famOf (rOP inp r s₀ J hk X).lay Fs ∅ l ++ A l ++ recut 0 l)) ∧
      ∑ l, (A l).length ≤ 1027 * GlobalComplexity.stockM K inp.j + 35 ∧
      r.v2.lay.S.fgLeft s₀ ∈ A (opHead inp J) ∧
      ∀ l ∈ J.erase (opHead inp J), pubSlot r.v2.lay.S J (opHead inp J) l ∈ A l := by
  classical
  have hinp := hh.inp_valid
  have hrO := hh.ready
  obtain ⟨G', xR, hreb, hRR, heq⟩ := anchOf_eq hF
  obtain ⟨hk', hP, sR, sS, hd⟩ := hF.data
  set Fs : Fin k → CakeSlot := fun t => G' ((shellTitle (depot₀ inp)).symm t) with hFs
  set suf := (rOP inp r s₀ J hk X).st.anchorHost.suffixAt xR with hsuf
  set dep : Fin k → List CakeSlot := fun l => if l = depot₀ inp then D.d.retRest else [] with hdep
  refine ⟨Fs, atom (rOP inp r s₀ J hk X).lay.S (.sp (tI 0)),
    fun l => Xret inp (rOP inp r s₀ J hk X) 0 Fs suf l ++ dep l, ?_, fun l => ?_, ?_,
    List.mem_append_left _ (P_mem_Xret hk X 0 Fs suf),
    fun l hl => List.mem_append_left _ (pub_mem_Xret hk hX 0 Fs suf hl)⟩
  · have hpart := hreb.part
    rw [hd] at hpart
    exact rebal_part hrO hpart
  · have hdepot : D.d.depot = depot₀ inp := by
      rw [hd]; exact OracleDenseF5Recut.mkF5Data_depot hk'
    have hg : (anchOf inp D).grants l = D.d.rebGrants G' xR l ++ dep l := by
      rw [heq]
      show OracleDenseSmallEPayExits.anchGrants D.d G' xR l = _
      unfold OracleDenseSmallEPayExits.anchGrants
      rw [hdepot]
    rw [hg, hd]
    have h := rebGrants_perm (steps := steps) (recut := recut) (hP := hP) (sR := sR) (sS := sS)
      (c0 := D.cV) (dem := dem) hinp hrO G' xR l
    refine (h.append_right _).trans ?_
    simp only [List.append_assoc]
    exact List.Perm.append_left _ (List.Perm.append_left _ List.perm_append_comm)
  · rw [Finset.sum_congr rfl fun l _ => List.length_append, Finset.sum_add_distrib]
    have hX' := sum_Xret_le hrO 0 Fs suf
    have e : ∑ l : Fin k, (dep l).length = D.d.retRest.length := by
      rw [Finset.sum_eq_single (depot₀ inp)]
      · simp [hdep]
      · intro l _ hl; simp [hdep, hl]
      · simp
    rw [e]
    have hE : D.d.retRest.length ≤ divSlotCap K (inp.j + 1) + 4 := by
      unfold OracleDenseAuditF5.F5Data.retRest
      rw [List.length_append, List.length_map, hd]
      have h1 : (OracleDenseF5Recut.mkF5Data inp (rOP inp r s₀ J hk X) hk' 0 steps recut hP sR sS
          D.cV dem).E.length ≤ divSlotCap K (inp.j + 1) + 3 := hh.ctx.recHeld_len hh.children.Elen 0
      have h2 : (OracleDenseF5Recut.mkF5Data inp (rOP inp r s₀ J hk X) hk' 0 steps recut hP sR sS
          D.cV dem).C.toList.length ≤ 1 := by
        cases (OracleDenseF5Recut.mkF5Data inp (rOP inp r s₀ J hk X) hk' 0 steps recut hP sR sS
          D.cV dem).C <;> simp
      omega
    have hcap : divSlotCap K (inp.j + 1) ≤ GlobalComplexity.stockM K inp.j :=
      OracleDenseHandOff.divSlotCap_succ_le_stockM hinp.K_cutoff hdense
    have hm := hrO.P_m
    rw [hm] at hX'
    omega

open Classical in
/-- The further pieces of title `l` once `P` leaves `h₀` and the backup of `l` leaves `l`. -/
noncomputable def restA (r : FinePrelimReady n K k) (s₀ : Fin r.v2.lay.S.numForeground)
    (J : Finset (Fin k)) (h₀ : Fin k) (A : Fin k → List CakeSlot) (l : Fin k) : List CakeSlot :=
  if l = h₀ then (A l).erase (r.v2.lay.S.fgLeft s₀)
  else if l ∈ J.erase h₀ then (A l).erase (pubSlot r.v2.lay.S J h₀ l) else A l

lemma restA_length_le (h₀ : Fin k) (A : Fin k → List CakeSlot) (l : Fin k) :
    (restA r s₀ J h₀ A l).length ≤ (A l).length := by
  classical
  unfold restA
  split_ifs
  · exact List.length_erase_le
  · exact List.length_erase_le
  · exact le_rfl

/-- **The fixed holdings decompose like the grants**, with `restA` as further pieces. -/
lemma opBase_perm {g F A R : Fin k → List CakeSlot} {h₀ : Fin k}
    (hg : ∀ l, (g l).Perm (F l ++ A l ++ R l)) (hP : r.v2.lay.S.fgLeft s₀ ∈ A h₀)
    (hpub : ∀ l ∈ J.erase h₀, pubSlot r.v2.lay.S J h₀ l ∈ A l) (l : Fin k) :
    (opBaseOf r s₀ J h₀ g l).Perm (F l ++ restA r s₀ J h₀ A l ++ R l) := by
  classical
  unfold opBaseOf restA
  split_ifs with h1 h2
  · subst h1; exact ((hg _).erase _).trans (perm_erase_mid hP)
  · exact ((hg l).erase _).trans (perm_erase_mid (hpub l h2))
  · exact hg l

/-- **The saved placement holds the grants**, up to order. -/
lemma hold₀_perm {g : Fin k → List CakeSlot} {h₀ : Fin k} (hP : r.v2.lay.S.fgLeft s₀ ∈ g h₀)
    (hpub : ∀ l ∈ J.erase h₀, pubSlot r.v2.lay.S J h₀ l ∈ g l) (l : Fin k) :
    (OracleLastStep2.ownedHold (opPub r s₀ J h₀ (opBaseOf r s₀ J h₀ g)).base
      (opPub r s₀ J h₀ (opBaseOf r s₀ J h₀ g)).piece
      ((opPub r s₀ J h₀ (opBaseOf r s₀ J h₀ g)).own h₀) l).Perm (g l) := by
  classical
  rw [← Multiset.coe_eq_coe]
  unfold OracleLastStep2.ownedHold
  rw [← Multiset.coe_add, coe_flatMap, Finset.sum_map_toList, Finset.sum_filter, Fintype.sum_option]
  simp only [OracleDenseProp334.OnePiece.own, OracleDenseProp334.OnePiece.piece, opPub, ite_self,
    ne_eq, not_true_eq_false, false_and, and_false, ite_false, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]
  unfold opBaseOf
  by_cases h1 : l = h₀
  · subst h1
    have hn : l ∉ J.erase l := Finset.notMem_erase l J
    rw [pubAt_of_not_mem hn]
    simp only [ite_true, Multiset.coe_nil, add_zero, ← Multiset.coe_erase]
    rw [Multiset.coe_singleton, add_comm, Multiset.singleton_add, Multiset.cons_erase hP]
  · have h1' : ¬ h₀ = l := fun h => h1 h.symm
    rw [ite_eq_right h1, ite_eq_right h1', zero_add]
    by_cases h2 : l ∈ J.erase h₀
    · rw [ite_eq_left h2, pubAt_of_mem h2, ← Multiset.coe_erase, Multiset.coe_singleton,
        add_comm, Multiset.singleton_add, Multiset.cons_erase (hpub l h2)]
    · rw [ite_eq_right h2, pubAt_of_not_mem h2, Multiset.coe_nil, add_zero]

/-- **Every candidate moves `1 + |J|` pieces at most.** -/
lemma sum_ownedOP_le (h₀ : Fin k) (base : Fin k → List CakeSlot) (c : Fin k) :
    ∑ l, ((Finset.univ.filter fun i => (opPub r s₀ J h₀ base).own c i = l).toList.flatMap
      (opPub r s₀ J h₀ base).piece).length ≤ 1 + J.card := by
  classical
  have e : ∀ l, ((Finset.univ.filter fun i => (opPub r s₀ J h₀ base).own c i = l).toList.flatMap
      (opPub r s₀ J h₀ base).piece).length =
      ∑ i ∈ Finset.univ.filter (fun i => (opPub r s₀ J h₀ base).own c i = l),
        ((opPub r s₀ J h₀ base).piece i).length := by
    intro l
    rw [List.length_flatMap, Finset.sum_map_toList]
  simp only [e]
  rw [Finset.sum_fiberwise, Fintype.sum_option]
  have hD : ∑ s : Fin k, ((opPub r s₀ J h₀ base).piece (some s)).length = (J.erase h₀).card := by
    have e2 : ∀ s : Fin k, ((opPub r s₀ J h₀ base).piece (some s)).length =
        if s ∈ J.erase h₀ then 1 else 0 := by
      intro s
      simp only [OracleDenseProp334.OnePiece.piece, opPub]
      exact length_pubAt s
    simp only [e2]
    rw [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter, Nat.cast_id]
  rw [hD]
  have := Finset.card_erase_le (s := J) (a := h₀)
  simp only [OracleDenseProp334.OnePiece.piece, opPub, List.length_singleton]
  omega

/-- **The facts that the funded exit of the trial receives**, from the context of the fine
runner. -/
theorem opExitCtx_of (hinp : inp.Valid j₀ V) (hdense : inp.j ≤ GlobalComplexity.levelsH K)
    (hr : r.Valid j₀ V inp) (hfine : r.v2.lay.S.kind = .fine) (hreg : OPReg inp r s₀ J)
    (hk : 1 ≤ k) {X : OPTrialOut n K k} (hT : TrialOK j₀ V inp r s₀ J hk X)
    {st : DensePrelimState n K k} {ext : DenseAuditExtData n K k}
    {steps : Fin 2 → List (ChildStep n K k)} {recut : Fin 2 → Fin k → List CakeSlot}
    (hh : RunHyp C_w j₀ V inp blk (rOP inp r s₀ J hk X) st ext steps recut)
    {dem : Fin k → ℝ} {u : Fin k} {D : SmallEData k}
    (hle : ∀ a, opAuxJ inp r s₀ J a ≤ dem a)
    (hF : FCtx C_w j₀ V inp (rOP inp r s₀ J hk X) st ext steps recut dem 0 D)
    (hfund : Funded dem u D) (hA : opAuxJ inp r s₀ J u = dem u) :
    OPExitCtx V inp blk r s₀ J (opBaseOf r s₀ J (opHead inp J) (anchOf inp D).grants)
      (anchD inp D) u := by
  classical
  set h₀ := opHead inp J with hh₀def
  set g := (anchOf inp D).grants with hgdef
  have hfacts := opFacts_F hinp hdense hr hfine hreg hk hle hF hfund hA
  obtain ⟨hvalid, hRpos⟩ := anchOf_valid hinp hdense hr hfine hk hF hfacts.ratio
  obtain ⟨Fs, Ts, A, hFs, hgA, hAlen, hPA, hpubA⟩ := anch_decomp hdense hk hT.trial hh hF
  have hPg : r.v2.lay.S.fgLeft s₀ ∈ g h₀ :=
    (hgA h₀).mem_iff.mpr (List.mem_append_left _ (List.mem_append_right _ hPA))
  have hpubg : ∀ l ∈ J.erase h₀, pubSlot r.v2.lay.S J h₀ l ∈ g l := fun l hl =>
    (hgA l).mem_iff.mpr (List.mem_append_left _ (List.mem_append_right _ (hpubA l hl)))
  have h0perm := hold₀_perm (r := r) (s₀ := s₀) (J := J) hPg hpubg
  -- the cover
  obtain ⟨G', xR, hreb, hRR, heq⟩ := anchOf_eq hF
  have hcovg : SlotCover inp.W_slot g [D.R] := by
    rw [hgdef, heq, hRR]
    exact OracleDenseSmallEPayExits.anchGrants_cover hF.hyp hreb.part xR
  have hcov0 : SlotCover inp.W_slot (OracleLastStep2.ownedHold
      (opPub r s₀ J h₀ (opBaseOf r s₀ J h₀ g)).base (opPub r s₀ J h₀ (opBaseOf r s₀ J h₀ g)).piece
      ((opPub r s₀ J h₀ (opBaseOf r s₀ J h₀ g)).own h₀)) [D.R] :=
    slotCover_of_perm hcovg h0perm
  have hE : (anchOf inp D).E = [OracleDenseProp334.tailEntry D.R] := rfl
  have hJc := J_card_le hr hreg
  have hm := hr.v2.P_m
  have hpos' : ∀ a, 0 < (anchOf inp D).effVal V inp a := by
    intro a
    unfold EnclosedAccount.effVal
    rw [hE, OracleDenseProp334.effVal_tail]
    exact hRpos a
  refine ⟨⟨hfacts.att, hfacts.att_RV, hfacts.fund, hfacts.cV, hfacts.ratio⟩, hF.RV_eq, fun hk0 => ?_,
    ?_, ?_, fun hk0 c pay hpay hpw => ?_, fun hpw => ?_⟩
  · -- the placement is valid
    refine ⟨hvalid, hpos', List.pairwise_singleton _ _, rfl, ?_, piecesValid_of_coverL hcov0⟩
    show TK.slotListSet [D.R] ⊆ _
    rw [← hcovg.cover]; exact Set.subset_union_right
  · show [OracleDenseProp334.tailEntry (k := k) D.R].length ≤ 33
    simp
  · -- the saved table has an affordable matching
    have hM₀ : inp.G.IsPerfectMatching (anchOf inp D).M_acct := hvalid.matching
    refine ⟨(anchOf inp D).M_acct, a_tol TK.A_trial k inp.j / k, hM₀, fun a => ?_,
      by have := OracleDenseAuditF5.a_tol_nonneg hk TK.A_trial inp.j; positivity, ?_⟩
    · have hfun : OracleDenseProp334.opBase V inp [D.R] (opPub r s₀ J h₀ (opBaseOf r s₀ J h₀ g)) =
          fun a l => OracleDenseProp334.gTable V inp (anchOf inp D).grants a l /
            inp.mval V a D.R.toSet := by
        have hg0 := OracleDenseFinePayExits.gTable_congr (V := V) (inp := inp)
          fun t => OracleDenseAuditG3.slotListSet_perm (h0perm t)
        funext a l
        unfold OracleDenseProp334.opBase
        rw [TK.slotListSet_singleton]
        exact congrArg (· / inp.mval V a D.R.toSet) (congrFun (congrFun hg0 a) l)
      show inp.G.rowShortfall (OracleDenseProp334.opBase V inp [D.R]
        (opPub r s₀ J h₀ (opBaseOf r s₀ J h₀ g))) (anchOf inp D).M_acct a ≤ _
      rw [hfun]
      exact OracleDenseSmallEPayExits.anchor_short hvalid hE rfl hRpos a
    · have h := OracleDensePayPlan.a_tol_le hk inp.j
      have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
      have e : 16 * (k : ℝ) ^ 2 * (a_tol TK.A_trial k inp.j / k) =
          16 * ((k : ℝ) * a_tol TK.A_trial k inp.j) := by field_simp
      rw [e]; linarith
  · -- the holdings of every candidate
    have hperm : ∀ l, ((opPubPlacement inp r s₀ J (opBaseOf r s₀ J h₀ g) (anchD inp D) hk0).hold
        c l).Perm (OracleDenseF5Recut.famOf (rOP inp r s₀ J hk X).lay Fs ∅ l ++
          (restA r s₀ J h₀ A l ++ (Finset.univ.filter fun i =>
            (opPub r s₀ J h₀ (opBaseOf r s₀ J h₀ g)).own c i = l).toList.flatMap
              (opPub r s₀ J h₀ (opBaseOf r s₀ J h₀ g)).piece) ++ recut 0 l) := by
      intro l
      refine ((opBase_perm hgA hPA hpubA l).append_right _).trans ?_
      simp only [List.append_assoc]
      exact List.Perm.append_left _ (List.Perm.append_left _ List.perm_append_comm)
    obtain ⟨-, -, -, -, hplen⟩ := id hpay
    refine frag_of_decomp_pay2_b hh.ctx 0 (hh.children.shrink 0) (hh.co 0) blk
      (hh.children.frag 0) (hh.recut_ok 0).2.2 hh.blocks hh.contig hk hFs ∅ (by simp) _ ?_
      ((OracleDenseSmallEPayExits.blockRuns_payFam blk hk hh.contig hpay).trans (by omega))
      (fun l => (hplen l).trans (by split_ifs <;> omega)) hpw hperm
    rw [Finset.sum_congr rfl fun l _ => List.length_append, Finset.sum_add_distrib]
    have h1 : ∑ l, (restA r s₀ J h₀ A l).length ≤ ∑ l, (A l).length :=
      Finset.sum_le_sum fun l _ => restA_length_le h₀ A l
    have h2 := sum_ownedOP_le (r := r) (s₀ := s₀) (J := J) h₀ (opBaseOf r s₀ J h₀ g) c
    rw [hm] at hJc
    omega
  · -- the saved grants
    have hpw' := OracleDenseFinePrelim.grantsPW_append_nil hpw
    have h := frag_of_decomp_pay2_b hh.ctx 0 (hh.children.shrink 0) (hh.co 0) blk
      (hh.children.frag 0) (hh.recut_ok 0).2.2 hh.blocks hh.contig hk hFs ∅ (by simp) A
      (by omega)
      ((OracleDenseSmallEPayExits.blockRuns_payFam blk hk hh.contig
        (OracleDenseFinePrelim.payFam_nil hk)).trans (by omega))
      (fun l => by simp) hpw' hgA
    simpa using h

/-- **The queries of the funded exit of the trial** fit `(4/64)` of the level budget for
`C_w ≥ 10^6` (the count of `OracleDenseFineRootOP.costNarrow_pub_le`). -/
theorem costNarrow_pub_le4 (hCw : OracleDenseFinePrelim.C_w_fine_prelim ≤ C_w)
    (hinp : inp.Valid j₀ V) {base : Fin k → List CakeSlot} {D : SmallEData k} {u : Fin k}
    (h : OPExitCtx V inp blk r s₀ J base D u) (hk : 0 < k) :
    (OracleDenseNarrowPay.costNarrow inp (opPubPlacement inp r s₀ J base D hk) : ℝ) ≤
      (4 / 64 : ℝ) * levelWorkBudget C_w K inp.j := by
  classical
  set P := opPubPlacement inp r s₀ J base D hk
  set A := GlobalComplexity.budgetA K (inp.j - 1) with hAdef
  have hA1 := OracleDenseF1Complete.one_le_A hinp
  have hkA := OracleDenseF1Complete.k_le_A hinp
  have hact := OracleDenseF1Complete.active_le_A hinp
  have h0 := readCost_pubHold_le hinp h hk P.c₀
  obtain ⟨c, -, hcmax⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin k))
    ⟨⟨0, hk⟩, Finset.mem_univ _⟩ fun c => OracleDenseProp334.readCost inp (P.hold c)
  have hmax : (P.maxRead inp : ℝ) ≤ 21002 * A := by
    unfold OracleDenseProp334.Placement.maxRead
    rw [hcmax]
    exact readCost_pubHold_le hinp h hk c
  have hpool : P.pool.length = 1 := rfl
  have hoth : P.others.length = 0 := rfl
  have hcost : OracleDenseNarrowPay.costNarrow inp P = OracleDenseProp334.readCost inp (P.hold P.c₀) +
      (1 * k + (1 + (2 * k + (P.maxRead inp + (P.payQ inp + 2 * (0 + 2)))))) := by
    unfold OracleDenseNarrowPay.costNarrow; rw [hpool, hoth]
  have hpay : P.payQ inp = 1 + (0 + 1) + 3 * k + 2 * k * (0 + 1) + (k + inp.activeEdges.card) := by
    unfold OracleDenseProp334.Placement.payQ; rw [hoth]
  rw [hcost, hpay]
  push_cast
  have hCw' : (10 ^ 6 : ℝ) ≤ C_w := by
    unfold OracleDenseFinePrelim.C_w_fine_prelim at hCw; exact hCw
  have hpow : (1 : ℝ) ≤ (128 : ℝ) ^ (inp.j - 1) := one_le_pow₀ (by norm_num)
  rw [levelWorkBudget_eq_budgetA]
  have hA0 : 0 ≤ A := by linarith
  have h1 : 10 ^ 6 * A ≤ C_w * (128 : ℝ) ^ (inp.j - 1) * A := by
    have : (10 ^ 6 : ℝ) ≤ C_w * (128 : ℝ) ^ (inp.j - 1) := by nlinarith
    exact mul_le_mul_of_nonneg_right this hA0
  nlinarith

/-- **The funded exit of the trial returns a verified outcome with the guarantee of the audit**
within `4/64` of the level budget (`OracleDenseFineRootOP.runOPPubExit_spec`, with the count of
`costNarrow_pub_le4`). -/
theorem runOPPubExit_spec4 (hCw : OracleDenseFinePrelim.C_w_fine_prelim ≤ C_w)
    (hinp : inp.Valid j₀ V) (hdense : inp.j ≤ GlobalComplexity.levelsH K)
    (hedges : (inp.G.numEdges : ℝ) ≤ 500 * GlobalComplexity.budgetA K (inp.j - 1))
    (hr : r.Valid j₀ V inp) (hfine : r.v2.lay.S.kind = .fine) (hreg : OPReg inp r s₀ J)
    {base : Fin k → List CakeSlot} {D : SmallEData k} {u : Fin k}
    (h : OPExitCtx V inp blk r s₀ J base D u) :
    ExitOK C_w V inp blk (4 / 64) (runOPPubExit inp r s₀ J base D u) := by
  classical
  have hk : 0 < k := by have := hinp.two_le_k; omega
  have hCw0 : 0 ≤ C_w :=
    le_trans (le_of_lt OracleDenseFinePrelim.C_w_fine_prelim_pos) hCw
  have hJ := opReg_nonempty hinp hdense hreg
  unfold runOPPubExit
  rw [dite_eq_left hk]
  have hP := h.valid hk
  obtain ⟨M₀, t₀, hM₀, ht₀, ht0, hsmall⟩ := h.afford
  have hM : inp.G.perfectMatchings.Nonempty := ⟨M₀, BipOpenGraph.mem_perfectMatchings.mpr hM₀⟩
  have hpays : (opPubPlacement inp r s₀ J base D hk).Pays V inp hM :=
    opPubPays hinp hdense hedges hr hfine hreg h.facts h.RV_eq hk (opHead_mem hJ) hP hM hM₀ ht₀
      ht0 hsmall
  refine (SpecDep.of_spec (OracleDenseFinePrelim.runPlacementOrd_spec C_w hCw0 hinp hdense hP rfl
    (stockOrder k).symm)).map fun o q ⟨⟨hsem, hdone, hshape, hElen⟩, hq⟩ => ?_
  obtain ⟨out, rfl⟩ := hdone hM hpays
  refine ⟨le_trans (by exact_mod_cast hq) (costNarrow_pub_le4 hCw hinp h hk), hsem, ?_, ?_⟩
  · obtain ⟨c, hsh⟩ := hshape
    rw [Equiv.symm_symm] at hsh
    have hpwO := OracleDenseF1Complete.grantsPW_outGrants hsem
    unfold DenseOutFrag2
    cases out with
    | completed g M => exact hsh.elim
    | continued g T G' M' A' =>
        obtain ⟨pay, hpay, hg⟩ := hsh
        show DenseGrantsFrag2 K inp.j inp.G inp.reader blk g
        have hpwg : GrantsPW g := hpwO
        rw [hg] at hpwg ⊢
        exact h.hold_frag hk c pay hpay hpwg
    | earlyDivision acct kind =>
        show DenseGrantsFrag2 K inp.j inp.G inp.reader blk acct.grants
        have hpwg : GrantsPW acct.grants := hpwO
        rcases hsh with ⟨pay, hpay, hg⟩ | hg
        · rw [hg] at hpwg ⊢
          exact h.hold_frag hk c pay hpay hpwg
        · rw [hg] at hpwg ⊢
          exact h.saved_frag hpwg
    | discrepancy D' i₁ i₂ => exact hsh.elim
  · intro acct' kind he
    have h1 := hElen _ rfl acct' kind he
    have h2 : max 1 (3 * D.acct.E.length) ≤ 100 := max_le (by norm_num) (by
      have := h.E_len; show 3 * D.acct.E.length ≤ 100; omega)
    exact (h1.trans h2).trans (OracleDenseF1Complete.hundred_le_divSlotCap K inp.j)

/-- **The funded one-piece exit returns an outcome with the guarantee of the audit** within `4/64`
of the level budget. -/
theorem opExit_spec (hCw : C_w_f5_probe ≤ C_w) (hinp : inp.Valid j₀ V)
    (hdense : inp.j ≤ GlobalComplexity.levelsH K)
    (hedges : (inp.G.numEdges : ℝ) ≤ 500 * GlobalComplexity.budgetA K (inp.j - 1))
    (hr : r.Valid j₀ V inp) (hfine : r.v2.lay.S.kind = .fine) (hreg : OPReg inp r s₀ J)
    (hk : 1 ≤ k) {X : OPTrialOut n K k}
    (hT : TrialOK j₀ V inp r s₀ J hk X) {st : DensePrelimState n K k}
    {ext : DenseAuditExtData n K k} {steps : Fin 2 → List (ChildStep n K k)}
    {recut : Fin 2 → Fin k → List CakeSlot}
    (hh : RunHyp C_w j₀ V inp blk (rOP inp r s₀ J hk X) st ext steps recut)
    {res : RecutProbeRes k} {u : Fin k} {D : SmallEData k}
    (hF : FCtx C_w j₀ V inp (rOP inp r s₀ J hk X) st ext steps recut
      (demF st res (opCbF inp r s₀ J)) 0 D)
    (hfund : Funded (demF st res (opCbF inp r s₀ J)) u D)
    (hA : opAuxJ inp r s₀ J u = demF st res (opCbF inp r s₀ J) u) :
    ExitOK C_w V inp blk (4 / 64) (opExit inp r s₀ J D u) := by
  have hCf : OracleDenseFinePrelim.C_w_fine_prelim ≤ C_w :=
    le_trans (by unfold OracleDenseFinePrelim.C_w_fine_prelim C_w_f5_probe; norm_num) hCw
  have hle : ∀ a, opAuxJ inp r s₀ J a ≤ demF st res (opCbF inp r s₀ J) a := fun a => le_max_right _ _
  exact runOPPubExit_spec4 hCf hinp hdense hedges hr hfine hreg
    (opExitCtx_of hinp hdense hr hfine hreg hk hT hh hle hF hfund hA)

end OPExitProofs


/-! ## Part 8: The complete one-piece tail

The tail runs the trial, the refinement of the matched entries on the trial's hand-off, the
children of both layouts, the audit core, and the fine runner of `OracleDenseFinePayExits` with
the callbacks of the one-piece regime (`runRootOPComplete`). Every outcome has the guarantee of
the audit within `26/64` of the level budget (`runRootOPComplete_spec`): the trial fits `1/64`, the
refinement and the audit core `1/64`, the children `2/64`, and the fine runner `16/64`. -/

section MainOP

open OracleDenseC2Prelim
open LeanCubic.UpperBound.OracleDenseFineRootOP
open LeanCubic.UpperBound.OracleDenseFinePrelim (FinePrelimReady)
open LeanCubic.UpperBound.OracleDenseFinePayExits (FineCb nilF FineHyp runProbeAndF5Fine)
open LeanCubic.UpperBound.OracleDenseSmallEPay (zeroMErrStage)
open LeanCubic.UpperBound.OracleDenseFineRootTail (stHandOff small_stages_le)
open LeanCubic.UpperBound.OracleDenseF1Complete (runDenseF1Core AuditPost)
open LeanCubic.UpperBound.OracleDenseMaster (LoopI pairSteps MasterPost)
open LeanCubic.UpperBound.OracleDenseFineRootComplete (OPReg AuxAllBig)
open LeanCubic.UpperBound.OracleDenseFineRootFinish (opAuxJ opAuxJ_dem opAuxJ_nonneg)
open LeanCubic.UpperBound.OracleDenseF5Probe (C_w_f5_probe)

variable {n K k : ℕ}

/-- The constant of the level budget that the complete one-piece tail needs: that of the probe,
`6 · 10^10`. -/
noncomputable def C_w_root_op_complete : ℝ := 60000000000

lemma C_w_root_op_complete_pos : 0 < C_w_root_op_complete := by
  unfold C_w_root_op_complete; norm_num

/-- **The complete one-piece tail** (Sections E.4 and F.5): the trial, the refinement of the
matched entries, the children of both layouts, the audit core, and the fine runner with the funded
one-piece exit. -/
noncomputable def runRootOPComplete {β : Type} [DecidableEq β]
    (rec : (Fin k → β × Option (Fin n)) → EnclosedLevelInput n K k →
      RWTree n (EnclosedLevelOutcome k))
    (blk : Fin k → β) (inp : EnclosedLevelInput n K k) (r : FinePrelimReady n K k)
    (s₀ : Fin r.v2.lay.S.numForeground) (J : Finset (Fin k)) : RWTree n (EnclosedLevelOutcome k) :=
  (rootOPTrial inp r s₀ J).bind fun o =>
    match o with
    | .inl out => .pure out
    | .inr X =>
        if hk : 1 ≤ k then
          (zeroMErrStage inp (rOP inp r s₀ J hk X)).bind fun z =>
            match z with
            | .inl out => .pure out
            | .inr p =>
                (OracleDenseMasterV2.runChildLoops rec blk inp p.1).bind fun L =>
                  (runDenseF1Core inp (stHandOff p.1 p.2 0 fun _ => .pure (nilF inp)) blk
                      (pairSteps L.1 L.2)).bind fun o =>
                    match o with
                    | .inl out => .pure out
                    | .inr recut => runProbeAndF5Fine inp (rOP inp r s₀ J hk X) p.1 p.2
                        (pairSteps L.1 L.2) recut (opCbF inp r s₀ J)
        else .pure (nilF inp)

variable {C_w : ℝ} {V : Fin n → CakeValuation} {j₀ : ℕ} {inp : EnclosedLevelInput n K k}

/-- **The complete one-piece tail meets its budget.** At the genuine root of a dense level with
fine stock and `heavyBuyer inp` as the reference buyer, in the one-piece regime with no large
demand, suppose that the children meet `MasterPost` at level `j + 1`. Then the tail returns an
outcome with the guarantee of the audit within `26/64` of the level budget. -/
theorem runRootOPComplete_spec (hCw : C_w_root_op_complete ≤ C_w)
    {n K k : ℕ} {V : Fin n → CakeValuation} {j₀ : ℕ} {inp : EnclosedLevelInput n K k}
    (hinp : inp.Valid j₀ V) (hdense : inp.j ≤ GlobalComplexity.levelsH K) (hroot : j₀ = inp.j)
    (hedges : (inp.G.numEdges : ℝ) ≤ 500 * GlobalComplexity.budgetA K (inp.j - 1))
    (_href : inp.r_ref = OracleDensePrelim.heavyBuyer inp)
    {β : Type} [DecidableEq β]
    (rec : (Fin k → β × Option (Fin n)) → EnclosedLevelInput n K k →
      RWTree n (EnclosedLevelOutcome k))
    (blk : Fin k → β) {b : ℕ}
    (hBb : (Finset.univ.image blk).card ≤
      (2 * GlobalComplexity.scaleT (GlobalComplexity.levelsH K) + 1) ^ b)
    (hb : b ≤ GlobalComplexity.levelsH K + 1)
    (hcontig : OracleDenseBlockPrelim.ContigBlk (blk ∘ (OracleDensePrelimV2.stockOrder k).symm))
    (hrec : ∀ (blk' : Fin k → β × Option (Fin n)) (c : EnclosedLevelInput n K k),
      c.j = inp.j + 1 → c.Valid j₀ V → OracleDenseH1Recut.ClassSizeInv K c →
      OracleEncBotFull.ActivePublicNotRetained K c →
      (Finset.univ.image blk').card ≤
        (2 * GlobalComplexity.scaleT (GlobalComplexity.levelsH K) + 1) ^ (b + 1) →
      SpecDep V (OracleDenseMaster.MasterPost C_w V c blk') (rec blk' c))
    {r : OracleDenseFinePrelim.FinePrelimReady n K k} (hr : r.Valid j₀ V inp)
    (hfine : r.v2.lay.S.kind = .fine)
    {s₀ : Fin r.v2.lay.S.numForeground} {J : Finset (Fin k)}
    (hreg : OracleDenseFineRootComplete.OPReg inp r s₀ J)
    (hbig : ¬ OracleDenseFineRootComplete.AuxAllBig r s₀) :
    SpecDep V (fun out q => (q : ℝ) ≤ (26 / 64 : ℝ) * OracleDenseTypes.levelWorkBudget C_w K inp.j ∧
      OracleDenseF1Complete.AuditPost C_w V inp blk out)
      (runRootOPComplete rec blk inp r s₀ J) := by
  have hCw' : C_w_f5_probe ≤ C_w := by
    unfold C_w_f5_probe; unfold C_w_root_op_complete at hCw; exact hCw
  have hCw0 : 0 ≤ C_w := le_trans (by unfold C_w_f5_probe; norm_num) hCw'
  have hCw4 : (128 : ℝ) ^ 4 ≤ C_w := le_trans (by unfold C_w_f5_probe; norm_num) hCw'
  have hCw7 : (10 : ℝ) ^ 7 ≤ C_w := le_trans (by unfold C_w_f5_probe; norm_num) hCw'
  have hBmax : (Finset.univ.image blk).card ≤ Bmax K := hBb.trans (pow_le_Bmax hb)
  have hL0 := levelWorkBudget_nonneg hCw0 K inp.j
  have hsmall := small_stages_le hCw' hinp
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hcs : ClassSizeInv K inp := classSizeInv_root hinp hroot.symm
  unfold runRootOPComplete
  refine (rootOPTrial_specOP hCw7 hinp hdense hr hreg).bind fun o m₀ ⟨hm₀, hdisc, hX⟩ => ?_
  rcases o with out | X
  · obtain ⟨D, i₁, i₂, rfl, hsem⟩ := hdisc _ rfl
    refine .pure ⟨?_, OracleDenseFinePrelim.auditPost_disc blk hsem⟩
    push_cast; linarith
  have hk : 1 ≤ k := le_trans (by norm_num) hinp.two_le_k
  have hT := hX X rfl hk
  show SpecDep V _ (if hk : 1 ≤ k then _ else _)
  rw [dite_eq_left hk]
  refine (SpecDep.of_spec (zeroMErrStage_spec (C_w := C_w) blk hinp hT.ready
    hT.zhyp)).bind fun z m₁ ⟨hz0, hm₁⟩ => ?_
  have hm₁' : (m₁ : ℝ) ≤ 6 * k := by exact_mod_cast hm₁
  rcases z with out | ⟨st, ext⟩
  · refine .pure ⟨?_, hz0.1⟩
    push_cast; linarith
  have hZ := zOKO_of_post hinp hT.ready hroot hz0
  have hloopI : ∀ a, LoopI K (st.layout a).child :=
    hZ.loopI fun a => hT.trial.children hcs a
  have hco := hZ.coarse hT.coarse
  refine (OracleDenseMasterV2.runChildLoops_pair_spec hCw4 rec hinp hdense blk hBb hrec hZ.st_valid
    (fun a => (hloopI a).1) (fun a => (hloopI a).2)).bind fun L m₂ ⟨hm₂, hch⟩ => ?_
  refine (runDenseF1CoreOP_spec hCw0 hinp hdense hBmax hcontig hT.ready hZ.st_valid hZ.ext_valid
    hZ.same hco 0 (fun _ => .pure (nilF inp)) hch).bind fun o m₃ ⟨hm₃, ho⟩ => ?_
  rcases o with out | recut
  · refine .pure ⟨?_, ho⟩
    push_cast; linarith
  have hh : RunHyp C_w j₀ V inp blk (rOP inp r s₀ J hk X) st ext (pairSteps L.1 L.2) recut :=
    ⟨hCw0, hinp, hdense, hT.ready, hZ.same, hZ.st_valid, hZ.ext_valid, hZ.free, hch,
      fun a => (ho a).1, fun a => (ho a).2.1,
      fun a => frag2_intactOP hinp hdense hBmax hcontig hT.ready hZ.st_valid hZ.same hco hch a
        (ho a).1,
      fun a => (ho a).2.2, hco, hBmax, hcontig⟩
  have hfh : FineHyp V inp (rOP inp r s₀ J hk X) st :=
    ⟨hfine, fun i => Or.inl (hZ.b0 i), hZ.link hT.link, Or.inr (Or.inl hedges)⟩
  have hdem := opAuxJ_dem (J := J) hinp hr hbig
  have hcb : FineCb.Valid C_w j₀ V inp blk (rOP inp r s₀ J hk X) st ext (pairSteps L.1 L.2) recut
      (opCbF inp r s₀ J) :=
    ⟨hdem.1, hdem.2.1, hdem.2.2.1, hdem.2.2.2, fun i h => absurd h (lt_irrefl 0),
      fun res _ u D hF hfund hA =>
        opExit_spec hCw' hinp hdense hedges hr hfine hreg hk hT hh hF hfund hA,
      fun dem dst u D hle hF hq _ =>
        (opCal_absurd hinp hdense hr hfine hreg hk hle hF hq).elim⟩
  refine (runProbeAndF5Fine_spec hCw' hh hfh hcb).mono fun out m₄ ⟨hm₄, hpost⟩ => ⟨?_, hpost⟩
  push_cast
  linarith

end MainOP

end LeanCubic.UpperBound.OracleDenseFineRootOPF5
