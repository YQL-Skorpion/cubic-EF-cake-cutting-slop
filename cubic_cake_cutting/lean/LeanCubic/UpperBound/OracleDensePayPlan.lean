import LeanCubic.UpperBound.OracleDenseLoop
import LeanCubic.UpperBound.OracleDenseStockPrelim
import LeanCubic.UpperBound.OracleDenseAuditG3
import LeanCubic.UpperBound.OracleDenseAuditF5
import LeanCubic.UpperBound.DensePlacements
import LeanCubic.UpperBound.PathCertificates
import LeanCubic.UpperBound.CyclePacking

/-!
# The payment planner of Section F.5 at a dense level

When the audit of a stopped dense pair reaches the small held tail with an empty held chart,
`OracleDenseAuditF5.runF5SettleOrDivide` asks a planner for a certified payment from the paying
bank `C ⊔ R`. It pays only with a sound planner (`PlanSound`). This module builds that planner and
shows when it pays.

1. We want the planner to depend on the records alone. So we record, besides the readings in
   `Rebalanced`, the value of each base grant and of the anchor host (`BaseRec`, read by
   `readBaseRec`). From these records `recScore` rebuilds the score of every incidence of the
   entrance graph after the rebalancing, and `recScore_eq` shows that it is the actual score when
   the readings are correct.
2. The planner `certPlan` returns a plan whose certificate holds on the recorded table, if there
   is one (`PlanCert` has the fields of `PayPlan.Valid`). It is sound (`certPlan_sound`), and with
   correct readings it declines exactly when no valid plan exists (`certPlan_eq_none_iff`).
3. It remains to show that valid plans exist in the cases of Section F.5. A nonempty batch of
   incidences with forcing loss at least `k N^{-2000}` on the paying table, whose deletion is a
   charged leaf event, is a valid plan (`batchPlan_exists`). Its subsidies are the minimum
   subsidies of the raised table (Section A.1). The inherited shortfall of the retained account
   keeps their total below `1/4`.
4. For a private-price attainer, Lemma D.1 supplies such a batch, charged by
   `PhaseLeafEvent.privatePrice` (`privatePricePlan_exists`). On the heavy private incidences of a
   class, the paying table is the entrance table scaled by `σ_c(W) / B_c`, plus title offsets. So
   the entrance fit of the preliminary stage gives the signal `g = b σ_c(W) / B_c`
   (`privatePricePlan_of_entranceFit`). Without a reserve `C`, the bank of the attaining row is the
   anchor alone, and `g ≥ 1 / K_tax` (`privatePricePlan_of_attainer`).
5. Deleting every incidence of forcing loss at least `η`, the base payment graph of
   Proposition 3.3.4, is a valid plan when it deletes an incidence and is charged
   (`retainedPlan_exists`).

`runF5WithRecords_spec` reads the records and runs the stage with this planner.

What is left out.
* The signed exchanges of Proposition 3.3.4 and the one-piece placements of Proposition 3.3.5.
  A `PayPlan` pays from `C ⊔ R` on top of the fixed rebalanced grants. An exchange moves two arms
  of the source layout to chosen titles, and a placement moves one piece. A plan cannot express
  either move, so the hypothesis `herr` of `proposition_3_3_4` and `proposition_3_3_5`, on the
  matching weights after the move, has no counterpart here.
* The stock of Section C.2. `OracleDenseStockPrelim` records equal stock with no slots and an
  empty reserve. Its `equalStock` is a label rather than an outcome of `TK.prepareStockMemo`, so
  there are no public replacements or home backups for a host swap. `DenseAuditExtValid` has no
  field for `PreparedStockValid`, and running the stock means replacing the layout cut of
  `OracleDensePrelim`.
-/

namespace LeanCubic.UpperBound.OracleDensePayPlan

open LeanCubic.UpperBound
open LeanCubic.UpperBound.TrialToolkit
open LeanCubic.UpperBound.OracleDenseTypes
open LeanCubic.UpperBound.OracleDenseAuditF5
open Set MeasureTheory
open scoped BigOperators

/-! ## Part 1: Certificates on a recorded table -/

section Cert

variable {n K k : ℕ}

/-- The certificate of a payment plan on a recorded score table `sc` and recorded bank values
`bk`. The fields are those of `PayPlan.Valid`, with the incoming values replaced by the records. -/
structure PlanCert (inp : EnclosedLevelInput n K k) (sc : Fin k → Fin k → ℝ) (bk : Fin k → ℝ)
    (pl : PayPlan k) : Prop where
  G''_sub : pl.G''.edges ⊆ pl.Gpay.edges
  Gpay_sub : pl.Gpay.edges ⊆ inp.G.edges
  fewer : pl.G''.numEdges < inp.G.numEdges
  matching : pl.G''.IsPerfectMatching pl.M''
  event : PhaseLeafEvent TK.c_ord_trial TK.c_sp_trial inp.inPB inp.inPT inp.G pl.G'' pl.j'
  j'_le : pl.j' ≤ inp.j
  supp : pl.Gpay.IsSupportingSubsidy (fun a l => sc a l / bk a) pl.M'' pl.p
  p_sum : ∑ l, pl.p l ≤ 1 / 4
  slack : ∀ a l, (a, l) ∈ pl.Gpay.edges \ pl.G''.edges →
    pl.h ≤ BipOpenGraph.supportSlack (fun a l => sc a l / bk a) pl.M'' pl.p a l
  h_floor : ypow k 2000 ≤ pl.h
  scoreRec : ∀ a b, (a, b) ∈ pl.G''.edges → pl.scoreRec a b = sc a b
  guard : ∀ a b, (a, b) ∈ inp.G.edges → (a, b) ∉ pl.Gpay.edges → ∃ w, (a, w) ∈ pl.Gpay.edges ∧
    (gamma_margin K inp.j + 2) * bk a ≤ sc a w - sc a b

/-- The actual score table of the rebalanced grants. -/
noncomputable def actScore (V : Fin n → CakeValuation) (inp : EnclosedLevelInput n K k)
    (d : F5Data k) (st : Rebalanced k) (a l : Fin k) : ℝ :=
  inp.score V (d.rebGrants st.G' st.xR) a l

/-- The actual value of the paying bank `C ⊔ R`. -/
noncomputable def actBank (V : Fin n → CakeValuation) (inp : EnclosedLevelInput n K k)
    (d : F5Data k) (st : Rebalanced k) (a : Fin k) : ℝ :=
  inp.mval V a (d.bankSet st.xR)

/-- `PayPlan.Valid` is the certificate on the actual table. -/
theorem valid_iff_cert {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k}
    {d : F5Data k} {st : Rebalanced k} {pl : PayPlan k} :
    pl.Valid V inp d st ↔ PlanCert inp (actScore V inp d st) (actBank V inp d st) pl := by
  constructor
  · intro h
    exact ⟨h.G''_sub, h.Gpay_sub, h.fewer, h.matching, h.event, h.j'_le, h.supp, h.p_sum,
      h.slack, h.h_floor, h.scoreRec, h.guard⟩
  · intro h
    exact ⟨h.G''_sub, h.Gpay_sub, h.fewer, h.matching, h.event, h.j'_le, h.supp, h.p_sum,
      h.slack, h.h_floor, h.scoreRec, h.guard⟩

/-- A certificate reads the table only on the incidences of the entrance graph. -/
theorem PlanCert.congr {inp : EnclosedLevelInput n K k} {sc sc' : Fin k → Fin k → ℝ}
    {bk bk' : Fin k → ℝ} {pl : PayPlan k} (h : PlanCert inp sc bk pl)
    (hsc : ∀ a l, (a, l) ∈ inp.G.edges → sc a l = sc' a l) (hbk : ∀ a, bk a = bk' a) :
    PlanCert inp sc' bk' pl := by
  have hM : ∀ a, (a, pl.M'' a) ∈ inp.G.edges := fun a => h.Gpay_sub (h.G''_sub (h.matching a))
  have hT : ∀ a l, (a, l) ∈ inp.G.edges →
      (fun a l => sc a l / bk a) a l = (fun a l => sc' a l / bk' a) a l := by
    intro a l hal
    simp only [hsc a l hal, hbk a]
  refine ⟨h.G''_sub, h.Gpay_sub, h.fewer, h.matching, h.event, h.j'_le, ⟨h.supp.1, ?_⟩, h.p_sum,
    ?_, h.h_floor, ?_, ?_⟩
  · intro a l hal
    have := h.supp.2 a l hal
    rw [← hT a l (h.Gpay_sub hal), ← hT a (pl.M'' a) (hM a)]
    exact this
  · intro a l hal
    have := h.slack a l hal
    unfold BipOpenGraph.supportSlack at this ⊢
    rw [← hT a l (h.Gpay_sub (Finset.mem_sdiff.mp hal).1), ← hT a (pl.M'' a) (hM a)]
    exact this
  · intro a b hab
    rw [h.scoreRec a b hab]
    exact hsc a b (h.Gpay_sub (h.G''_sub hab))
  · intro a b hab hnot
    obtain ⟨w, hw, hlead⟩ := h.guard a b hab hnot
    refine ⟨w, hw, ?_⟩
    rw [← hsc a w (h.Gpay_sub hw), ← hsc a b hab, ← hbk a]
    exact hlead

end Cert

/-! ## Part 2: The recorded table of the rebalanced grants -/

/-- Recorded readings that the planner needs beyond `Rebalanced`: the value of each base grant in
each row that reads its title, and the value of the whole anchor host in every row. -/
structure BaseRec (k : ℕ) where
  base : Fin k → Fin k → ℝ
  host : Fin k → ℝ

/-- The records are the incoming values. -/
structure BaseRec.OK {n K k : ℕ} (V : Fin n → CakeValuation) (inp : EnclosedLevelInput n K k)
    (d : F5Data k) (br : BaseRec k) : Prop where
  base : ∀ a l, (a, l) ∈ inp.G.edges → br.base a l = inp.mval V a (TK.slotListSet (d.base l))
  host : ∀ a, br.host a = inp.mval V a d.anchorHost.toSet

section Recorded

variable {n K k : ℕ}

/-- The planner's score table: the fixed score, the new shell grant, at the depot the rest of
the anchor host, and the base. Every term is a record. -/
noncomputable def recScore (inp : EnclosedLevelInput n K k) (d : F5Data k) (br : BaseRec k)
    (st : Rebalanced k) (a l : Fin k) : ℝ :=
  inp.A_mod a l + (st.shellVal a l + (if l = d.depot then br.host a - st.RV a else 0)) +
    br.base a l

/-- The planner's bank values `c_a + R_a`. -/
def recBank (st : Rebalanced k) (a : Fin k) : ℝ := st.cV a + st.RV a

variable {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {d : F5Data k}

/-- With correct readings, the recorded table is the actual table on the entrance graph. -/
theorem recScore_eq (h : F5Hyp V inp d) {br : BaseRec k} (hbr : br.OK V inp d)
    {st : Rebalanced k} (hreb : RebalOK V inp d st.G' st.xR)
    (hRV : ∀ a, st.RV a = inp.mval V a (d.anchor st.xR).toSet)
    (hsh : ∀ a l, (a, l) ∈ inp.G.edges →
      st.shellVal a l = inp.mval V a (st.G' (d.titleOrder.symm l)).toSet)
    {a l : Fin k} (hal : (a, l) ∈ inp.G.edges) :
    recScore inp d br st a l = actScore V inp d st a l := by
  unfold actScore F5Data.rebGrants
  rw [h.score_ret hreb.part (d.anchorHost.suffixAt_subset st.xR)]
  have hsplit : inp.mval V a d.anchorHost.toSet =
      inp.mval V a (d.anchor st.xR).toSet + inp.mval V a (d.anchorHost.suffixAt st.xR).toSet := by
    unfold F5Data.anchor
    rw [← d.anchorHost.prefixAt_union_suffixAt st.xR,
      mval_union a (d.anchorHost.disjoint_prefixAt_suffixAt st.xR) (CakeSlot.measurableSet _)]
  unfold recScore
  rw [hsh a l hal, hbr.base a l hal, hbr.host a, hRV a]
  by_cases hl : l = d.depot
  · rw [ite_eq_left hl, ite_eq_left hl, hsplit]; ring
  · rw [ite_eq_right hl, ite_eq_right hl]

/-- The reserve and the anchor are disjoint. -/
lemma C_disj_anchor (h : F5Hyp V inp d) {G' : Fin k → CakeSlot}
    (hG' : IsConsecutiveShellPartition d.hk d.shell G') (x : ℝ) :
    Disjoint (optSet d.C) (d.anchor x).toSet := by
  have hpw := (h.rebalanced_cover hG' x).rest_pw
  have h1 := (pwDisj_append_iff.mp hpw).2.2
  rw [TK.slotListSet_singleton] at h1
  have hsub : optSet d.C ⊆ TK.slotListSet d.retRest := by
    unfold F5Data.retRest optSet
    rw [TK.slotListSet_append]
    exact Set.subset_union_right
  exact h1.mono_left hsub

/-- With correct readings, the recorded bank is the actual bank. -/
theorem recBank_eq (h : F5Hyp V inp d) {st : Rebalanced k} (hreb : RebalOK V inp d st.G' st.xR)
    (hRV : ∀ a, st.RV a = inp.mval V a (d.anchor st.xR).toSet)
    (hcV : ∀ a, st.cV a = inp.mval V a (optSet d.C)) (a : Fin k) :
    recBank st a = actBank V inp d st a := by
  unfold recBank actBank F5Data.bankSet
  rw [mval_union a (C_disj_anchor h hreb.part st.xR) (CakeSlot.measurableSet _), hcV, hRV]

end Recorded

/-! ## Part 3: Reading the base records -/

section ReadBase

variable {n K k : ℕ}

/-- Read the anchor host in every row, and each base grant in the readers of its title. -/
noncomputable def readBaseRec (inp : EnclosedLevelInput n K k) (d : F5Data k) :
    RWTree n (BaseRec k) :=
  (TK.evalSlotListOnFinset [d.anchorHost] (readerSet inp)).bind fun fH =>
    (runFin k fun l => TK.evalSlotListOnFinset (d.base l) (OracleDenseAuditG3.titleReaders inp l)).map
      fun fB => ⟨fun a l => fB l (inp.reader a), fun a => fH (inp.reader a)⟩

/-- Query cost of `readBaseRec`. -/
noncomputable def readBaseCost (inp : EnclosedLevelInput n K k) (d : F5Data k) : ℕ :=
  k + ∑ l : Fin k, (d.base l).length * (OracleDenseAuditG3.titleReaders inp l).card

variable {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {d : F5Data k}

/-- The base grants are pairwise disjoint pieces. -/
lemma base_pw_of (h : F5Hyp V inp d) (l : Fin k) : PwDisj (d.base l) :=
  (pwDisj_append_iff.mp (h.cover.grants_pw l)).2.1

/-- `readBaseRec` asks `readBaseCost` queries and records the incoming values. -/
theorem readBaseRec_spec (h : F5Hyp V inp d) :
    RWTree.Spec V (fun br => br.OK V inp d) (readBaseCost inp d) (readBaseRec inp d) := by
  classical
  unfold readBaseRec readBaseCost
  refine (readSlot_spec V inp d.anchorHost).bind fun fH hfH => ?_
  have hrun := spec_runFin (V := V) k
    (fun l fn => ∀ r ∈ OracleDenseAuditG3.titleReaders inp l,
      fn r = ((d.base l).map fun S => (V r).val S.toSet).sum)
    (fun l => (d.base l).length * (OracleDenseAuditG3.titleReaders inp l).card)
    (fun l => TK.evalSlotListOnFinset (d.base l) (OracleDenseAuditG3.titleReaders inp l))
    (fun l => TK.evalSlotListOnFinset_spec V (d.base l) (OracleDenseAuditG3.titleReaders inp l))
  refine hrun.map fun fB hfB => ⟨fun a l hal => ?_, fun a => hfH a⟩
  have hmem : inp.reader a ∈ OracleDenseAuditG3.titleReaders inp l :=
    Finset.mem_image_of_mem _ (BipOpenGraph.mem_readers.mpr hal)
  show fB l (inp.reader a) = _
  rw [hfB l _ hmem, EnclosedLevelInput.mval,
    OracleDenseAuditG3.val_slotListSet_of_pw _ (base_pw_of h l)]

/-- With at most `P` pieces in each base grant, the reading asks at most
`k + P (k + |activeEdges|)` queries. -/
lemma readBaseCost_le {P : ℕ} (hP : ∀ l, (d.base l).length ≤ P) :
    readBaseCost inp d ≤ k + P * (k + inp.activeEdges.card) := by
  unfold readBaseCost
  have h1 : ∑ l : Fin k, (d.base l).length * (OracleDenseAuditG3.titleReaders inp l).card ≤
      ∑ l : Fin k, P * (OracleDenseAuditG3.titleReaders inp l).card :=
    Finset.sum_le_sum fun l _ => Nat.mul_le_mul_right _ (hP l)
  rw [← Finset.mul_sum] at h1
  have h2 := Nat.mul_le_mul_left P (OracleDenseAuditG3.sum_titleReaders_card_le inp)
  omega

end ReadBase

/-! ## Part 4: The certified planner -/

section Planner

variable {n K k : ℕ}

open Classical in
/-- **The planner.** It returns a plan whose certificate holds on the recorded table, if there is
one. It depends only on the records, never on the valuations. -/
noncomputable def certPlan (inp : EnclosedLevelInput n K k) (d : F5Data k) (br : BaseRec k)
    (st : Rebalanced k) : Option (PayPlan k) :=
  if h : ∃ pl, PlanCert inp (recScore inp d br st) (recBank st) pl then some h.choose else none

variable {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {d : F5Data k}

/-- The recorded and the actual certificates agree when the readings are correct. -/
theorem cert_iff (h : F5Hyp V inp d) {br : BaseRec k} (hbr : br.OK V inp d)
    {st : Rebalanced k} (hreb : RebalOK V inp d st.G' st.xR)
    (hRV : ∀ a, st.RV a = inp.mval V a (d.anchor st.xR).toSet)
    (hcV : ∀ a, st.cV a = inp.mval V a (optSet d.C))
    (hsh : ∀ a l, (a, l) ∈ inp.G.edges →
      st.shellVal a l = inp.mval V a (st.G' (d.titleOrder.symm l)).toSet) (pl : PayPlan k) :
    PlanCert inp (recScore inp d br st) (recBank st) pl ↔ pl.Valid V inp d st := by
  rw [valid_iff_cert]
  have hsc := fun a l (hal : (a, l) ∈ inp.G.edges) => recScore_eq h hbr hreb hRV hsh hal
  have hbk := recBank_eq h hreb hRV hcV
  exact ⟨fun hc => hc.congr hsc hbk,
    fun hc => hc.congr (fun a l hal => (hsc a l hal).symm) (fun a => (hbk a).symm)⟩

/-- **Soundness of the planner** (`PlanSound`, the hypothesis of
`OracleDenseAuditF5.runF5SettleOrDivide_spec`). -/
theorem certPlan_sound (h : F5Hyp V inp d) {br : BaseRec k} (hbr : br.OK V inp d) :
    PlanSound V inp d (certPlan inp d br) := by
  classical
  intro st hreb hRV hcV hsh pl hpl
  unfold certPlan at hpl
  split_ifs at hpl with hex
  rw [← Option.some.inj hpl]
  exact (cert_iff h hbr hreb hRV hcV hsh _).mp hex.choose_spec

/-- **Completeness of the planner.** With correct readings, the planner pays whenever some valid
plan exists. -/
theorem certPlan_complete (h : F5Hyp V inp d) {br : BaseRec k} (hbr : br.OK V inp d)
    {st : Rebalanced k} (hreb : RebalOK V inp d st.G' st.xR)
    (hRV : ∀ a, st.RV a = inp.mval V a (d.anchor st.xR).toSet)
    (hcV : ∀ a, st.cV a = inp.mval V a (optSet d.C))
    (hsh : ∀ a l, (a, l) ∈ inp.G.edges →
      st.shellVal a l = inp.mval V a (st.G' (d.titleOrder.symm l)).toSet)
    (hex : ∃ pl : PayPlan k, pl.Valid V inp d st) :
    ∃ pl, certPlan inp d br st = some pl ∧ pl.Valid V inp d st := by
  classical
  obtain ⟨pl₀, hpl₀⟩ := hex
  have hrec : ∃ pl, PlanCert inp (recScore inp d br st) (recBank st) pl :=
    ⟨pl₀, (cert_iff h hbr hreb hRV hcV hsh pl₀).mpr hpl₀⟩
  refine ⟨hrec.choose, ?_, (cert_iff h hbr hreb hRV hcV hsh _).mp hrec.choose_spec⟩
  unfold certPlan
  rw [dite_eq_left hrec]

/-- With correct readings, the planner declines exactly when no valid plan exists. -/
theorem certPlan_eq_none_iff (h : F5Hyp V inp d) {br : BaseRec k} (hbr : br.OK V inp d)
    {st : Rebalanced k} (hreb : RebalOK V inp d st.G' st.xR)
    (hRV : ∀ a, st.RV a = inp.mval V a (d.anchor st.xR).toSet)
    (hcV : ∀ a, st.cV a = inp.mval V a (optSet d.C))
    (hsh : ∀ a l, (a, l) ∈ inp.G.edges →
      st.shellVal a l = inp.mval V a (st.G' (d.titleOrder.symm l)).toSet) :
    certPlan inp d br st = none ↔ ¬ ∃ pl : PayPlan k, pl.Valid V inp d st := by
  classical
  constructor
  · intro hnone hex
    obtain ⟨pl, hpl, -⟩ := certPlan_complete h hbr hreb hRV hcV hsh hex
    rw [hnone] at hpl
    exact absurd hpl (by simp)
  · intro hno
    unfold certPlan
    refine dite_eq_right_iff.mpr fun hrec => absurd ?_ hno
    obtain ⟨pl, hpl⟩ := hrec
    exact ⟨pl, (cert_iff h hbr hreb hRV hcV hsh pl).mp hpl⟩

end Planner

/-! ## Part 5: A batch with forcing losses gives a valid plan -/

section Batch

variable {n K k : ℕ}

/-- The paying table: scores of the rebalanced grants in units of the paying bank `C ⊔ R`. -/
noncomputable def payTable (V : Fin n → CakeValuation) (inp : EnclosedLevelInput n K k)
    (d : F5Data k) (st : Rebalanced k) (a l : Fin k) : ℝ :=
  actScore V inp d st a l / actBank V inp d st a

lemma a_tol_le (hk : 1 ≤ k) (j : ℕ) : (k : ℝ) * a_tol TK.A_trial k j ≤ 1 / 1000 := by
  unfold a_tol
  have h8 : ((8 : ℝ)⁻¹) ^ j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have h8' : 0 ≤ ((8 : ℝ)⁻¹) ^ j := by positivity
  have hA : (N_prec k)⁻¹ ^ TK.A_trial = ypow k 20 := by rw [ypow_def]; rfl
  rw [hA]
  have h20 := ypow_anti hk (show 1 ≤ 20 by norm_num)
  have hy := k_mul_y hk
  rw [← ypow_one] at hy
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have h20p := (ypow_pos hk 20).le
  calc (k : ℝ) * ((8 : ℝ)⁻¹ ^ j * ypow k 20) ≤ (k : ℝ) * (1 * ypow k 20) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h8 h20p) hk0
    _ ≤ (k : ℝ) * ypow k 1 := by rw [one_mul]; exact mul_le_mul_of_nonneg_left h20 hk0
    _ = 1 / 1000 := hy

/-- `8 k² N^{-2000} ≤ 1`. -/
lemma floor_small (hk : 1 ≤ k) : (k : ℝ) * ypow k 2000 ≤ 1 / (8 * k) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hy := k_mul_y hk
  rw [← ypow_one] at hy
  have h2 := ypow_anti hk (show 2 ≤ 2000 by norm_num)
  have h2eq : ypow k 2 = ypow k 1 * ypow k 1 := ypow_add' k rfl
  have hy1 := (ypow_pos hk 1).le
  rw [le_div_iff₀ (by positivity)]
  have : (k : ℝ) * ypow k 2000 * (8 * k) ≤ (k : ℝ) * ypow k 2 * (8 * k) := by
    have := mul_le_mul_of_nonneg_left h2 hk0.le
    nlinarith
  have hk2 : (k : ℝ) * ypow k 2 * (8 * k) = 8 * ((k * ypow k 1) * (k * ypow k 1)) := by
    rw [h2eq]; ring
  rw [hk2, hy] at this
  linarith

/-- Dividing every row by a positive bank divides its shortfall. -/
lemma rowShortfall_div_le (G : BipOpenGraph (Fin k) (Fin k)) (A : Fin k → Fin k → ℝ)
    (B : Fin k → ℝ) (M : Fin k ≃ Fin k) {a : Fin k} (hB : 0 < B a) (hM : (a, M a) ∈ G.edges) :
    G.rowShortfall (fun i l => A i l / B i) M a ≤ G.rowShortfall A M a / B a := by
  have hne : (G.neighbors a).Nonempty := ⟨M a, BipOpenGraph.mem_neighbors.mpr hM⟩
  conv_lhs => unfold BipOpenGraph.rowShortfall
  rw [dite_eq_left hne]
  refine Finset.sup'_le hne _ fun l hl => ?_
  have h1 := G.sub_le_rowShortfall A M (BipOpenGraph.mem_neighbors.mp hl)
  rw [← sub_div]
  exact div_le_div_of_nonneg_right h1 hB.le

variable {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {d : F5Data k} {j₀ : ℕ}

/-- With an empty held chart, the inherited shortfall of the rebalanced grants is at most
`a_j / k` in units of the paying bank. -/
theorem payTable_shortfall (h : F5Hyp V inp d) (hinp : inp.Valid j₀ V)
    (hdense : inp.j ≤ GlobalComplexity.levelsH K) (hE : d.E = []) {st : Rebalanced k}
    (hreb : RebalOK V inp d st.G' st.xR)
    (hRdem : ∀ a, d.Ktax * d.demand a ≤ inp.mval V a (d.anchor st.xR).toSet)
    (hbank : ∀ a, 0 < actBank V inp d st a) (a : Fin k) :
    inp.G.rowShortfall (payTable V inp d st) d.M a ≤ a_tol TK.A_trial k inp.j / k := by
  have hval := h.ret_valid hinp hdense hreb hRdem (sE := 0) (sC := 0) (sR := 0)
    ⟨le_rfl, zero_le_one⟩ ⟨le_rfl, zero_le_one⟩ ⟨le_rfl, zero_le_one⟩
  have hsh := hval.shortfall a
  have hsc : (d.retAcct inp.G st.G' st.xR 0 0 0).effScore V inp = actScore V inp d st := by
    funext a' l'
    simp only [EnclosedAccount.effScore, F5Data.retAcct, F5Data.retE, TK.wslotRefundVal_append,
      refundVal_setStat, refundVal_plain, hE, actScore]
    simp [TK.wslotRefundVal]
  have hev : (d.retAcct inp.G st.G' st.xR 0 0 0).effVal V inp a = actBank V inp d st a := by
    rw [F5Data.effVal_retAcct, hE]
    unfold actBank F5Data.bankSet
    rw [mval_union a (C_disj_anchor h hreb.part st.xR) (CakeSlot.measurableSet _)]
    simp [TK.wslotEffVal]
  rw [hsc, hev] at hsh
  change inp.G.rowShortfall (actScore V inp d st) d.M a ≤ _ at hsh
  have hdiv := rowShortfall_div_le inp.G (actScore V inp d st) (actBank V inp d st) d.M
    (hbank a) (h.match_ret a)
  have hb := hbank a
  calc inp.G.rowShortfall (payTable V inp d st) d.M a
      ≤ inp.G.rowShortfall (actScore V inp d st) d.M a / actBank V inp d st a := hdiv
    _ ≤ a_tol TK.A_trial k inp.j / k * actBank V inp d st a / actBank V inp d st a :=
        div_le_div_of_nonneg_right hsh hb.le
    _ = a_tol TK.A_trial k inp.j / k := by field_simp

/-- **A batch with forcing losses gives a valid plan.** Suppose the held chart is empty, every
row values the paying bank positively, and every incidence of a nonempty batch `D` has forcing
loss at least `η ≥ k N^{-2000}` on the paying table. If deleting `D` is a charged leaf event,
then there is a valid plan that deletes exactly `D`. Its subsidies are the minimum subsidies of
the raised table (Section A.1). -/
theorem batchPlan_exists (h : F5Hyp V inp d) (hinp : inp.Valid j₀ V)
    (hdense : inp.j ≤ GlobalComplexity.levelsH K) (hE : d.E = []) {st : Rebalanced k}
    (hreb : RebalOK V inp d st.G' st.xR)
    (hRdem : ∀ a, d.Ktax * d.demand a ≤ inp.mval V a (d.anchor st.xR).toSet)
    (hbank : ∀ a, 0 < actBank V inp d st a)
    {D : Finset (Fin k × Fin k)} (hD : D ⊆ inp.G.edges) (hDne : D.Nonempty)
    {η : ℝ} (hη : (k : ℝ) * ypow k 2000 ≤ η)
    (hloss : ∀ i l, (i, l) ∈ D → inp.G.HasForcingLossAtLeast
      (OracleDensePrelim.perfectMatchings_nonempty hinp) (payTable V inp d st) η i l)
    {j' : ℕ} (hev : PhaseLeafEvent TK.c_ord_trial TK.c_sp_trial inp.inPB inp.inPT inp.G
      ⟨inp.G.edges \ D⟩ j') (hj' : j' ≤ inp.j) :
    ∃ pl : PayPlan k, pl.Valid V inp d st ∧ pl.G'' = ⟨inp.G.edges \ D⟩ ∧ pl.j' = j' := by
  classical
  have hk := d.hk
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hcard : (Fintype.card (Fin k) : ℝ) = k := by rw [Fintype.card_fin]
  set T := payTable V inp d st with hT
  have hMne := OracleDensePrelim.perfectMatchings_nonempty hinp
  obtain ⟨hMmem, hopt⟩ := OracleDensePrelim.optMatch_spec hinp T
  set M := OracleDensePrelim.optMatch inp T with hM
  set η' := min η (1 / (8 * k)) with hη'
  have hfl := floor_small hk
  have hypos := (ypow_pos hk 2000)
  have hη'lb : (k : ℝ) * ypow k 2000 ≤ η' := le_min hη hfl
  have hη'pos : 0 < η' := lt_of_lt_of_le (mul_pos hk0 hypos) hη'lb
  have hloss' : ∀ i l, (i, l) ∈ D → inp.G.HasForcingLossAtLeast hMne T η' i l :=
    fun i l hil => BipOpenGraph.hasForcingLossAtLeast_mono (min_le_left _ _) (hloss i l hil)
  set t := a_tol TK.A_trial k inp.j / k with ht
  have ht0 : 0 ≤ t := div_nonneg (a_tol_nonneg hk _ _) hk0.le
  have hshort : ∀ i, inp.G.rowShortfall T d.M i ≤ t :=
    payTable_shortfall h hinp hdense hE hreb hRdem hbank
  obtain ⟨hnotD, -, hsupp, hslackD, hsum, -⟩ :=
    BipOpenGraph.raisedTable_minSubsidy_properties hMne T
      (BipOpenGraph.mem_perfectMatchings.mpr h.match_ret) hMmem hopt ht0 hshort hη'pos hD hloss'
  rw [hcard] at hslackD hsum
  refine ⟨⟨inp.G, ⟨inp.G.edges \ D⟩, M, inp.G.minSubsidy (BipOpenGraph.raisedTable T D η') M,
    j', η' / k, Equiv.refl _, actScore V inp d st⟩, ⟨Finset.sdiff_subset, subset_rfl, ?_, ?_, hev,
    hj', hsupp, ?_, ?_, ?_, fun _ _ _ => rfl, fun a b hab hnot => absurd hab hnot⟩, rfl, rfl⟩
  · exact Finset.card_lt_card (Finset.sdiff_ssubset hD hDne)
  · intro a
    exact Finset.mem_sdiff.mpr ⟨BipOpenGraph.mem_perfectMatchings.mp hMmem a, hnotD a⟩
  · have hka := a_tol_le hk inp.j
    have hη'le : η' ≤ 1 / (8 * k) := min_le_right _ _
    have e1 : (k : ℝ) ^ 2 * (t + η' / k) = k * a_tol TK.A_trial k inp.j + k * η' := by
      rw [ht]; field_simp
    have e2 : (k : ℝ) * η' ≤ 1 / 8 := by
      calc (k : ℝ) * η' ≤ k * (1 / (8 * k)) := mul_le_mul_of_nonneg_left hη'le hk0.le
        _ = 1 / 8 := by field_simp
    calc ∑ l, inp.G.minSubsidy (BipOpenGraph.raisedTable T D η') M l
        ≤ (k : ℝ) ^ 2 * (t + η' / k) := hsum
      _ ≤ 1 / 4 := by rw [e1]; linarith
  · intro a l hal
    have haD : (a, l) ∈ D := by
      obtain ⟨h1, h2⟩ := Finset.mem_sdiff.mp hal
      by_contra hno
      exact h2 (Finset.mem_sdiff.mpr ⟨h1, hno⟩)
    exact hslackD a l haD
  · rw [le_div_iff₀ hk0]
    linarith [mul_comm (ypow k 2000) (k : ℝ)]

end Batch

/-! ## Part 6: The private-price plan (Lemma D.1) -/

section Scaling

variable {Buyer Title : Type*}

/-- Scaling a table, its row offsets and its title offsets scales the fit error. -/
lemma fitMaxError_smul (F : Finset (Buyer × Title)) (A : Buyer → Title → ℝ) (u : Buyer → ℝ)
    (p : Title → ℝ) {c : ℝ} (hc : 0 < c) :
    fitMaxError F (fun i l => c * A i l) (fun i => c * u i) (fun l => c * p l) =
      c * fitMaxError F A u p := by
  have hterm : ∀ e : Buyer × Title,
      |c * A e.1 e.2 - c * u e.1 - c * p e.2| = c * |A e.1 e.2 - u e.1 - p e.2| := by
    intro e
    rw [show c * A e.1 e.2 - c * u e.1 - c * p e.2 = c * (A e.1 e.2 - u e.1 - p e.2) by ring,
      abs_mul, abs_of_pos hc]
  apply le_antisymm
  · rw [fitMaxError_le_iff (mul_nonneg hc.le (fitMaxError_nonneg _ _ _ _))]
    intro e he
    rw [hterm]
    exact mul_le_mul_of_nonneg_left (abs_sub_le_fitMaxError A u p he) hc.le
  · rw [← le_div_iff₀' hc]
    rw [fitMaxError_le_iff (div_nonneg (fitMaxError_nonneg _ _ _ _) hc.le)]
    intro e he
    rw [le_div_iff₀' hc, ← hterm]
    exact abs_sub_le_fitMaxError (fun i l => c * A i l) (fun i => c * u i) (fun l => c * p l) he

variable [Fintype Buyer] [DecidableEq Buyer] [Fintype Title] [DecidableEq Title]

/-- The optimal private fit error scales with the table. -/
theorem optimalPrivateFit_b_smul {G : BipOpenGraph Buyer Title} {H : Finset Buyer} {d : ℕ}
    {A : Buyer → Title → ℝ} (fit : OptimalPrivateFit G H d A) {c : ℝ} (hc : 0 < c)
    (fit' : OptimalPrivateFit G H d (fun i l => c * A i l)) : fit'.b = c * fit.b := by
  have hg : fit'.g = c * fit.g := by
    apply le_antisymm
    · have h1 := fit'.is_min fit.S fit.S_subset fit.S_weight_le (fun i => c * fit.u i)
        (fun l => c * fit.p l)
      rw [fitMaxError_smul _ _ _ _ hc] at h1
      exact h1
    · have h1 := fit.is_min fit'.S fit'.S_subset fit'.S_weight_le (fun i => c⁻¹ * fit'.u i)
        (fun l => c⁻¹ * fit'.p l)
      have h3 := fitMaxError_smul (G.heavyPrivateEdges H d \ fit'.S) (fun i l => c * A i l)
        fit'.u fit'.p (inv_pos.mpr hc)
      have hA : (fun i l => c⁻¹ * (c * A i l)) = A := by
        funext i l; field_simp
      rw [hA] at h3
      change fit.g ≤ _ at h1
      rw [h3] at h1
      rw [← le_div_iff₀' hc, div_eq_inv_mul]
      exact h1
  unfold OptimalPrivateFit.b
  rw [hg]; ring

end Scaling

section PrivatePrice

variable {n K k : ℕ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {d : F5Data k}
  {j₀ : ℕ}

/-- **The private-price plan** (Section F.5, "For a private-price attainer"). If the fit of some
class `c`, on any table that differs from the paying table by row and title offsets on the
class's heavy private incidences, has error `b ≥ k N^{-2000}`, then Lemma D.1 gives a batch of
reciprocal-degree weight above `1/8` with forcing loss at least `b`, and its deletion is a valid
plan charged by `PhaseLeafEvent.privatePrice` at level `j`. -/
theorem privatePricePlan_exists (h : F5Hyp V inp d) (hinp : inp.Valid j₀ V)
    (hdense : inp.j ≤ GlobalComplexity.levelsH K) (hE : d.E = []) {st : Rebalanced k}
    (hreb : RebalOK V inp d st.G' st.xR)
    (hRdem : ∀ a, d.Ktax * d.demand a ≤ inp.mval V a (d.anchor st.xR).toSet)
    (hbank : ∀ a, 0 < actBank V inp d st a) {H : Finset (Fin k)} {A : Fin k → Fin k → ℝ}
    (fit : OptimalPrivateFit inp.G H (OracleDensePrelim.dLev inp) A)
    {r : Fin k → ℝ} {c : Fin k → ℝ}
    (hshift : ∀ e ∈ inp.G.heavyPrivateEdges H (OracleDensePrelim.dLev inp),
      payTable V inp d st e.1 e.2 = A e.1 e.2 + r e.1 + c e.2)
    (hb : (k : ℝ) * ypow k 2000 ≤ fit.b) :
    ∃ pl : PayPlan k, pl.Valid V inp d st ∧ pl.j' = inp.j ∧
      ∃ B ⊆ inp.G.heavyPrivateEdges H (OracleDensePrelim.dLev inp),
        pl.G'' = ⟨inp.G.edges \ B⟩ ∧ (1 : ℝ) / 8 < ∑ e ∈ B, inp.G.edgeWeight e := by
  classical
  have hk := d.hk
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  set T := payTable V inp d st
  have hMne := OracleDensePrelim.perfectMatchings_nonempty hinp
  obtain ⟨hMmem, hopt⟩ := OracleDensePrelim.optMatch_spec hinp T
  set M := OracleDensePrelim.optMatch inp T
  have hsupp : inp.G.IsSupportingSubsidy T M (inp.G.minSubsidy T M) :=
    inp.G.isSupportingSubsidy_minSubsidy hMne T hMmem hopt
  have hbpos : 0 < fit.b := lt_of_lt_of_le (mul_pos hk0 (ypow_pos hk 2000)) hb
  obtain ⟨B, hBsub, -, hwt, -, hloss, -⟩ := fit.exists_payable_subset hbpos hshift hMmem hsupp
  have hBH : B ⊆ inp.G.heavyPrivateEdges H (OracleDensePrelim.dLev inp) :=
    hBsub.trans (fit.payableEdges_subset _ _ _)
  have hBG : B ⊆ inp.G.edges := fun e he => (BipOpenGraph.mem_heavyPrivateEdges.mp (hBH he)).1
  have hBne : B.Nonempty := by
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    rw [hne, Finset.sum_empty] at hwt
    norm_num at hwt
  have hcut : levelCutoff K inp.j = OracleDensePrelim.dLev inp := by
    unfold levelCutoff OracleDensePrelim.dLev
    simp [hdense]
  have hev : PhaseLeafEvent TK.c_ord_trial TK.c_sp_trial inp.inPB inp.inPT inp.G
      ⟨inp.G.edges \ B⟩ inp.j := by
    refine OracleDenseStockPrelim.privatePrice_event (hinp.j₀_pos.trans hinp.j₀_le) hinp.j_le hBG
      (fun e he he' => (Finset.mem_sdiff.mp he').2 he) (fun e he => ?_) hwt.le
    rw [hcut]
    exact (BipOpenGraph.mem_heavyPrivateEdges.mp (hBH he)).2.2.2
  obtain ⟨pl, hpl, hG'', hj'⟩ := batchPlan_exists h hinp hdense hE hreb hRdem hbank hBG hBne hb
    (fun i l hil => hloss (i, l) hil) hev le_rfl
  exact ⟨pl, hpl, hj', B, hBH, hG'', hwt⟩

/-- Every row of class `c` reads new cake in the measure of the class representative. -/
lemma mval_cls (hinp : inp.Valid j₀ V) {c : Fin inp.numCls} {i : Fin k} (hi : inp.cls i = c)
    (S : Set ℝ) : inp.mval V i S = inp.mval V (inp.clsRep c) S := by
  unfold EnclosedLevelInput.mval EnclosedLevelInput.reader
  rw [hi, hinp.rep_cls c]

/-- **The private-price plan from the entrance fit.** Let `b` be the fit error of class `c` that
the preliminary stage computed on the normalized entrance table (`OracleDenseStockPrelim.fitC`).
Each new private grant has one value throughout its incoming class, and the class reads the
paying bank in one measure, so on the class's heavy private incidences the paying table is the
entrance table scaled by `σ_c(W) / B_c` plus title offsets. Hence the signal `g = b σ_c(W) / B_c`
in paying units (Section F.5, `g = b_u / B_u`) pays a private-price batch as soon as
`g ≥ k N^{-2000}`. -/
theorem privatePricePlan_of_entranceFit (h : F5Hyp V inp d) (hinp : inp.Valid j₀ V)
    (hdense : inp.j ≤ GlobalComplexity.levelsH K) (hE : d.E = []) {st : Rebalanced k}
    (hreb : RebalOK V inp d st.G' st.xR)
    (hRdem : ∀ a, d.Ktax * d.demand a ≤ inp.mval V a (d.anchor st.xR).toSet)
    (hbank : ∀ a, 0 < actBank V inp d st a) {sv : Fin k → ℝ}
    (hsv : ∀ a, sv a = inp.mval V a inp.W_slot.toSet) (c : Fin inp.numCls)
    (hb : (k : ℝ) * ypow k 2000 ≤
      sv (inp.clsRep c) / actBank V inp d st (inp.clsRep c) *
        (OracleDenseStockPrelim.fitC inp sv c).b) :
    ∃ pl : PayPlan k, pl.Valid V inp d st ∧ pl.j' = inp.j ∧
      ∃ B ⊆ inp.G.heavyPrivateEdges (OracleDenseStockPrelim.clsSet inp c)
          (OracleDensePrelim.dLev inp),
        pl.G'' = ⟨inp.G.edges \ B⟩ ∧ (1 : ℝ) / 8 < ∑ e ∈ B, inp.G.edgeWeight e := by
  classical
  set r := inp.clsRep c
  have hsr : 0 < sv r := by rw [hsv]; exact hinp.mval_pos r
  have hBr := hbank r
  set lam := sv r / actBank V inp d st r with hlam
  have hlam_pos : 0 < lam := div_pos hsr hBr
  set fit := OracleDenseStockPrelim.fitC inp sv c
  set fit' := chooseOptimalPrivateFit inp.G (OracleDenseStockPrelim.clsSet inp c)
    (OracleDensePrelim.dLev inp) (fun i l => lam * OracleDensePrelim.normTable inp sv i l)
  have hb' : fit'.b = lam * fit.b := optimalPrivateFit_b_smul fit hlam_pos fit'
  refine privatePricePlan_exists h hinp hdense hE hreb hRdem hbank fit' (r := fun _ => 0)
    (c := fun l => inp.mval V r (TK.slotListSet (d.rebGrants st.G' st.xR l)) /
      actBank V inp d st r) ?_ (by rw [hb']; exact hb)
  intro e he
  have hcls : inp.cls e.1 = c := by
    have := (BipOpenGraph.mem_heavyPrivateEdges.mp he).2.1
    simpa [OracleDenseStockPrelim.clsSet] using this
  have hbk : actBank V inp d st e.1 = actBank V inp d st r := by
    unfold actBank; exact mval_cls hinp hcls _
  have hsve : sv e.1 = sv r := by rw [hsv, hsv]; exact mval_cls hinp hcls _
  have hgr : inp.mval V e.1 (TK.slotListSet (d.rebGrants st.G' st.xR e.2)) =
      inp.mval V r (TK.slotListSet (d.rebGrants st.G' st.xR e.2)) := mval_cls hinp hcls _
  simp only [payTable, actScore, EnclosedLevelInput.score, OracleDensePrelim.normTable, hbk, hsve,
    hgr, hlam]
  field_simp
  ring

end PrivatePrice

/-! ## Part 7: A price attainer is funded when the reserve is empty -/

section Attainer

variable {n K k : ℕ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {d : F5Data k}
  {j₀ : ℕ}

/-- **A price attainer pays when there is no reserve.** Suppose `C` is empty and the anchor ends
at the mark of row `u`, so that `R_u ≤ K_tax D̂_u`, and the price part of the demand attains,
`D̂_u ≤ b σ_u(W)` with `b` the entrance fit error of `u`'s class. The paying bank of `u` is `R_u`
alone, so the signal is `g = b σ_u(W) / R_u ≥ 1 / K_tax`. If `K_tax k N^{-2000} ≤ 1`, the
private-price plan exists. -/
theorem privatePricePlan_of_attainer (h : F5Hyp V inp d) (hinp : inp.Valid j₀ V)
    (hdense : inp.j ≤ GlobalComplexity.levelsH K) (hE : d.E = []) (hC : d.C = none)
    {st : Rebalanced k} (hreb : RebalOK V inp d st.G' st.xR)
    (hRdem : ∀ a, d.Ktax * d.demand a ≤ inp.mval V a (d.anchor st.xR).toSet)
    (hbank : ∀ a, 0 < actBank V inp d st a) {sv : Fin k → ℝ}
    (hsv : ∀ a, sv a = inp.mval V a inp.W_slot.toSet) {u : Fin k}
    (hRu : inp.mval V u (d.anchor st.xR).toSet ≤ d.Ktax * d.demand u)
    (hdem : 0 < d.demand u)
    (hprice : d.demand u ≤ sv u * (OracleDenseStockPrelim.fitC inp sv (inp.cls u)).b)
    (hK : d.Ktax * ((k : ℝ) * ypow k 2000) ≤ 1) :
    ∃ pl : PayPlan k, pl.Valid V inp d st ∧ pl.j' = inp.j ∧
      ∃ B ⊆ inp.G.heavyPrivateEdges (OracleDenseStockPrelim.clsSet inp (inp.cls u))
          (OracleDensePrelim.dLev inp),
        pl.G'' = ⟨inp.G.edges \ B⟩ ∧ (1 : ℝ) / 8 < ∑ e ∈ B, inp.G.edgeWeight e := by
  refine privatePricePlan_of_entranceFit h hinp hdense hE hreb hRdem hbank hsv (inp.cls u) ?_
  set r := inp.clsRep (inp.cls u)
  have hcls : inp.cls u = inp.cls u := rfl
  have hbk : actBank V inp d st r = actBank V inp d st u := by
    unfold actBank; exact (mval_cls hinp hcls _).symm
  have hsvr : sv r = sv u := by rw [hsv, hsv]; exact (mval_cls hinp hcls _).symm
  have hbu : actBank V inp d st u = inp.mval V u (d.anchor st.xR).toSet := by
    unfold actBank F5Data.bankSet
    rw [hC]
    simp [optSet]
  rw [hbk, hsvr]
  have hB := hbank u
  have hKpos := h.Ktax_pos
  set b := (OracleDenseStockPrelim.fitC inp sv (inp.cls u)).b
  set y := (k : ℝ) * ypow k 2000
  have hBle : actBank V inp d st u ≤ d.Ktax * d.demand u := by rw [hbu]; exact hRu
  -- `y ≤ 1 / K_tax ≤ D̂_u / B_u ≤ σ_u(W) b / B_u`
  have h1 : y * actBank V inp d st u ≤ d.demand u := by
    calc y * actBank V inp d st u ≤ y * (d.Ktax * d.demand u) :=
          mul_le_mul_of_nonneg_left hBle
            (mul_pos (by exact_mod_cast d.hk) (ypow_pos d.hk 2000)).le
      _ = (d.Ktax * y) * d.demand u := by ring
      _ ≤ 1 * d.demand u := mul_le_mul_of_nonneg_right hK hdem.le
      _ = d.demand u := one_mul _
  rw [div_mul_eq_mul_div, le_div_iff₀ hB]
  linarith

end Attainer

/-! ## Part 8: The retained graph of the paying table -/

section Retained

variable {n K k : ℕ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {d : F5Data k}
  {j₀ : ℕ}

/-- **Deleting every incidence of forcing loss at least `η`.** This is the base payment graph
`G₀ = G.retainedGraph (matchingScore A) η` of Proposition 3.3.4 for the paying table `A`. If it
deletes some incidence and the deletion is a charged leaf event, it is a valid plan. -/
theorem retainedPlan_exists (h : F5Hyp V inp d) (hinp : inp.Valid j₀ V)
    (hdense : inp.j ≤ GlobalComplexity.levelsH K) (hE : d.E = []) {st : Rebalanced k}
    (hreb : RebalOK V inp d st.G' st.xR)
    (hRdem : ∀ a, d.Ktax * d.demand a ≤ inp.mval V a (d.anchor st.xR).toSet)
    (hbank : ∀ a, 0 < actBank V inp d st a) {η : ℝ} (hη : (k : ℝ) * ypow k 2000 ≤ η)
    (hdrop : (inp.G.retainedGraph (OracleDensePrelim.perfectMatchings_nonempty hinp)
      (BipOpenGraph.matchingScore (payTable V inp d st)) η).numEdges < inp.G.numEdges)
    {j' : ℕ} (hev : PhaseLeafEvent TK.c_ord_trial TK.c_sp_trial inp.inPB inp.inPT inp.G
      (inp.G.retainedGraph (OracleDensePrelim.perfectMatchings_nonempty hinp)
        (BipOpenGraph.matchingScore (payTable V inp d st)) η) j') (hj' : j' ≤ inp.j) :
    ∃ pl : PayPlan k, pl.Valid V inp d st ∧ pl.j' = j' ∧
      pl.G'' = inp.G.retainedGraph (OracleDensePrelim.perfectMatchings_nonempty hinp)
        (BipOpenGraph.matchingScore (payTable V inp d st)) η := by
  classical
  have hMne := OracleDensePrelim.perfectMatchings_nonempty hinp
  set G₀ := inp.G.retainedGraph hMne (BipOpenGraph.matchingScore (payTable V inp d st)) η
  have hsub : G₀.edges ⊆ inp.G.edges := inp.G.retainedGraph_edges_subset hMne _ η
  set D := inp.G.edges \ G₀.edges
  have hG₀ : (⟨inp.G.edges \ D⟩ : BipOpenGraph (Fin k) (Fin k)) = G₀ := by
    cases hG : G₀ with
    | mk E₀ =>
      have hE₀ : G₀.edges = E₀ := by rw [hG]
      congr 1
      rw [← hE₀]
      exact Finset.sdiff_sdiff_eq_self hsub
  have hDne : D.Nonempty := by
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hne
    have := Finset.card_le_card hne
    unfold BipOpenGraph.numEdges at hdrop
    omega
  have hloss : ∀ i l, (i, l) ∈ D → inp.G.HasForcingLossAtLeast hMne (payTable V inp d st) η i l := by
    intro i l hil
    obtain ⟨hG, hn⟩ := Finset.mem_sdiff.mp hil
    by_contra hno
    exact hn ((BipOpenGraph.mem_retainedGraph_edges _ _ _ _).mpr ⟨hG, hno⟩)
  rw [← hG₀] at hev
  obtain ⟨pl, hpl, hG'', hj'⟩ := batchPlan_exists h hinp hdense hE hreb hRdem hbank
    Finset.sdiff_subset hDne hη hloss hev hj'
  exact ⟨pl, hpl, hj', hG''.trans hG₀⟩

end Retained

/-! ## Part 9: The planner in the Section F.5 stage -/

section Wiring

variable {n K k : ℕ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {d : F5Data k}
  {j₀ : ℕ}

/-- `runF5SettleOrDivide` with the certified planner meets its specification. -/
theorem runF5_certPlan_spec {C_w : ℝ} (hCw : C_w_f5 ≤ C_w) (hinp : inp.Valid j₀ V)
    (hdense : inp.j ≤ GlobalComplexity.levelsH K) (h : F5Hyp V inp d) {br : BaseRec k}
    (hbr : br.OK V inp d) :
    SpecDep V
      (fun out q => (q : ℝ) ≤ (15 / 64 : ℝ) * levelWorkBudget C_w K inp.j ∧ out.Sem C_w V inp)
      (runF5SettleOrDivide inp d (certPlan inp d br)) :=
  runF5SettleOrDivide_spec hCw V inp hinp hdense d h _ (certPlan_sound h hbr)

/-- Read the base records, then run Section F.5 with the certified planner. -/
noncomputable def runF5WithRecords (inp : EnclosedLevelInput n K k) (d : F5Data k) :
    RWTree n (F5Outcome k) :=
  (readBaseRec inp d).bind fun br => runF5SettleOrDivide inp d (certPlan inp d br)

/-- **Section F.5 with the certified planner.** Reading the records and running the stage asks
at most `readBaseCost + 17 k + 4 |activeEdges| + 4` queries, and every outcome meets
`F5Outcome.Sem`. -/
theorem runF5WithRecords_spec (C_w : ℝ) (hCw : 0 ≤ C_w) (hinp : inp.Valid j₀ V)
    (hdense : inp.j ≤ GlobalComplexity.levelsH K) (h : F5Hyp V inp d) :
    RWTree.Spec V (F5Outcome.Sem C_w V inp)
      (readBaseCost inp d + (17 * k + 4 * inp.activeEdges.card + 4)) (runF5WithRecords inp d) :=
  (readBaseRec_spec h).bind fun _ hbr =>
    runF5SettleOrDivide_spec' C_w hCw h hinp hdense (certPlan_sound h hbr)

end Wiring

end LeanCubic.UpperBound.OracleDensePayPlan
