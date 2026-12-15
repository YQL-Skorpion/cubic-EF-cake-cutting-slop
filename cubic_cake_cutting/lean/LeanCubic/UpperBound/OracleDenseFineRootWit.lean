import LeanCubic.UpperBound.OracleDenseFineRootPass
import LeanCubic.UpperBound.OracleDenseFinePayExits
import LeanCubic.UpperBound.OracleDenseEqualCompComplete

namespace LeanCubic.UpperBound.OracleDenseFineRootWit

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
open LeanCubic.UpperBound.OracleDenseFinePayExits
open Set MeasureTheory
open scoped BigOperators

/-! ## Part 1: The runner that keeps the default layout at its calibrated exit

`OracleDenseFinePayExits.runProbeAndF5Fine` retains the layout opposite to the witness of a signed
attainer, whatever the funding test then decides. We want the calibrated exit to see the default
layout of the tail, since the tails measure their gaps on it. The funding test of Section F.5 is
decided before the stage reads the anchor: when the final attainer `u` has a positive demand, the
anchor holds exactly `K_tax D_u` for `u`, and both layouts keep the same reserve `C₀` in fine stock.
So, after the extension of the marks, we compare `K_tax D_u` with `N^{-85} c_u` ourselves. A funded
attainer keeps the layout of the exchange, and an unfunded one takes the default layout, where only
the calibrated exit can run (`sigDst`). -/

section RunnerL

open Classical

variable {n K k : ℕ}

/-- **The retained layout of a signed attainer**: the layout opposite to the witness when the final
attainer `u` is funded, `N^{-85} c_u ≤ K_tax D_u`, and the default layout otherwise. -/
noncomputable def sigDst (r : PrelimV2Ready n K k) (cb : FineCb n K k) (w : ExtraWit k)
    (dem : Fin k → ℝ) (u : Fin k) : Fin 2 :=
  if 0 < dem u ∧ ypow k 85 * r.st.c0 u ≤ KtaxF k * dem u then w.lay.rev else cb.defaultDst

/-- **The signed attainer**, as `OracleDenseFinePayExits.signedStage`, with the retained layout
chosen by `sigDst`. -/
noncomputable def signedStageL (inp : EnclosedLevelInput n K k) (r : PrelimV2Ready n K k)
    (st : DensePrelimState n K k) (steps : Fin 2 → List (ChildStep n K k))
    (recut : Fin 2 → Fin k → List CakeSlot) (cb : FineCb n K k) (res : RecutProbeRes k)
    (hk : 1 ≤ k) (marks : Fin k → ℝ) (u₀ : Fin k) : RWTree n (EnclosedLevelOutcome k) :=
  (TK.evalSlotListOnFinset [(sigWit cb res (demF st res cb) u₀).X] (readerSet inp)).bind fun fX =>
  (TK.evalSlotListOnFinset [(sigWit cb res (demF st res cb) u₀).Y] (readerSet inp)).bind fun fY =>
    if hbad : ∃ a, Fm k * r.full.sv a / (200 * k) <
        KtaxF k * |fX (inp.reader a) - fY (inp.reader a)| then
      .pure (excDisc inp r.full.sv (sigWit cb res (demF st res cb) u₀) fX fY hbad.choose)
    else
      (extMarks inp r.st.anchorHost (KtaxF k) (demF st res cb)
          (demOf st (extDt inp res cb (sigWit cb res (demF st res cb) u₀).ro
            fun a => fX (inp.reader a) - fY (inp.reader a)) cb.aux_p) marks).bind fun marks' =>
        afterMarksF inp r steps recut cb
          (demOf st (extDt inp res cb (sigWit cb res (demF st res cb) u₀).ro
            fun a => fX (inp.reader a) - fY (inp.reader a)) cb.aux_p) hk marks'
          (sigDst r cb (sigWit cb res (demF st res cb) u₀)
            (demOf st (extDt inp res cb (sigWit cb res (demF st res cb) u₀).ro
              fun a => fX (inp.reader a) - fY (inp.reader a)) cb.aux_p)
            (if marks' u₀ = marks' (topOf hk (demOf st (extDt inp res cb
                (sigWit cb res (demF st res cb) u₀).ro
                fun a => fX (inp.reader a) - fY (inp.reader a)) cb.aux_p) marks') then u₀
              else topOf hk (demOf st (extDt inp res cb (sigWit cb res (demF st res cb) u₀).ro
                fun a => fX (inp.reader a) - fY (inp.reader a)) cb.aux_p) marks'))
          (if marks' u₀ = marks' (topOf hk (demOf st (extDt inp res cb
              (sigWit cb res (demF st res cb) u₀).ro
              fun a => fX (inp.reader a) - fY (inp.reader a)) cb.aux_p) marks') then u₀
            else topOf hk (demOf st (extDt inp res cb (sigWit cb res (demF st res cb) u₀).ro
              fun a => fX (inp.reader a) - fY (inp.reader a)) cb.aux_p) marks')
          (some (sigWit cb res (demF st res cb) u₀, fun a => fX (inp.reader a) - fY (inp.reader a)))

/-- **Section F.5 after the probe**, as `OracleDenseFinePayExits.afterProbeF`, with the signed
stage of `signedStageL`. -/
noncomputable def afterProbeL (inp : EnclosedLevelInput n K k) (r : PrelimV2Ready n K k)
    (st : DensePrelimState n K k) (steps : Fin 2 → List (ChildStep n K k))
    (recut : Fin 2 → Fin k → List CakeSlot) (cb : FineCb n K k) (res : RecutProbeRes k) :
    RWTree n (EnclosedLevelOutcome k) :=
  if hk : 1 ≤ k then
    (markDem inp r.st.anchorHost (KtaxF k) (demF st res cb)).bind fun marks =>
      if 0 < demF st res cb (topOf hk (demF st res cb) marks) ∧
          cb.aux_p (topOf hk (demF st res cb) marks) ≠
            demF st res cb (topOf hk (demF st res cb) marks) ∧
          st.bErr (topOf hk (demF st res cb) marks) ≠
            demF st res cb (topOf hk (demF st res cb) marks) then
        signedStageL inp r st steps recut cb res hk marks (topOf hk (demF st res cb) marks)
      else afterMarksF inp r steps recut cb (demF st res cb) hk marks cb.defaultDst
        (topOf hk (demF st res cb) marks) none
  else .pure (nilF inp)

/-- **The probe and Section F.5 at the fine root**, with the funded payments built in and the
calibrated exit on the default layout. -/
noncomputable def runFineRootF5L (inp : EnclosedLevelInput n K k) (r : PrelimV2Ready n K k)
    (st : DensePrelimState n K k) (ext : DenseAuditExtData n K k)
    (steps : Fin 2 → List (ChildStep n K k)) (recut : Fin 2 → Fin k → List CakeSlot)
    (cb : FineCb n K k) : RWTree n (EnclosedLevelOutcome k) :=
  (runF5RecutProbe inp st ext (spareHost r) steps recut).bind fun o =>
    match o with
    | .inl out => .pure out
    | .inr res => afterProbeL inp r st steps recut cb res

end RunnerL

end LeanCubic.UpperBound.OracleDenseFineRootWit

namespace LeanCubic.UpperBound.OracleDenseFineRootWit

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
open LeanCubic.UpperBound.OracleDenseFinePayExits
open Set MeasureTheory
open scoped BigOperators

/-! ## Part 2: Section F.5 on the marks, with a calibrated exit of `5/64`

The calibrated exit of passed nominations pays from `C₀` with the calibrated exit of
`OracleDenseFinePrelim`, which needs `5/64` of the level budget. So we restate
`OracleDenseFinePayExits.afterMarksF_spec` with exits of `5/64`, which fits `11/64` in total. The
calibrated exit also learns what the funding test found at the attaining row, namely that its
anchor is below `N^{-85}` times its reserve. -/

section MarksL

open Classical

variable {n K k : ℕ} {C_w : ℝ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k}
  {j₀ : ℕ} {r : PrelimV2Ready n K k} {st : DensePrelimState n K k} {ext : DenseAuditExtData n K k}
  {steps : Fin 2 → List (ChildStep n K k)} {recut : Fin 2 → Fin k → List CakeSlot}
  {β : Type*} [DecidableEq β] {blk : Fin k → β}

/-- The cost of the stage on the marks, as `OracleDenseFinePayExits.fine_cost_le`, with an exit
of up to `5/64` of the level budget. -/
lemma fine_cost_le5 (hCw : OracleDenseF5Recut.C_w_f5_recut ≤ C_w) (hinp : inp.Valid j₀ V)
    (hdense : inp.j ≤ GlobalComplexity.levelsH K) {H₁ H₂ m₁ m₂ m₃ m₄ m₅ : ℕ}
    (hH₁ : H₁ ≤ divSlotCap K (inp.j + 1) + 3) (hH₂ : H₂ ≤ divSlotCap K (inp.j + 1) + 3)
    (hm₁ : m₁ ≤ restoreReadCost inp H₁ 0) (hm₂ : m₂ ≤ restoreReadCost inp H₂ 0)
    (hm₃ : m₃ ≤ 21 * k + 4 * inp.activeEdges.card + 4) (hm₄ : m₄ ≤ k)
    (hm₅ : (m₅ : ℝ) ≤ (5 / 64 : ℝ) * levelWorkBudget C_w K inp.j) :
    ((m₁ + (m₂ + (m₃ + (m₄ + m₅))) : ℕ) : ℝ) ≤ (11 / 64 : ℝ) * levelWorkBudget C_w K inp.j := by
  have hA1 := one_le_A hinp
  have hkA := k_le_A hinp
  have haud := hinp.audience
  unfold C_aud at haud
  have hdk := OracleDenseF5Recut.divSlotCap_mul_k_le hinp hdense
  set A := GlobalComplexity.budgetA K (inp.j - 1) with hA
  set act := inp.activeEdges.card
  have hcost : ∀ {H m : ℕ}, H ≤ divSlotCap K (inp.j + 1) + 3 → m ≤ restoreReadCost inp H 0 →
      (m : ℝ) ≤ A + 5 * k := by
    intro H m hH hm
    unfold restoreReadCost at hm
    have hm' : (m : ℝ) ≤ (H : ℝ) * k + k := by
      have : m ≤ H * k + k := by simpa using hm
      exact_mod_cast this
    have hHr : (H : ℝ) ≤ ((divSlotCap K (inp.j + 1) : ℕ) : ℝ) + 3 := by exact_mod_cast hH
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
    nlinarith
  have c1 := hcost hH₁ hm₁
  have c2 := hcost hH₂ hm₂
  have c3 : (m₃ : ℝ) ≤ 21 * k + 4 * (act : ℝ) + 4 := by exact_mod_cast hm₃
  have c4 : (m₄ : ℝ) ≤ k := by exact_mod_cast hm₄
  have hB : levelWorkBudget C_w K inp.j = C_w * (128 : ℝ) ^ (inp.j - 1) * A :=
    levelWorkBudget_eq_budgetA C_w K inp.j
  have hpow : (1 : ℝ) ≤ (128 : ℝ) ^ (inp.j - 1) := one_le_pow₀ (by norm_num)
  have hCw' : (30000 : ℝ) ≤ C_w := by unfold OracleDenseF5Recut.C_w_f5_recut at hCw; exact hCw
  have hA0 : 0 ≤ A := le_trans zero_le_one hA1
  have h6 : 30000 * A ≤ levelWorkBudget C_w K inp.j := by
    rw [hB]
    have : (30000 : ℝ) ≤ C_w * (128 : ℝ) ^ (inp.j - 1) := by nlinarith
    exact mul_le_mul_of_nonneg_right this hA0
  push_cast
  nlinarith

/-- **Section F.5 on the marks, with the funding test**, as
`OracleDenseFinePayExits.afterMarksF_spec`, with exits of up to `5/64` of the level budget. The
calibrated exit also learns that the attaining row's anchor is below `N^{-85}` times its reserve. -/
theorem afterMarksL_spec (hCw : OracleDenseF5Recut.C_w_f5_recut ≤ C_w)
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
      D.RV u < ypow k 85 * D.cV u →
      D.RV u < 1 / 4 * D.acct.effVal V inp u → ExitOK C_w V inp blk (5 / 64) (cb.runCal D))
    (haux : sig = none → ∀ D, FCtx C_w j₀ V inp r st ext steps recut (demOf st Dt cb.aux_p) dst D →
      Funded (demOf st Dt cb.aux_p) u D → cb.aux_p u = demOf st Dt cb.aux_p u →
      ExitOK C_w V inp blk (5 / 64) (cb.runAux D u))
    (hfit : sig = none → ∀ D, FCtx C_w j₀ V inp r st ext steps recut (demOf st Dt cb.aux_p) dst D →
      Funded (demOf st Dt cb.aux_p) u D → cb.aux_p u ≠ demOf st Dt cb.aux_p u →
      ExitOK C_w V inp blk (5 / 64) (fitExit inp D))
    (hexch : ∀ w zR, sig = some (w, zR) →
      ∀ D, FCtx C_w j₀ V inp r st ext steps recut (demOf st Dt cb.aux_p) dst D →
      Funded (demOf st Dt cb.aux_p) u D → ExitOK C_w V inp blk (5 / 64) (exchExit inp r D u w zR))
    (x : ℕ) (hx : x ≤ 4 * k) :
    SpecDep V (fun out q => ((x + q : ℕ) : ℝ) ≤ (11 / 64 : ℝ) * levelWorkBudget C_w K inp.j ∧
      AuditPost C_w V inp blk out)
      (afterMarksF inp r steps recut cb (demOf st Dt cb.aux_p) hk marks dst u sig) := by
  have hc := hh.ctx
  have hinp := hh.inp_valid
  have hr := hh.ready
  have hdense := hh.dense
  have hCw0 : 0 ≤ C_w := hh.hCw
  set dem := demOf st Dt cb.aux_p with hdem_def
  have hP := OracleDenseF5Recut.shellByPos_part hr hk dst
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
  have hcost : ∀ m₄ m₅ : ℕ, m₄ ≤ k → (m₅ : ℝ) ≤ (5 / 64 : ℝ) * levelWorkBudget C_w K inp.j →
      ((x + (m₁ + (m₂ + (m₃ + (m₄ + m₅)))) : ℕ) : ℝ) ≤
        (11 / 64 : ℝ) * levelWorkBudget C_w K inp.j := by
    intro m₄ m₅ h4 h5
    have h := fine_cost_le5 hCw hinp hdense (m₃ := x + m₃)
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
        exact (hcal _ (hctx hsmall) hdem hRu hquarter).mono fun out m₅ ⟨h5, hpost⟩ =>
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

end MarksL

end LeanCubic.UpperBound.OracleDenseFineRootWit

namespace LeanCubic.UpperBound.OracleDenseFineRootWit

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
open LeanCubic.UpperBound.OracleDenseFinePayExits
open Set MeasureTheory
open scoped BigOperators

/-! ## Part 3: The exits of the runner and its guarantee

A tail hands the runner its demands with their witnesses (`FineDemOK`) and two exits. The exit of a
funded auxiliary demand learns what `OracleDenseFinePayExits.FineCb.Valid.aux_spec` grants it
(`AuxCtxL`). The calibrated exit learns more than before (`CalCtxL`): its demand dominates the
probe's demand and the tail's demands, it runs on the default layout, and the attaining row's
anchor is below `N^{-85}` times its reserve. A tail can then compare its own demands with the
reserve, which `FineCb.Valid.cal_spec` did not allow. -/

section ExitsL

open Classical

variable {n K k : ℕ} {C_w : ℝ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k}
  {j₀ : ℕ} {r : PrelimV2Ready n K k} {st : DensePrelimState n K k} {ext : DenseAuditExtData n K k}
  {steps : Fin 2 → List (ChildStep n K k)} {recut : Fin 2 → Fin k → List CakeSlot}
  {β : Type*} [DecidableEq β] {blk : Fin k → β}

/-- **The demands of a tail**: the auxiliary and extra demands are nonnegative and fit the anchor,
and every positive extra demand has a good witness. -/
structure FineDemOK (V : Fin n → CakeValuation) (inp : EnclosedLevelInput n K k)
    (r : PrelimV2Ready n K k) (cb : FineCb n K k) : Prop where
  aux_nonneg : ∀ i, 0 ≤ cb.aux_p i
  aux_le : ∀ i, KtaxF k * cb.aux_p i ≤ Fm k * inp.mval V i inp.W_slot.toSet / (200 * k)
  extra_nonneg : ∀ i, 0 ≤ cb.extraD i
  extra_le : ∀ i, KtaxF k * cb.extraD i ≤ Fm k * inp.mval V i inp.W_slot.toSet / (200 * k)
  extra_wit : ∀ i, 0 < cb.extraD i → WitOK V inp r (cb.extraW i) i (cb.extraD i)

/-- **What the exit of a funded auxiliary demand knows**: the probe's result, the context of the
default layout after close shares, the funding of row `u`, and that the auxiliary demand attains
row `u`'s demand. -/
structure AuxCtxL (C_w : ℝ) (j₀ : ℕ) (V : Fin n → CakeValuation) (inp : EnclosedLevelInput n K k)
    (r : PrelimV2Ready n K k) (st : DensePrelimState n K k) (ext : DenseAuditExtData n K k)
    (steps : Fin 2 → List (ChildStep n K k)) (recut : Fin 2 → Fin k → List CakeSlot)
    (cb : FineCb n K k) (res : RecutProbeRes k) (u : Fin k) (D : SmallEData k) : Prop where
  probe : res.Valid V inp st ext (spareHost r) steps recut
  fctx : FCtx C_w j₀ V inp r st ext steps recut (demF st res cb) cb.defaultDst D
  funded : Funded (demF st res cb) u D
  attain : cb.aux_p u = demF st res cb u

/-- **What the calibrated exit knows**: the probe's result, a demand `dem` above the demand of the
probe and the tail, the context of the default layout after close shares for `dem`, every demand
below `N^{-83}` times its reserve, and the attaining row `u`'s anchor below `N^{-85}` times its
reserve and below a quarter of its account. -/
structure CalCtxL (C_w : ℝ) (j₀ : ℕ) (V : Fin n → CakeValuation) (inp : EnclosedLevelInput n K k)
    (r : PrelimV2Ready n K k) (st : DensePrelimState n K k) (ext : DenseAuditExtData n K k)
    (steps : Fin 2 → List (ChildStep n K k)) (recut : Fin 2 → Fin k → List CakeSlot)
    (cb : FineCb n K k) (res : RecutProbeRes k) (dem : Fin k → ℝ) (u : Fin k)
    (D : SmallEData k) : Prop where
  probe : res.Valid V inp st ext (spareHost r) steps recut
  dem_ge : ∀ a, demF st res cb a ≤ dem a
  fctx : FCtx C_w j₀ V inp r st ext steps recut dem cb.defaultDst D
  unfunded : ∀ a, KtaxF k * dem a < ypow k 83 * D.cV a
  unfR : D.RV u < ypow k 85 * D.cV u
  quarter : D.RV u < 1 / 4 * D.acct.effVal V inp u

/-- An exit within `4/64` of the level budget fits `5/64`. -/
lemma exitOK_mono45 (hB0 : 0 ≤ levelWorkBudget C_w K inp.j)
    {t : RWTree n (EnclosedLevelOutcome k)} (h : ExitOK C_w V inp blk (4 / 64) t) :
    ExitOK C_w V inp blk (5 / 64) t :=
  h.mono fun _ q ⟨hq, hp⟩ => ⟨hq.trans (by linarith), hp⟩

/-- **The reserve of the call**: `c_a^0 = v_a(C₀)`. -/
lemma c0_eq_C0 (hinp : inp.Valid j₀ V) (hr : r.Valid j₀ V inp) (a : Fin k) :
    r.st.c0 a = inp.mval V a r.lay.S.C0.toSet := by
  have hb : r.lay.S.bVal a = inp.mval V a r.lay.S.C0.toSet / inp.mval V a inp.W_slot.toSet := by
    rw [hr.stock_valid.hbVal a, OracleDenseC2Prelim.c2Bank_normVal hr.sv_eq
      (OracleDenseC2Prelim.sv_pos hinp hr.sv_eq)]
  rw [hr.c0_eq a, hb, div_mul_cancel₀ _ (hinp.mval_pos a).ne']

/-- **In fine stock an exit's reserve is `C₀`**, in either layout: `D.cV a = c_a^0`. -/
lemma fctx_cV {dem : Fin k → ℝ} {dst : Fin 2} {D : SmallEData k}
    (hfine : r.lay.S.kind = .fine) (hF : FCtx C_w j₀ V inp r st ext steps recut dem dst D)
    (a : Fin k) : D.cV a = r.st.c0 a := by
  have pf := hF.poolFacts hfine
  rw [hF.cV_eq a, pf.C_eq, c0_eq_C0 hF.ctx.inp_valid hF.ctx.ready a]
  simp [optSet, TK.slotListSet_singleton]

/-- **A funded attainer does not reach the calibrated exit.** -/
lemma fctx_cal_absurd {dem : Fin k → ℝ} {dst : Fin 2} {D : SmallEData k} {u : Fin k}
    (hfine : r.lay.S.kind = .fine) (hF : FCtx C_w j₀ V inp r st ext steps recut dem dst D)
    (hfd : 0 < dem u ∧ ypow k 85 * r.st.c0 u ≤ KtaxF k * dem u)
    (hRu : D.RV u < ypow k 85 * D.cV u) : False := by
  have h1 := (hF.poolFacts hfine).dem_le u
  rw [fctx_cV hfine hF u] at hRu
  linarith [hfd.2]

/-- **An unfunded attainer does not reach a funded exit.** -/
lemma fctx_fund_absurd {dem : Fin k → ℝ} {dst : Fin 2} {D : SmallEData k} {u : Fin k}
    (hfine : r.lay.S.kind = .fine) (hF : FCtx C_w j₀ V inp r st ext steps recut dem dst D)
    (hfd : ¬ (0 < dem u ∧ ypow k 85 * r.st.c0 u ≤ KtaxF k * dem u))
    (hfund : Funded dem u D) : False := by
  obtain ⟨hpos, hR, hge⟩ := hfund
  rw [fctx_cV hfine hF u, hR] at hge
  exact hfd ⟨hpos, hge⟩

/-- **The witness of a signed attainer is good**, as `OracleDenseFinePayExits.sigWit_ok`, from the
demands alone. -/
lemma sigWit_okL (hh : RunHyp C_w j₀ V inp blk r st ext steps recut) (hfh : FineHyp V inp r st)
    {cb : FineCb n K k} (hcb : FineDemOK V inp r cb)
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
/-- **The signed stage meets the guarantee** within the budget of the stage on the marks, as
`OracleDenseFinePayExits.signedStage_spec`, with its calibrated exit on the default layout. -/
theorem signedStageL_spec (hCw : C_w_f5_probe ≤ C_w)
    (hh : RunHyp C_w j₀ V inp blk r st ext steps recut) (hfh : FineHyp V inp r st)
    {cb : FineCb n K k} (hcb : FineDemOK V inp r cb)
    (hcal : ∀ res dem u D, CalCtxL C_w j₀ V inp r st ext steps recut cb res dem u D →
      ExitOK C_w V inp blk (5 / 64) (cb.runCal D))
    {res : RecutProbeRes k} (hres : res.Valid V inp st ext (spareHost r) steps recut) (hk : 1 ≤ k)
    {marks : Fin k → ℝ}
    (hm : ∀ a, MarkOKD V inp r.st.anchorHost (KtaxF k) (demF st res cb) a (marks a))
    {u₀ : Fin k} (hu₀ : u₀ = topOf hk (demF st res cb) marks) (hpos : 0 < demF st res cb u₀)
    (hDt : DtOf res cb.extraD u₀ = demF st res cb u₀) :
    SpecDep V (fun out q => ((k + q : ℕ) : ℝ) ≤ (11 / 64 : ℝ) * levelWorkBudget C_w K inp.j ∧
      AuditPost C_w V inp blk out) (signedStageL inp r st steps recut cb res hk marks u₀) := by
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
  have hw : WitOK V inp r w u₀ (dem u₀) := sigWit_okL hh hfh hcb hres hpos hDt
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
  unfold signedStageL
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
      exact max_le (max_le (hDt'fit a) (hh.same.bErr_fit' hr a)) (hcb.aux_le a)
    have hA := OracleDenseF5Recut.v2_anchor_val hinp hr a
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
  by_cases hfd : 0 < dem' uf ∧ ypow k 85 * r.st.c0 uf ≤ KtaxF k * dem' uf
  · -- a funded final attainer keeps the layout of the exchange
    have hdst : sigDst r cb w dem' uf = w.lay.rev := by unfold sigDst; rw [ite_eq_left hfd]
    rw [hdst]
    refine (afterMarksL_spec hCw' hh hcb.aux_le hres hk hD' hDt'0 hDt'fit hm' w.lay.rev uf huf
      (fun _ => hufpos) (some (w, zR))
      (fun D hF _ hRu _ => (fctx_cal_absurd hfh.fine hF hfd hRu).elim)
      (fun h => by cases h) (fun h => by cases h)
      (fun w' zR' hsome D hF hfund => by
        cases hsome
        exact exitOK_mono45 hB0 (exchExit_spec hCw hh hfh.fine hfh.route hF hfund hsig))
      (k + (mX + (mY + mE))) (by omega)).mono fun out q ⟨hq, hpost⟩ => ⟨?_, hpost⟩
    have e : k + (mX + (mY + (mE + q))) = k + (mX + (mY + mE)) + q := by omega
    rw [e]; exact hq
  · -- an unfunded final attainer takes the default layout, where only the calibrated exit runs
    have hdst : sigDst r cb w dem' uf = cb.defaultDst := by unfold sigDst; rw [ite_eq_right hfd]
    rw [hdst]
    refine (afterMarksL_spec hCw' hh hcb.aux_le hres hk hD' hDt'0 hDt'fit hm' cb.defaultDst uf huf
      (fun _ => hufpos) (some (w, zR))
      (fun D hF hd hRu hq => hcal res dem' uf D ⟨hres, hle, hF, hd, hRu, hq⟩)
      (fun h => by cases h) (fun h => by cases h)
      (fun w' zR' _ D hF hfund => (fctx_fund_absurd hfh.fine hF hfd hfund).elim)
      (k + (mX + (mY + mE))) (by omega)).mono fun out q ⟨hq, hpost⟩ => ⟨?_, hpost⟩
    have e : k + (mX + (mY + (mE + q))) = k + (mX + (mY + mE)) + q := by omega
    rw [e]; exact hq
/-- **Section F.5 after the probe, with the funded payments**, as
`OracleDenseFinePayExits.afterProbeF_spec`, with the calibrated exit on the default layout. -/
theorem afterProbeL_spec (hCw : C_w_f5_probe ≤ C_w)
    (hh : RunHyp C_w j₀ V inp blk r st ext steps recut) (hfh : FineHyp V inp r st)
    {cb : FineCb n K k} (hcb : FineDemOK V inp r cb)
    (haux : ∀ res u D, AuxCtxL C_w j₀ V inp r st ext steps recut cb res u D →
      ExitOK C_w V inp blk (5 / 64) (cb.runAux D u))
    (hcal : ∀ res dem u D, CalCtxL C_w j₀ V inp r st ext steps recut cb res dem u D →
      ExitOK C_w V inp blk (5 / 64) (cb.runCal D))
    {res : RecutProbeRes k} (hres : res.Valid V inp st ext (spareHost r) steps recut) :
    SpecDep V (fun out q => (q : ℝ) ≤ (11 / 64 : ℝ) * levelWorkBudget C_w K inp.j ∧
      AuditPost C_w V inp blk out) (afterProbeL inp r st steps recut cb res) := by
  have hinp := hh.inp_valid
  have hr := hh.ready
  have hk : 1 ≤ k := le_trans (by norm_num) hinp.two_le_k
  have hB0 : 0 ≤ levelWorkBudget C_w K inp.j := levelWorkBudget_nonneg hh.hCw K inp.j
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
      exact max_le (max_le (hDtfit a) (hh.same.bErr_fit' hr a)) (hcb.aux_le a)
    have hA := OracleDenseF5Recut.v2_anchor_val hinp hr a
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have hFW : 0 ≤ Fm k * inp.mval V a inp.W_slot.toSet :=
      mul_nonneg (Fm_pos hk).le (hinp.mval_pos a).le
    have : Fm k * inp.mval V a inp.W_slot.toSet / (200 * k) ≤
        99 / 100 * (Fm k * inp.mval V a inp.W_slot.toSet) := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    exact hfit.trans (this.trans hA)
  unfold afterProbeL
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
    refine (signedStageL_spec hCw hh hfh hcb hcal hres hk hm rfl hsg.1 hDt).mono
      fun out q ⟨hq, hpost⟩ => ⟨?_, hpost⟩
    have : ((m₀ + q : ℕ) : ℝ) ≤ ((k + q : ℕ) : ℝ) := by exact_mod_cast Nat.add_le_add_right hm₀ q
    exact this.trans hq
  · rw [ite_eq_right hsg]
    have hupos : (∃ a, 0 < demF st res cb a) → 0 < demF st res cb u₀ := fun hex =>
      (topOf_spec hk _ marks hex).1
    refine (afterMarksL_spec hCw' hh hcb.aux_le hres hk (Dt := DtOf res cb.extraD)
      (fun i => le_max_left _ _) hDt0 hDtfit hm cb.defaultDst u₀ rfl hupos none
      (fun D hF hd hRu hq => hcal res _ u₀ D ⟨hres, fun _ => le_rfl, hF, hd, hRu, hq⟩)
      (fun _ D hF hfund hA => haux res u₀ D ⟨hres, hF, hfund, hA⟩)
      (fun _ D hF hfund hA => by
        refine exitOK_mono45 hB0 (fitExit_spec hCw hh hfh.fine hF hfund ?_)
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

end ExitsL

end LeanCubic.UpperBound.OracleDenseFineRootWit

namespace LeanCubic.UpperBound.OracleDenseFineRootWit

open LeanCubic.UpperBound
open LeanCubic.UpperBound.TrialToolkit
open LeanCubic.UpperBound.OracleDenseTypes
open LeanCubic.UpperBound.OracleDenseAuditF5
open LeanCubic.UpperBound.OracleDenseAuditG3
open LeanCubic.UpperBound.OracleDenseF1Transfer
open LeanCubic.UpperBound.OracleDenseF1Complete
open LeanCubic.UpperBound.OracleDensePrelimV2
open LeanCubic.UpperBound.OracleDenseF5Probe
open LeanCubic.UpperBound.OracleDenseF5ProbeBridge
open LeanCubic.UpperBound.OracleDenseF5Recut (spareHost SmallEData)
open LeanCubic.UpperBound.OracleDenseC2Prelim (atom wI tI wO tO depot₀)
open LeanCubic.UpperBound.OracleDenseFinePayExits
open Set MeasureTheory
open scoped BigOperators

section RunnerSpec

open Classical

variable {n K k : ℕ} {C_w : ℝ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k}
  {j₀ : ℕ} {r : PrelimV2Ready n K k} {st : DensePrelimState n K k} {ext : DenseAuditExtData n K k}
  {steps : Fin 2 → List (ChildStep n K k)} {recut : Fin 2 → Fin k → List CakeSlot}
  {β : Type*} [DecidableEq β] {blk : Fin k → β}

/-- **The runner meets its guarantee**: within `16/64` of the level budget, every outcome has the
guarantee of the audit, given the probe's hypotheses, the fine regime, the tail's demands and two
exits of `5/64` each, on the contexts `AuxCtxL` and `CalCtxL`. The probe takes `5/64`, and the rest
of Section F.5 `11/64`. -/
theorem runFineRootF5L_spec (hCw : C_w_f5_probe ≤ C_w)
    (hh : RunHyp C_w j₀ V inp blk r st ext steps recut) (hfh : FineHyp V inp r st)
    {cb : FineCb n K k} (hcb : FineDemOK V inp r cb)
    (haux : ∀ res u D, AuxCtxL C_w j₀ V inp r st ext steps recut cb res u D →
      ExitOK C_w V inp blk (5 / 64) (cb.runAux D u))
    (hcal : ∀ res dem u D, CalCtxL C_w j₀ V inp r st ext steps recut cb res dem u D →
      ExitOK C_w V inp blk (5 / 64) (cb.runCal D)) :
    SpecDep V (fun out q => (q : ℝ) ≤ (16 / 64 : ℝ) * levelWorkBudget C_w K inp.j ∧
      AuditPost C_w V inp blk out) (runFineRootF5L inp r st ext steps recut cb) := by
  have hB0 : 0 ≤ levelWorkBudget C_w K inp.j := levelWorkBudget_nonneg hh.hCw K inp.j
  unfold runFineRootF5L
  refine (runF5RecutProbe_spec hCw hh.probeHyp).bind fun o m ⟨hm, hpost⟩ => ?_
  cases o with
  | inl out =>
      refine .pure ⟨?_, hpost⟩
      have : ((m + 0 : ℕ) : ℝ) = m := by simp
      rw [this]; linarith
  | inr res =>
      refine (afterProbeL_spec hCw hh hfh hcb haux hcal hpost).mono fun out q ⟨hq, hout⟩ =>
        ⟨?_, hout⟩
      push_cast
      linarith

end RunnerSpec

/-! ## Part 4: The runner with the interface of the root tails

The tails of `OracleDenseFineRootFinish` hand their demands to a `FineF5Runner` as an auxiliary
demand, an extra demand with its layout, and witnesses `OracleDenseFineRootFinish.ExtraWit`. We give
the runner of Part 1 the same interface (`FineF5RunnerL`). Its specification asks two more facts of
the state, both of which the root pipeline provides: every row is linked to its child's
representative (`ChildLink`, which `OracleDenseFinePayExits.FineHyp.link` needs), and the root
entrance has at most `500 A_{j-1}` edges (the route of the exchange's charging). The witnesses must
name their hosts among the whole special slots at the depot of the retained layout, other than the
anchor host (`ExtraWitOKL`). In exchange, the calibrated exit runs on the tail's default layout and
learns `CalCtxL`. -/

section Interface

open Classical

variable {n K k : ℕ}

/-- **The callbacks of the runner** built from the demands, witnesses, default layout and exits of
a tail. -/
noncomputable def cbOf (aux_p extraD : Fin k → ℝ) (extraLay : Fin k → Fin 2)
    (wit : Fin k → OracleDenseFineRootFinish.ExtraWit k) (dst : Fin 2)
    (runAux : SmallEData k → Fin k → RWTree n (EnclosedLevelOutcome k))
    (runCal : SmallEData k → RWTree n (EnclosedLevelOutcome k)) : FineCb n K k where
  aux_p := aux_p
  extraD := extraD
  extraW := fun i => ⟨extraLay i, (wit i).r_other, (wit i).s₁, (wit i).s₂, (wit i).X, (wit i).Y⟩
  defaultDst := dst
  runAux := runAux
  runCal := runCal

/-- **The witnesses of the extra demands**, with hosts among the whole special slots at the depot of
the retained layout other than the anchor host (`HostIdx`). Otherwise as
`OracleDenseFineRootFinish.ExtraWitOK`. -/
def ExtraWitOKL (V : Fin n → CakeValuation) (inp : EnclosedLevelInput n K k)
    (r : PrelimV2Ready n K k) (extraD : Fin k → ℝ) (extraLay : Fin k → Fin 2)
    (wit : Fin k → OracleDenseFineRootFinish.ExtraWit k) : Prop :=
  ∀ i, 0 < extraD i → (wit i).s₁ ≠ (wit i).s₂ ∧
    HostIdx (extraLay i).rev (wit i).s₁ ∧ HostIdx (extraLay i).rev (wit i).s₂ ∧
    (wit i).X.toSet ⊆ (atom r.lay.S (.sp (wit i).s₁)).toSet ∧
    (wit i).Y.toSet ⊆ (atom r.lay.S (.sp (wit i).s₂)).toSet ∧
    inp.mval V (wit i).r_other (wit i).X.toSet = inp.mval V (wit i).r_other (wit i).Y.toSet ∧
    (OracleDensePrelim.linkGraph inp).Reachable i (wit i).r_other ∧
    extraD i ≤ N_prec k ^ 5 * |inp.mval V i (wit i).X.toSet - inp.mval V i (wit i).Y.toSet|

/-- **The whole special slots at the depot**: a special slot other than the anchor host `6` among
those of `extraV2` is a host of `HostIdx`. -/
lemma hostIdx_of_extra {a : Fin 2} {s : Fin 8} (hs : s ∈ [wO a, tO a, 6, 2, 3, 7]) (h6 : s ≠ 6) :
    HostIdx a s := by
  have : ∀ (a : Fin 2) (s : Fin 8), s ∈ [wO a, tO a, 6, 2, 3, 7] → s ≠ 6 → HostIdx a s := by
    unfold HostIdx wO tO; decide
  exact this a s hs h6

variable {C_w : ℝ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {j₀ : ℕ}
  {r : PrelimV2Ready n K k}

/-- `ExtraWitOKL` gives `OracleDenseFineRootFinish.ExtraWitOK`, since the hosts of `HostIdx` are
whole at the depot. -/
lemma ExtraWitOKL.toExtraWitOK (hr : r.Valid j₀ V inp) {extraD : Fin k → ℝ}
    {extraLay : Fin k → Fin 2} {wit : Fin k → OracleDenseFineRootFinish.ExtraWit k}
    (h : ExtraWitOKL V inp r extraD extraLay wit) :
    OracleDenseFineRootFinish.ExtraWitOK V inp r extraD extraLay wit := by
  intro i hi
  obtain ⟨hne, h₁, h₂, hX, hY, heq, hreach, hle⟩ := h i hi
  exact ⟨hne, hX, hY, host_mem_placed hr h₁, host_mem_placed hr h₂, heq, hreach, hle⟩

/-- The demands and witnesses of a tail give `FineDemOK`. -/
lemma fineDemOK_of {aux_p extraD : Fin k → ℝ}
    (hDem : OracleDenseFineRootFinish.DemOK V inp aux_p extraD)
    {extraLay : Fin k → Fin 2} {wit : Fin k → OracleDenseFineRootFinish.ExtraWit k}
    (hW : ExtraWitOKL V inp r extraD extraLay wit) (dst : Fin 2)
    (runAux : SmallEData k → Fin k → RWTree n (EnclosedLevelOutcome k))
    (runCal : SmallEData k → RWTree n (EnclosedLevelOutcome k)) :
    FineDemOK V inp r (cbOf aux_p extraD extraLay wit dst runAux runCal) := by
  obtain ⟨h1, h2, h3, h4⟩ := hDem
  refine ⟨h1, h2, h3, h4, fun i hi => ?_⟩
  obtain ⟨hne, hh₁, hh₂, hX, hY, heq, hreach, hle⟩ := hW i hi
  exact ⟨hne, hh₁, hh₂, hX, hY, heq, hreach, hle⟩

/-- The facts of the fine regime from the root pipeline. -/
lemma fineHyp_of {st : DensePrelimState n K k} (hfine : r.lay.S.kind = .fine)
    (hlink : OracleDenseEqualCompComplete.ChildLink inp st)
    (hedges : (inp.G.numEdges : ℝ) ≤ 500 * GlobalComplexity.budgetA K (inp.j - 1))
    (hb0 : ∀ i, st.bErr i = 0) : FineHyp V inp r st :=
  ⟨hfine, fun i => Or.inl (hb0 i), hlink, Or.inr (Or.inl hedges)⟩

end Interface

section RunnerL'

variable {n K k : ℕ}

/-- **The runner of Section F.5 at the fine root, with linked children.** As
`OracleDenseFineRootFinish.FineF5Runner`, but its specification also asks `ChildLink` and the
sparse root entrance, its witnesses meet `ExtraWitOKL`, and its exits receive `AuxCtxL` and
`CalCtxL` within `5/64` each. -/
structure FineF5RunnerL where
  C_w_f5 : ℝ
  run : ∀ {n K k : ℕ}, EnclosedLevelInput n K k → PrelimV2Ready n K k → DensePrelimState n K k →
    DenseAuditExtData n K k → (Fin 2 → List (ChildStep n K k)) → (Fin 2 → Fin k → List CakeSlot) →
    (Fin k → ℝ) → (Fin k → ℝ) → (Fin k → Fin 2) → (Fin k → OracleDenseFineRootFinish.ExtraWit k) →
    Fin 2 → (SmallEData k → Fin k → RWTree n (EnclosedLevelOutcome k)) →
    (SmallEData k → RWTree n (EnclosedLevelOutcome k)) → RWTree n (EnclosedLevelOutcome k)
  spec : ∀ (C_w : ℝ), C_w_f5 ≤ C_w → ∀ {n K k : ℕ} (V : Fin n → CakeValuation) (j₀ : ℕ)
    (inp : EnclosedLevelInput n K k) {β : Type} [DecidableEq β] (blk : Fin k → β)
    (r : PrelimV2Ready n K k) (st : DensePrelimState n K k) (ext : DenseAuditExtData n K k)
    (steps : Fin 2 → List (ChildStep n K k)) (recut : Fin 2 → Fin k → List CakeSlot)
    (aux_p extraD : Fin k → ℝ) (extraLay : Fin k → Fin 2)
    (wit : Fin k → OracleDenseFineRootFinish.ExtraWit k)
    (dst : Fin 2) (runAux : SmallEData k → Fin k → RWTree n (EnclosedLevelOutcome k))
    (runCal : SmallEData k → RWTree n (EnclosedLevelOutcome k)),
    r.lay.S.kind = .fine → RunHyp C_w j₀ V inp blk r st ext steps recut →
    OracleDenseEqualCompComplete.ChildLink inp st →
    (inp.G.numEdges : ℝ) ≤ 500 * GlobalComplexity.budgetA K (inp.j - 1) →
    (∀ i, st.bErr i = 0) → OracleDenseFineRootFinish.DemOK V inp aux_p extraD →
    ExtraWitOKL V inp r extraD extraLay wit →
    (∀ res u D, AuxCtxL C_w j₀ V inp r st ext steps recut
      (cbOf aux_p extraD extraLay wit dst runAux runCal) res u D →
      ExitOK C_w V inp blk (5 / 64) (runAux D u)) →
    (∀ res dem u D, CalCtxL C_w j₀ V inp r st ext steps recut
      (cbOf aux_p extraD extraLay wit dst runAux runCal) res dem u D →
      ExitOK C_w V inp blk (5 / 64) (runCal D)) →
    SpecDep V (fun out q => (q : ℝ) ≤ (16 / 64 : ℝ) * levelWorkBudget C_w K inp.j ∧
      AuditPost C_w V inp blk out)
      (run inp r st ext steps recut aux_p extraD extraLay wit dst runAux runCal)

/-- **The runner of Part 1 is a `FineF5RunnerL`.** -/
noncomputable def fineF5RunnerL : FineF5RunnerL where
  C_w_f5 := C_w_f5_probe
  run := fun inp r st ext steps recut aux_p extraD extraLay wit dst runAux runCal =>
    runFineRootF5L inp r st ext steps recut (cbOf aux_p extraD extraLay wit dst runAux runCal)
  spec := by
    intro C_w hCw n K k V j₀ inp β _ blk r st ext steps recut aux_p extraD extraLay wit dst runAux
      runCal hfine hh hlink hedges hb0 hDem hW haux hcal
    exact runFineRootF5L_spec hCw hh (fineHyp_of hfine hlink hedges hb0)
      (fineDemOK_of hDem hW dst runAux runCal) haux hcal

end RunnerL'

end LeanCubic.UpperBound.OracleDenseFineRootWit

namespace LeanCubic.UpperBound.OracleDenseFineRootWit

open LeanCubic.UpperBound
open LeanCubic.UpperBound.TrialToolkit
open LeanCubic.UpperBound.OracleDenseTypes
open LeanCubic.UpperBound.OracleDenseH1Recut
open LeanCubic.UpperBound.OracleDenseBlockPrelim
open LeanCubic.UpperBound.OracleDensePrelimV2
open LeanCubic.UpperBound.OracleDenseFinePrelim
open Set MeasureTheory
open scoped BigOperators

/-! ## Part 5: The pipeline of a tail, with linked children

The root pipeline of `OracleDenseFineRootFinish.finePipe` refines the ready hand-off with
`OracleDenseSmallEPay.zeroMErrStage`, which changes only the tables of the children
(`OracleDenseEqualCompComplete.ZOKX.child_eq`). So, if the ready hand-off's children are linked,
so are the refined state's (`ZOKX.link`), and the last stage of a tail may use it. -/

section PipeL

open LeanCubic.UpperBound.OracleDenseSmallEPay (zeroMErrStage ZeroMErrHyp zeroMErrStage_spec)
open LeanCubic.UpperBound.OracleDenseF5ProbeBridge (RunHyp)
open LeanCubic.UpperBound.OracleDenseAuditG3 (DenseAuditExtData)
open LeanCubic.UpperBound.OracleDenseF1Complete
open LeanCubic.UpperBound.OracleDenseMaster (LoopI pairSteps MasterPost)
open LeanCubic.UpperBound.OracleDenseF5Probe (C_w_f5_probe)
open LeanCubic.UpperBound.OracleDenseFineRootTail (nilOut MidStage stHandOff zOK_of_post
  runDenseF1CoreS_spec frag2_intactS small_stages_le)
open LeanCubic.UpperBound.OracleDenseFineRootFinish (finePipe TailOf)

variable {n K k : ℕ} {C_w : ℝ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {j₀ : ℕ}

/-- **Specification of the pipeline, with linked children.** As
`OracleDenseFineRootFinish.finePipe_spec`, when the ready hand-off's children are linked: the last
stage may also use that the refined state's children are linked (`ChildLink`). -/
theorem finePipe_specL (hCw : C_w_f5_probe ≤ C_w) (hinp : inp.Valid j₀ V)
    (hdense : inp.j ≤ GlobalComplexity.levelsH K) (hroot : j₀ = inp.j)
    {β : Type} [DecidableEq β]
    (rec : (Fin k → β × Option (Fin n)) → EnclosedLevelInput n K k →
      RWTree n (EnclosedLevelOutcome k))
    (blk : Fin k → β) {b : ℕ}
    (hBb : (Finset.univ.image blk).card ≤
      (2 * GlobalComplexity.scaleT (GlobalComplexity.levelsH K) + 1) ^ b)
    (hb : b ≤ GlobalComplexity.levelsH K + 1)
    (hcontig : ContigBlk (blk ∘ (stockOrder k).symm))
    (hrec : ∀ (blk' : Fin k → β × Option (Fin n)) (c : EnclosedLevelInput n K k),
      c.j = inp.j + 1 → c.Valid j₀ V → ClassSizeInv K c →
      OracleEncBotFull.ActivePublicNotRetained K c →
      (Finset.univ.image blk').card ≤
        (2 * GlobalComplexity.scaleT (GlobalComplexity.levelsH K) + 1) ^ (b + 1) →
      SpecDep V (MasterPost C_w V c blk') (rec blk' c))
    {r : FinePrelimReady n K k} (hr : r.Valid j₀ V inp) (hz : ZeroMErrHyp V inp r.v2)
    (hcls : ∀ a, LoopI K (r.v2.st.layout a).child)
    (hlink : OracleDenseEqualCompComplete.ChildLink inp r.v2.st)
    {α : Type} (mid : MidStage n K k α) (tail : TailOf n K k α)
    (P : α → DensePrelimState n K k → DenseAuditExtData n K k →
      (Fin 2 → List (ChildStep n K k)) → (Fin 2 → Fin k → List CakeSlot) → Prop)
    (hmid : ∀ st ext steps recut, RunHyp C_w j₀ V inp blk r.v2 st ext steps recut →
      (∀ i, st.bErr i = 0) →
      SpecDep V (fun o q => (q : ℝ) ≤ (1 / 64 : ℝ) * levelWorkBudget C_w K inp.j ∧
        (∀ out, o = .inl out → AuditPost C_w V inp blk out) ∧
        (∀ x, o = .inr x → P x st ext steps recut)) (mid st ext steps recut))
    (htail : ∀ x st ext steps recut, RunHyp C_w j₀ V inp blk r.v2 st ext steps recut →
      (∀ i, st.bErr i = 0) → OracleDenseEqualCompComplete.ChildLink inp st → P x st ext steps recut →
      SpecDep V (fun out q => (q : ℝ) ≤ (16 / 64 : ℝ) * levelWorkBudget C_w K inp.j ∧
        AuditPost C_w V inp blk out) (tail x st ext steps recut)) :
    SpecDep V (fun out q => (q : ℝ) ≤ (20 / 64 : ℝ) * levelWorkBudget C_w K inp.j ∧
      AuditPost C_w V inp blk out) (finePipe rec blk inp r mid tail) := by
  have hCw0 : 0 ≤ C_w := le_trans (by unfold C_w_f5_probe; norm_num) hCw
  have hCw4 : (128 : ℝ) ^ 4 ≤ C_w := le_trans (by unfold C_w_f5_probe; norm_num) hCw
  have hBmax : (Finset.univ.image blk).card ≤ Bmax K := hBb.trans (pow_le_Bmax hb)
  have hL0 := levelWorkBudget_nonneg hCw0 K inp.j
  have hsmall := small_stages_le hCw hinp
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hA1 := one_le_A hinp
  unfold finePipe
  refine (SpecDep.of_spec (zeroMErrStage_spec (C_w := C_w) blk hinp hr.v2 hz)).bind
    fun z m₀ ⟨hz0, hm₀⟩ => ?_
  have hm₀' : (m₀ : ℝ) ≤ 6 * k := by exact_mod_cast hm₀
  rcases z with out | ⟨st, ext⟩
  · refine .pure ⟨?_, hz0.1⟩
    push_cast; linarith
  have hZ := zOK_of_post hinp hr hroot hz0
  have hZX := OracleDenseEqualCompComplete.zOKX_of_post hinp hr hz0
  refine (OracleDenseMasterV2.runChildLoops_pair_spec hCw4 rec hinp hdense blk hBb hrec hZ.st_valid
    (fun a => (hZ.loopI hcls a).1) (fun a => (hZ.loopI hcls a).2)).bind
    fun L m₁ ⟨hm₁, hch⟩ => ?_
  refine (runDenseF1CoreS_spec hCw0 hinp hdense hBmax hcontig hr hZ.st_valid hZ.ext_valid hZ.same
    hZ.co 0 (fun _ => .pure (nilOut inp)) hch).bind fun o m₂ ⟨hm₂, ho⟩ => ?_
  rcases o with out | recut
  · refine .pure ⟨?_, ho⟩
    push_cast; linarith
  have hh : RunHyp C_w j₀ V inp blk r.v2 st ext (pairSteps L.1 L.2) recut :=
    ⟨hCw0, hinp, hdense, hr.v2, hZ.same, hZ.st_valid, hZ.ext_valid, hZ.free, hch,
      fun a => (ho a).1, fun a => (ho a).2.1,
      fun a => frag2_intactS hinp hdense hBmax hcontig hr hZ.st_valid hZ.same hZ.co hch a (ho a).1,
      fun a => (ho a).2.2, hZ.co, hBmax, hcontig⟩
  refine (hmid st ext _ recut hh hZ.bErr0).bind fun x m₃ ⟨hm₃, hx1, hx2⟩ => ?_
  rcases x with out | x
  · refine .pure ⟨?_, hx1 out rfl⟩
    push_cast; linarith
  refine (htail x st ext _ recut hh hZ.bErr0 (hZX.link hlink) (hx2 x rfl)).mono
    fun out m₄ ⟨hm₄, hpost⟩ => ⟨?_, hpost⟩
  push_cast; linarith

end PipeL

/-! ## Part 6: The tail of a signed pair of the low window, without callbacks

As in `OracleDenseFineRootFinish.rootWitF5`, the witness `w` of the signed pair `(X, Y)` reads both
slots once more, and her separation becomes her extra demand of layout `0`, witnessed by the
reference buyer on `W_0` and the calibration host. These are the special slots `0` and `7`, whole
at the depot of layout `1` and different from the anchor host, so the witness meets `ExtraWitOKL`
(`witWit_okL`). The runner of Part 4 needs nothing else: the tail has no auxiliary demand, and the
calibrated exit is out of reach, since the extra demand of `w` exceeds `N^{-1328}` times her
reserve (`witL_cal_absurd`). So, the tail needs no callback at all (`runRootWitComplete_spec`). -/

section WitTailL

open LeanCubic.UpperBound.OracleDenseFineRootNonNeutral (resC)
open LeanCubic.UpperBound.OracleDenseFineRootComplete (W0 refBuyers)
open LeanCubic.UpperBound.OracleDenseFineCycleStage (eIn lowWit_unfunded_absurd)
open LeanCubic.UpperBound.OracleDenseF5ProbeBridge (RunHyp demOf DtOf le_demOf_D)
open LeanCubic.UpperBound.OracleDenseF5Recut (SmallEData)
open LeanCubic.UpperBound.OracleDenseAuditG3 (DenseAuditExtData)
open LeanCubic.UpperBound.OracleDenseAuditF5 (ypow Fm)
open LeanCubic.UpperBound.OracleDenseF1Transfer (KtaxF)
open LeanCubic.UpperBound.OracleDenseF1Complete (AuditPost)
open LeanCubic.UpperBound.OracleDenseSmallEPay (ZeroMErrHyp)
open LeanCubic.UpperBound.OracleDenseMaster (LoopI MasterPost)
open LeanCubic.UpperBound.OracleDenseF5Probe (C_w_f5_probe RecutProbeRes)
open LeanCubic.UpperBound.OracleDenseFineRootTail (nilOut witMid witMid_spec two_le_budget
  unfunded_le_tF)
open LeanCubic.UpperBound.OracleDenseFineRootFinish (finePipe witExtra witWit witDem_ok)
open LeanCubic.UpperBound.OracleDensePrelim (InRetained)
open LeanCubic.UpperBound.OracleDenseFinePayExits (FineCb HostIdx demF)

variable {n K k : ℕ} {C_w : ℝ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {j₀ : ℕ}
  {r : FinePrelimReady n K k}

/-- **The witness of the low-window tail meets `ExtraWitOKL`**: its hosts `W_0` and the calibration
host are the special slots `0` and `7`, whole at the depot of layout `1`. -/
lemma witWit_okL (hinp : inp.Valid j₀ V) (hr : r.Valid j₀ V inp) (hfine : r.v2.lay.S.kind = .fine)
    (hret : InRetained inp inp.r_ref) {res : CalibrationPrefixResult (Fin k)}
    (hres : r.v2.cal = some res) {w : Fin k} (hw : w ∈ refBuyers inp) {X Y : CakeSlot}
    (hX : X.toSet ⊆ (W0 r).toSet) (hY : Y.toSet ⊆ res.Z.toSet)
    (heq : inp.mval V inp.r_ref X.toSet = inp.mval V inp.r_ref Y.toSet) {v : ℝ × ℝ}
    (hv : v.1 = inp.mval V w X.toSet ∧ v.2 = inp.mval V w Y.toSet) :
    ExtraWitOKL V inp r.v2 (witExtra w v) (fun _ => 0) (witWit inp X Y) := by
  intro i hi
  obtain ⟨hne, hX', hY', -, -, heq', hreach, hle⟩ :=
    OracleDenseFineRootFinish.witWit_ok hinp hr hfine hret hres hw hX hY heq hv i hi
  have h0 : HostIdx (Fin.rev 0) (0 : Fin 8) := by unfold HostIdx; decide
  have h7 : HostIdx (Fin.rev 0) (7 : Fin 8) := by unfold HostIdx; decide
  exact ⟨hne, h0, h7, hX', hY', heq', hreach, hle⟩

/-- **The calibrated exit is out of reach** of a tail whose extra demand of row `w` covers her
separation of a signed pair of the low window. -/
theorem witL_cal_absurd (hinp : inp.Valid j₀ V) (hr : r.Valid j₀ V inp)
    (hfine : r.v2.lay.S.kind = .fine) (hpos : ∀ i, 0 < r.v2.lay.S.bVal i) {w : Fin k}
    {X Y : CakeSlot} (hgap : eIn k * resC r w / 8 ≤ inp.mval V w X.toSet - inp.mval V w Y.toSet)
    {st : DensePrelimState n K k} {ext : DenseAuditExtData n K k}
    {steps : Fin 2 → List (ChildStep n K k)} {recut : Fin 2 → Fin k → List CakeSlot}
    {cb : FineCb n K k} (hext : |inp.mval V w X.toSet - inp.mval V w Y.toSet| ≤ cb.extraD w)
    {res : RecutProbeRes k} {dem : Fin k → ℝ} {u : Fin k} {D : SmallEData k}
    (hctx : CalCtxL C_w j₀ V inp r.v2 st ext steps recut cb res dem u D) : False := by
  have hk : 1 ≤ k := le_trans (by norm_num) hinp.two_le_k
  have hc : 0 < resC r w := by
    show 0 < r.v2.st.c0 w
    rw [hr.v2.c0_eq]
    exact mul_pos (hpos w) (hinp.mval_pos w)
  have hcV := fctx_cV hfine hctx.fctx w
  have h1 := unfunded_le_tF hk (le_of_eq hcV) (hctx.unfunded w)
  have h2 : cb.extraD w ≤ dem w := by
    have e1 : cb.extraD w ≤ DtOf res cb.extraD w := le_max_right _ _
    have e2 : DtOf res cb.extraD w ≤ demF st res cb w :=
      le_demOf_D (st := st) (Dt := DtOf res cb.extraD) (aux := cb.aux_p) w
    exact (e1.trans e2).trans (hctx.dem_ge w)
  have htF : 0 ≤ OracleDenseFineNeutral.tF k := by
    unfold OracleDenseFineNeutral.tF; exact (OracleDenseC2Prelim.yp_pos hk _).le
  refine lowWit_unfunded_absurd hk hc hgap (hext.trans h2) ?_
  have : 0 ≤ OracleDenseFineNeutral.tF k * resC r w := mul_nonneg htF hc.le
  show dem w ≤ 2 * OracleDenseFineNeutral.tF k * r.v2.st.c0 w
  have e : OracleDenseFineNeutral.tF k * r.v2.st.c0 w = OracleDenseFineNeutral.tF k * resC r w :=
    rfl
  linarith

/-- No funded auxiliary demand when there is none. -/
lemma auxL_absurd_zero {st : DensePrelimState n K k} {ext : DenseAuditExtData n K k}
    {steps : Fin 2 → List (ChildStep n K k)} {recut : Fin 2 → Fin k → List CakeSlot}
    {r' : PrelimV2Ready n K k} {cb : FineCb n K k} {res : RecutProbeRes k} {u : Fin k}
    {D : SmallEData k} (h : AuxCtxL C_w j₀ V inp r' st ext steps recut cb res u D)
    (h0 : ∀ i, cb.aux_p i = 0) : False := by
  have h1 := h.funded.1
  rw [← h.attain, h0 u] at h1
  exact lt_irrefl 0 h1

/-- **The low-window tail**, with the runner of Part 4. -/
noncomputable def runRootWitComplete {β : Type} [DecidableEq β]
    (rec : (Fin k → β × Option (Fin n)) → EnclosedLevelInput n K k →
      RWTree n (EnclosedLevelOutcome k))
    (blk : Fin k → β) (inp : EnclosedLevelInput n K k) (r : FinePrelimReady n K k) (w : Fin k)
    (XS YS : CakeSlot) : RWTree n (EnclosedLevelOutcome k) :=
  finePipe rec blk inp r (witMid inp w XS YS) fun v st ext steps recut =>
    fineF5RunnerL.run inp r.v2 st ext steps recut (fun _ => 0) (witExtra w v) (fun _ => 0)
      (witWit inp XS YS) 0 (fun _ _ => .pure (nilOut inp)) fun _ => .pure (nilOut inp)

/-- **Specification of the low-window tail, without callbacks.** For a signed pair of the low
window whose witness lies in the reference buyer's retained component, on a sparse root entrance
whose ready hand-off has linked children, the tail returns an outcome with the guarantee of the
audit within `20/64` of the level budget. -/
theorem runRootWitComplete_spec (hCw : C_w_f5_probe ≤ C_w)
    (hinp : inp.Valid j₀ V) (hdense : inp.j ≤ GlobalComplexity.levelsH K) (hroot : j₀ = inp.j)
    (hedges : (inp.G.numEdges : ℝ) ≤ 500 * GlobalComplexity.budgetA K (inp.j - 1))
    {β : Type} [DecidableEq β]
    (rec : (Fin k → β × Option (Fin n)) → EnclosedLevelInput n K k →
      RWTree n (EnclosedLevelOutcome k))
    (blk : Fin k → β) {b : ℕ}
    (hBb : (Finset.univ.image blk).card ≤
      (2 * GlobalComplexity.scaleT (GlobalComplexity.levelsH K) + 1) ^ b)
    (hb : b ≤ GlobalComplexity.levelsH K + 1)
    (hcontig : OracleDenseBlockPrelim.ContigBlk (blk ∘ (stockOrder k).symm))
    (hrec : ∀ (blk' : Fin k → β × Option (Fin n)) (c : EnclosedLevelInput n K k),
      c.j = inp.j + 1 → c.Valid j₀ V → ClassSizeInv K c →
      OracleEncBotFull.ActivePublicNotRetained K c →
      (Finset.univ.image blk').card ≤
        (2 * GlobalComplexity.scaleT (GlobalComplexity.levelsH K) + 1) ^ (b + 1) →
      SpecDep V (MasterPost C_w V c blk') (rec blk' c))
    (hr : r.Valid j₀ V inp) (hfine : r.v2.lay.S.kind = .fine)
    {res : CalibrationPrefixResult (Fin k)} (hres : r.v2.cal = some res)
    (hpos : ∀ i, 0 < r.v2.lay.S.bVal i) (hret : InRetained inp inp.r_ref)
    (hz : ZeroMErrHyp V inp r.v2) (hcls : ∀ a, LoopI K (r.v2.st.layout a).child)
    (hlink : OracleDenseEqualCompComplete.ChildLink inp r.v2.st) {w : Fin k}
    (hw : w ∈ refBuyers inp) {XS YS : CakeSlot}
    (hX : XS.toSet ⊆ (W0 r).toSet) (hY : YS.toSet ⊆ res.Z.toSet)
    (heq : inp.mval V inp.r_ref XS.toSet = inp.mval V inp.r_ref YS.toSet)
    (hgap : eIn k * resC r w / 8 ≤ inp.mval V w XS.toSet - inp.mval V w YS.toSet)
    (hfit : KtaxF k * |inp.mval V w XS.toSet - inp.mval V w YS.toSet| ≤
      Fm k / (200 * k) * r.v2.full.sv w) :
    SpecDep V (fun out q => (q : ℝ) ≤ (20 / 64 : ℝ) * levelWorkBudget C_w K inp.j ∧
      AuditPost C_w V inp blk out) (runRootWitComplete rec blk inp r w XS YS) := by
  have h2 := two_le_budget hCw hinp
  unfold runRootWitComplete
  refine finePipe_specL hCw hinp hdense hroot rec blk hBb hb hcontig hrec hr hz hcls hlink _ _
    (fun v _ _ _ _ => v.1 = inp.mval V w XS.toSet ∧ v.2 = inp.mval V w YS.toSet)
    (fun st ext steps recut _ _ => (SpecDep.of_spec (witMid_spec inp w XS YS st ext steps recut)).mono
      fun o q ⟨⟨v, hv, h1, h2'⟩, hq⟩ => ⟨?_, ?_, ?_⟩)
    fun v st ext steps recut hh hb0 hlink' hv => ?_
  · exact le_trans (by exact_mod_cast hq) h2
  · intro out h; rw [hv] at h; exact nomatch h
  · intro v' h; rw [hv] at h; cases h; exact ⟨h1, h2'⟩
  have hext : |inp.mval V w XS.toSet - inp.mval V w YS.toSet| ≤ witExtra w v w := by
    show _ ≤ if w = w then |v.1 - v.2| else 0
    rw [ite_eq_left rfl, hv.1, hv.2]
  refine fineF5RunnerL.spec C_w hCw V j₀ inp blk r.v2 st ext steps recut _ _ _ _ _ _ _ hfine hh
    hlink' hedges hb0 (witDem_ok hinp hr hv hfit) (witWit_okL hinp hr hfine hret hres hw hX hY heq hv)
    (fun res' u D hctx => (auxL_absurd_zero hctx fun _ => rfl).elim) fun res' dem u D hctx => ?_
  exact (witL_cal_absurd hinp hr hfine hpos hgap hext hctx).elim

end WitTailL

end LeanCubic.UpperBound.OracleDenseFineRootWit

namespace LeanCubic.UpperBound.OracleDenseFineRootWit

open LeanCubic.UpperBound
open LeanCubic.UpperBound.TrialToolkit
open LeanCubic.UpperBound.OracleDenseTypes
open LeanCubic.UpperBound.OracleDenseH1Recut
open LeanCubic.UpperBound.OracleDenseBlockPrelim
open LeanCubic.UpperBound.OracleDensePrelimV2
open LeanCubic.UpperBound.OracleDenseFinePrelim
open Set MeasureTheory
open scoped BigOperators

/-! ## Part 7: A calibrated exit on one fixed placement

The calibrated exit of `OracleDenseFinePrelim` chooses an orientation of the pairs whose model
predicts progress, and it pays only if every such orientation has a certified plan. In fine stock a
flipped pair can move a row's table by much more than its reserve, so we cannot certify a plan for
every orientation. The nominations of Section F.4 were checked on the placement that the oriented
trial installed. So we pay on this placement alone: the movable pieces are none, the bases are the
grants of the account, and the model is the saved table in pool units (`fixP`). The placement then
pays as soon as its table predicts progress, since the account's matching has a small shortfall
(`fixP_pays`). Its cost, validity and fragmentation are those of the account
(`runFixedCalExit_spec`). -/

section FixedExit

open Classical
open OracleDenseC2Prelim
open LeanCubic.UpperBound.OracleDenseProp334
open LeanCubic.UpperBound.OracleDenseNarrowPay (costNarrow)
open LeanCubic.UpperBound.OracleDenseF1Complete (AuditPost)
open LeanCubic.UpperBound.OracleDenseAuditG3 (outGrants titleReaders)
open LeanCubic.UpperBound.OracleDenseAuditF5 (ypow ypow_pos ypow_le_one)
open LeanCubic.UpperBound.OracleDenseCompCalExit (thrC rowShortfall_le_of refundVal_zero floor_le_thrC)
open LeanCubic.UpperBound.OracleDenseEqualCompComplete (CalValidC frag2_calSavedC)

variable {n K k : ℕ}

/-- The model of the fixed placement: the saved table in pool units. -/
noncomputable def fixMdl (k : ℕ) : (Fin k → Fin k → ℝ) → (Fin k → ℝ) → (Fin 0 → Fin k → ℝ) →
    (Fin 0 → Bool) → Fin k → Fin k → ℝ :=
  fun T₀ bank _ _ a t => T₀ a t / bank a

/-- **The fixed placement of the calibrated exit**: the grants of the account as bases, no movable
pieces, the pool `[C₀]`, and the saved table in pool units as the model. -/
noncomputable def fixP (r : FinePrelimReady n K k) (X : CalExitIn n K k) (hk : 0 < k) :
    Placement k 0 (Fin 0 × Fin 2) (Fin 0 → Bool) :=
  directSwap hk X.acct r.v2.lay.S.C0 [] X.acct.grants (fun s => Fin.elim0 s) (fun s => Fin.elim0 s)
    (fun _ => X.thr) (fixMdl k)

/-- **The calibrated exit on the fixed placement**: pay a plan certified on the account's table
from `C₀`, in the stock's order. -/
noncomputable def runFixedCalExit (inp : EnclosedLevelInput n K k) (r : FinePrelimReady n K k)
    (X : CalExitIn n K k) : RWTree n (PlOutcome k) :=
  if hk : 0 < k then runPlacementOrd inp (fixP r X hk) (stockOrder k).symm else .pure .declined

variable {C_w : ℝ} {j₀ : ℕ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k}

/-- The fixed placement holds the grants of the account. -/
lemma hold_fixP (r : FinePrelimReady n K k) (X : CalExitIn n K k) (hk : 0 < k)
    (c : Fin 0 → Bool) : (fixP r X hk).hold c = fun t => X.acct.grants t ++ [] := by
  funext t
  unfold Placement.hold OracleLastStep2.ownedHold
  congr 1
  have : (Finset.univ.filter fun i : Fin 0 × Fin 2 => (fixP r X hk).own c i = t) = ∅ :=
    Finset.eq_empty_of_forall_notMem fun x _ => x.1.elim0
  rw [this, Finset.toList_empty]
  rfl

/-- The pool value of row `a` is its value of `C_0`. -/
lemma bankTrue_fixP (r : FinePrelimReady n K k) (X : CalExitIn n K k) (hk : 0 < k) (a : Fin k) :
    (fixP r X hk).bankTrue V inp a = inp.mval V a r.v2.lay.S.C0.toSet := by
  show inp.mval V a (TK.slotListSet [r.v2.lay.S.C0]) = _
  rw [TK.slotListSet_singleton]

lemma gTable_append_nil (g : Fin k → List CakeSlot) :
    gTable V inp (fun t => g t ++ []) = gTable V inp g := by
  funext a t
  simp only [List.append_nil]

/-- **The fixed placement is valid.** -/
theorem fixP_valid {β : Type*} [DecidableEq β] {blk : Fin k → β} {r : FinePrelimReady n K k}
    (hr : r.Valid j₀ V inp) {child : EnclosedLevelInput n K k} {X : CalExitIn n K k}
    (hX : CalValidC C_w j₀ V inp blk r child X) (hk : 0 < k) : (fixP r X hk).Valid V inp := by
  have hcov := hX.acct_valid.cover
  have hset : TK.slotListSet [r.v2.lay.S.C0] = r.v2.lay.S.C0.toSet := TK.slotListSet_singleton _
  refine directSwap_valid hX.acct_valid hX.acct_pos (List.pairwise_singleton _ _) ?_ ?_ ?_
  · rw [hset, hX.acct_E]
  · rw [hset]; exact C0_sub_W hr.v2
  · rw [hset]
    refine ⟨fun t => hcov.grants_pw t, fun t₁ t₂ hne => hcov.grants_disj hne,
      fun x => x.1.elim0, fun x => x.1.elim0, fun t x => x.1.elim0, ?_⟩
    have hrest : TK.slotListSet (X.acct.E.map TK.WeightedSlot.slot) = r.v2.lay.S.C0.toSet :=
      hX.acct_E
    have hU : (⋃ t, TK.slotListSet (X.acct.grants t)) = inp.W_slot.toSet \ r.v2.lay.S.C0.toSet := by
      have hc := hcov.cover
      rw [hrest] at hc
      have hd : Disjoint (⋃ t, TK.slotListSet (X.acct.grants t)) r.v2.lay.S.C0.toSet := by
        rw [Set.disjoint_iUnion_left]
        intro t
        have := hcov.grants_rest_disj t
        rwa [hrest] at this
      rw [← hc, Set.union_sdiff_right, hd.sdiff_eq_left]
    have h0 : (⋃ i : Fin 0 × Fin 2, TK.slotListSet ((fun x : Fin 0 × Fin 2 =>
        [(Fin.elim0 x.1 : Fin 2 → CakeSlot) x.2]) i)) = ∅ :=
      Set.iUnion_eq_empty.mpr fun i => i.1.elim0
    rw [h0, Set.union_empty, hU]

/-- The grants of a payment on the fixed placement satisfy the extended invariant. -/
theorem frag2_fixHold (hinp : inp.Valid j₀ V) (hdense : inp.j ≤ GlobalComplexity.levelsH K)
    {β : Type*} [DecidableEq β] {blk : Fin k → β}
    (hB : (Finset.univ.image blk).card ≤ Bmax K) (hc : ContigBlk (blk ∘ (stockOrder k).symm))
    {r : FinePrelimReady n K k} (hr : r.Valid j₀ V inp) {child : EnclosedLevelInput n K k}
    {X : CalExitIn n K k} (hX : CalValidC C_w j₀ V inp blk r child X) (hk : 0 < k)
    (c : Fin 0 → Bool) {pay : Fin k → List CakeSlot} (hpay : PayFam hk (stockOrder k) pay)
    (hpw : GrantsPW fun l => (fixP r X hk).hold c l ++ pay l) :
    DenseGrantsFrag2 K inp.j inp.G inp.reader blk fun l => (fixP r X hk).hold c l ++ pay l := by
  have e1 : (fun l => (fixP r X hk).hold c l ++ pay l) = fun l =>
      (placedL (flipLay r.v2.lay fun _ => false) X.dst l ++ (X.recut l ++ X.Xe l)) ++ pay l := by
    funext l
    rw [hold_fixP, flipLay_false, hX.acct_grants]
    simp
  rw [e1] at hpw ⊢
  exact OracleDenseFineRootTail.frag2_exitC hinp hdense hB hc hr X.dst hX.ctx hX.Xe_le _ hk hpay hpw

/-- The readings of the fixed placement cost at most `21002 A_{j-1}`. -/
theorem readCost_fixHold_le (hinp : inp.Valid j₀ V) (hdense : inp.j ≤ GlobalComplexity.levelsH K)
    {β : Type*} [DecidableEq β] {blk : Fin k → β}
    (hB : (Finset.univ.image blk).card ≤ Bmax K) (hc : ContigBlk (blk ∘ (stockOrder k).symm))
    {r : FinePrelimReady n K k} (hr : r.Valid j₀ V inp) {child : EnclosedLevelInput n K k}
    {X : CalExitIn n K k} (hX : CalValidC C_w j₀ V inp blk r child X) (hk : 0 < k)
    (c : Fin 0 → Bool) :
    (readCost inp ((fixP r X hk).hold c) : ℝ) ≤ 21002 * GlobalComplexity.budgetA K (inp.j - 1) := by
  have hpw : GrantsPW X.acct.grants :=
    GrantsPW.ofSetCover (OracleDenseAuditG3.SetCover.ofSlotCover hX.acct_valid.cover)
  have hfrag := frag2_calSavedC hinp hdense hB hc hr hX hk hpw
  have h := sum_titleReaders_le_of_frag2 hinp hfrag
  have e1 : readCost inp ((fixP r X hk).hold c) =
      ∑ l, (X.acct.grants l).length * (titleReaders inp l).card := by
    rw [hold_fixP]
    unfold readCost titleReaders
    simp
  rw [e1]
  have : (Dcoef + 10002) * GlobalComplexity.budgetA K (inp.j - 1) =
      21002 * GlobalComplexity.budgetA K (inp.j - 1) := by unfold Dcoef; ring
  linarith

/-- **The queries of the exit fit `(4/64)` of the level budget** for `C_w ≥ C_w_fine_prelim`. -/
theorem costNarrow_fix_le (hCw : C_w_fine_prelim ≤ C_w) (hinp : inp.Valid j₀ V)
    (hdense : inp.j ≤ GlobalComplexity.levelsH K)
    {β : Type*} [DecidableEq β] {blk : Fin k → β}
    (hB : (Finset.univ.image blk).card ≤ Bmax K) (hc : ContigBlk (blk ∘ (stockOrder k).symm))
    {r : FinePrelimReady n K k} (hr : r.Valid j₀ V inp) {child : EnclosedLevelInput n K k}
    {X : CalExitIn n K k} (hX : CalValidC C_w j₀ V inp blk r child X) (hk : 0 < k) :
    (costNarrow inp (fixP r X hk) : ℝ) ≤ (4 / 64 : ℝ) * levelWorkBudget C_w K inp.j := by
  classical
  set P := fixP r X hk
  set A := GlobalComplexity.budgetA K (inp.j - 1) with hAdef
  have hA1 := OracleDenseF1Complete.one_le_A hinp
  have hkA := OracleDenseF1Complete.k_le_A hinp
  have hact := OracleDenseF1Complete.active_le_A hinp
  have h0 := readCost_fixHold_le hinp hdense hB hc hr hX hk P.c₀
  obtain ⟨c, -, hcmax⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin 0 → Bool))
    Finset.univ_nonempty fun c => readCost inp (P.hold c)
  have hmax : (P.maxRead inp : ℝ) ≤ 21002 * A := by
    unfold Placement.maxRead
    rw [hcmax]
    exact readCost_fixHold_le hinp hdense hB hc hr hX hk c
  have hpool : P.pool.length = 1 := rfl
  have hoth : P.others.length = 0 := rfl
  have hcost : costNarrow inp P = readCost inp (P.hold P.c₀) +
      (1 * k + (1 + (0 * k + (P.maxRead inp + (P.payQ inp + 2 * (0 + 2)))))) := by
    unfold costNarrow; rw [hpool, hoth]
  have hpay : P.payQ inp = 1 + (0 + 1) + 3 * k + 2 * k * (0 + 1) + (k + inp.activeEdges.card) := by
    unfold Placement.payQ; rw [hoth]
  rw [hcost, hpay]
  push_cast
  have hCw' : (10 ^ 6 : ℝ) ≤ C_w := by unfold C_w_fine_prelim at hCw; exact hCw
  have hpow : (1 : ℝ) ≤ (128 : ℝ) ^ (inp.j - 1) := one_le_pow₀ (by norm_num)
  rw [levelWorkBudget_eq_budgetA]
  have hA0 : 0 ≤ A := by linarith
  have h1 : 10 ^ 6 * A ≤ C_w * (128 : ℝ) ^ (inp.j - 1) * A := by
    have : (10 ^ 6 : ℝ) ≤ C_w * (128 : ℝ) ^ (inp.j - 1) := by nlinarith
    exact mul_le_mul_of_nonneg_right this hA0
  nlinarith

/-- **The calibrated exit on the fixed placement**: within `(4/64)` of the level budget, every
verified outcome satisfies `AuditPost`, and the exit returns one whenever the placement pays. -/
theorem runFixedCalExit_spec (hCw : C_w_fine_prelim ≤ C_w) (hinp : inp.Valid j₀ V)
    (hdense : inp.j ≤ GlobalComplexity.levelsH K)
    {β : Type*} [DecidableEq β] {blk : Fin k → β}
    (hB : (Finset.univ.image blk).card ≤ Bmax K) (hc : ContigBlk (blk ∘ (stockOrder k).symm))
    {r : FinePrelimReady n K k} (hr : r.Valid j₀ V inp) {child : EnclosedLevelInput n K k}
    {X : CalExitIn n K k} (hX : CalValidC C_w j₀ V inp blk r child X) :
    SpecDep V (fun o q => (q : ℝ) ≤ (4 / 64 : ℝ) * levelWorkBudget C_w K inp.j ∧
        (∀ out, o = .done out → AuditPost C_w V inp blk out) ∧
        ∀ (hk : 0 < k) (hM : inp.G.perfectMatchings.Nonempty),
          (fixP r X hk).Pays V inp hM → ∃ out, o = .done out)
      (runFixedCalExit inp r X) := by
  classical
  have hk : 0 < k := by have := hinp.two_le_k; omega
  have hCw0 : 0 ≤ C_w := le_trans (le_of_lt C_w_fine_prelim_pos) hCw
  unfold runFixedCalExit
  rw [dite_eq_left hk]
  have hP := fixP_valid hr hX hk
  refine (SpecDep.of_spec (runPlacementOrd_spec C_w hCw0 hinp hdense hP rfl
    (stockOrder k).symm)).mono fun o q ⟨⟨hsem, hpays, hshape, hElen⟩, hq⟩ => ⟨?_, ?_, ?_⟩
  · exact le_trans (by exact_mod_cast hq) (costNarrow_fix_le hCw hinp hdense hB hc hr hX hk)
  · intro out hout
    subst hout
    obtain ⟨c, hsh⟩ := hshape
    rw [Equiv.symm_symm] at hsh
    have hpwO := OracleDenseF1Complete.grantsPW_outGrants hsem
    refine ⟨hsem, ?_, fun acct' kind h => ?_⟩
    · unfold DenseOutFrag2
      cases out with
      | completed g M => exact hsh.elim
      | continued g T G' M' A' =>
          obtain ⟨pay, hpay, hg⟩ := hsh
          show DenseGrantsFrag2 K inp.j inp.G inp.reader blk g
          have hpwg : GrantsPW g := hpwO
          rw [hg] at hpwg ⊢
          exact frag2_fixHold hinp hdense hB hc hr hX hk c hpay hpwg
      | earlyDivision acct kind =>
          show DenseGrantsFrag2 K inp.j inp.G inp.reader blk acct.grants
          have hpwg : GrantsPW acct.grants := hpwO
          rcases hsh with ⟨pay, hpay, hg⟩ | hg
          · rw [hg] at hpwg ⊢
            exact frag2_fixHold hinp hdense hB hc hr hX hk c hpay hpwg
          · rw [hg] at hpwg ⊢
            exact frag2_calSavedC hinp hdense hB hc hr hX hk hpwg
      | discrepancy D i₁ i₂ => exact hsh.elim
    · have h1 := hElen _ rfl acct' kind h
      have h2 : max 1 (3 * X.acct.E.length) ≤ 100 := max_le (by norm_num) (by
        have := hX.acct_E_len; show 3 * X.acct.E.length ≤ 100; omega)
      exact (h1.trans h2).trans (OracleDenseF1Complete.hundred_le_divSlotCap K inp.j)
  · intro hk' hM hpay
    exact hpays hM hpay

/-- **The fixed placement pays** when its table in pool units predicts progress and the account's
matching falls short by at most `t₀` of `C₀` with `8 k² t₀ ≤ 1`: the minimum subsidies of
Section A.1 certify a plan on the account's table. -/
theorem fixP_pays (hinp : inp.Valid j₀ V) {β : Type*} [DecidableEq β] {blk : Fin k → β}
    {r : FinePrelimReady n K k} {child : EnclosedLevelInput n K k} {X : CalExitIn n K k}
    (hX : CalValidC C_w j₀ V inp blk r child X) (hk : 0 < k)
    (hM : inp.G.perfectMatchings.Nonempty)
    (hc0 : ∀ a, 0 < inp.mval V a r.v2.lay.S.C0.toSet) (hthr : X.thr = thrC k)
    (hE0 : ∀ e ∈ X.acct.E, ∀ l, e.refund l = 0)
    {t₀ : ℝ} (ht₀ : 0 ≤ t₀) (ht₀s : 8 * (k : ℝ) ^ 2 * t₀ ≤ 1)
    (hshort : ∀ i, inp.G.rowShortfall (X.acct.effScore V inp) X.acct.M_acct i ≤
      t₀ * inp.mval V i r.v2.lay.S.C0.toSet)
    (hsel : ModelOK inp hM (fun a t => gTable V inp X.acct.grants a t /
      inp.mval V a r.v2.lay.S.C0.toSet) X.thr) :
    (fixP r X hk).Pays V inp hM := by
  classical
  have hk1 : 1 ≤ k := hk
  set T : Fin k → Fin k → ℝ := fun a t => gTable V inp X.acct.grants a t /
    inp.mval V a r.v2.lay.S.C0.toSet with hT
  have hsc_eq : ∀ c, (fun a l => gTable V inp ((fixP r X hk).hold c) a l /
      (fixP r X hk).bankTrue V inp a) = T := by
    intro c
    funext a l
    rw [hold_fixP, gTable_append_nil, bankTrue_fixP]
  have hmodel : ∀ c, (fixP r X hk).model V inp c = T := fun c => hsc_eq _
  refine ⟨?_, ⟨fun x => x.elim0, by rw [hmodel]; exact hsel⟩, fun c hc => ?_⟩
  · show ypow k 40 * (fixP r X hk).bankTrue V inp inp.r_ref ≤
      inp.mval V inp.r_ref r.v2.lay.S.C0.toSet
    rw [bankTrue_fixP]
    have h0 : 0 ≤ inp.mval V inp.r_ref r.v2.lay.S.C0.toSet := (V _).val_nonneg _
    have h1 := ypow_le_one hk1 40
    nlinarith
  rw [hmodel] at hc
  have hc' : ModelOK inp hM T X.thr := hc
  obtain ⟨hfew, hprog⟩ := hc'
  set G'' := keptGraph inp hM T X.thr with hG''
  set D := inp.G.edges \ G''.edges with hD
  have hsub : G''.edges ⊆ inp.G.edges := keptGraph_sub hM _ _
  have hDne : D.Nonempty := by
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hne
    have := Finset.card_le_card hne
    unfold BipOpenGraph.numEdges at hfew
    omega
  have hGD : (⟨inp.G.edges \ D⟩ : BipOpenGraph (Fin k) (Fin k)) = G'' :=
    bip_eq (Finset.sdiff_sdiff_eq_self hsub)
  have hloss : ∀ i l, (i, l) ∈ D → inp.G.HasForcingLossAtLeast
      (OracleDensePrelim.perfectMatchings_nonempty hinp)
      (fun a l => gTable V inp ((fixP r X hk).hold c) a l / (fixP r X hk).bankTrue V inp a)
      X.thr i l := by
    intro i l hil
    rw [hsc_eq]
    obtain ⟨hG, hn⟩ := Finset.mem_sdiff.mp hil
    by_contra hno
    exact hn ((BipOpenGraph.mem_retainedGraph_edges _ _ _ _).mpr ⟨hG, hno⟩)
  have hacct := hX.acct_valid
  have hM₀ : inp.G.IsPerfectMatching X.acct.M_acct := fun a => hacct.G_div_sub (hacct.matching a)
  have hshort' : ∀ a, inp.G.rowShortfall
      (fun a l => gTable V inp ((fixP r X hk).hold c) a l / (fixP r X hk).bankTrue V inp a)
      X.acct.M_acct a ≤ t₀ := by
    intro a
    rw [hsc_eq]
    refine rowShortfall_le_of hM₀ fun l hl => ?_
    have hb := hc0 a
    show gTable V inp X.acct.grants a l / inp.mval V a r.v2.lay.S.C0.toSet -
      gTable V inp X.acct.grants a (X.acct.M_acct a) / inp.mval V a r.v2.lay.S.C0.toSet ≤ t₀
    unfold gTable
    rw [ite_eq_left hl, ite_eq_left (hM₀ a), ← sub_div, div_le_iff₀ hb]
    have h1 := inp.G.sub_le_rowShortfall (X.acct.effScore V inp) X.acct.M_acct hl
    unfold EnclosedAccount.effScore at h1
    rw [refundVal_zero hE0, refundVal_zero hE0, add_zero, add_zero] at h1
    exact h1.trans (hshort a)
  have hη : (k : ℝ) * ypow k 2000 ≤ X.thr := by rw [hthr]; exact floor_le_thrC hk1
  have hprog' : Progress inp ⟨inp.G.edges \ D⟩ := by rw [hGD]; exact hprog
  obtain ⟨pl, hcert, hsc, -⟩ := lplan_exists hinp Finset.sdiff_subset hDne hη hloss hM₀ ht₀ ht₀s
    hshort' hprog'
  exact ⟨pl, hcert, hsc⟩

end FixedExit

end LeanCubic.UpperBound.OracleDenseFineRootWit

namespace LeanCubic.UpperBound.OracleDenseFineRootWit

open LeanCubic.UpperBound
open LeanCubic.UpperBound.TrialToolkit
open LeanCubic.UpperBound.OracleDenseTypes
open LeanCubic.UpperBound.OracleDenseH1Recut
open LeanCubic.UpperBound.OracleDenseBlockPrelim
open LeanCubic.UpperBound.OracleDensePrelimV2
open LeanCubic.UpperBound.OracleDenseFinePrelim
open Set MeasureTheory
open scoped BigOperators

/-! ## Part 8: The gaps of the nominations on the account of layout `0`

The calibrated exit pays on the account of layout `0` (`OracleDenseEqualCompStep.calIn`): the
pieces of the layout, the recut grants, and the child's held chart at the depot. We want its table
to lose every nominated edge `(i, l)` against the stopped matching `M`. The parent's table lies
below the common cap minus the debits (`parent_table_le`), and above it at an edge whose debits
are not clipped, which the probe records at the stopped matching (`unclipped`, with no compression
error). So, the table's gap of row `i` between `M i` and `l` is at least the gap of the two
comparison lists of the nomination, less the held chart at the depot (`gap_transfer`). -/

section GapTransfer

open Classical
open LeanCubic.UpperBound.OracleDenseProp334 (gTable)
open LeanCubic.UpperBound.OracleDenseAuditG3 (listVal DenseAuditExtData val_slotListSet_of_pw)
open LeanCubic.UpperBound.OracleDenseAuditF5 (mval_append mval_nonneg mval_mono pwDisj_append_iff
  PwDisj slotListSet_ite)
open LeanCubic.UpperBound.OracleDenseF5Recut (recHeld recMatch recHeld_of recMatch_of spareHost)
open LeanCubic.UpperBound.OracleDenseF5ProbeBridge (RunHyp)
open LeanCubic.UpperBound.OracleDenseG3F5Bridge (layReserve)
open LeanCubic.UpperBound.OracleDenseEqualCompStep (calIn calXe)
open LeanCubic.UpperBound.OracleDenseFineCycleStage (listGap)
open LeanCubic.UpperBound.OracleDenseFineRootPass (nomL nomR stopM)
open LeanCubic.UpperBound.OracleDenseC2Prelim (depot₀)

variable {n K k : ℕ} {C_w : ℝ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k}
  {j₀ : ℕ} {β : Type*} [DecidableEq β] {blk : Fin k → β}

/-- The value of a title's grants of `calIn`: the layout's pieces, the recut grants and the held
chart at the depot. -/
lemma mval_calIn_grants {r : FinePrelimReady n K k} {steps : Fin 2 → List (ChildStep n K k)}
    {recut : Fin 2 → Fin k → List CakeSlot}
    (hpw : PwDisj ((calIn inp r 0 steps recut).acct.grants x)) (a : Fin k) :
    inp.mval V a (TK.slotListSet ((calIn inp r 0 steps recut).acct.grants x)) =
      inp.mval V a (TK.slotListSet (placedL r.v2.lay 0 x)) +
        ((recut 0 x).map fun S => inp.mval V a S.toSet).sum +
        inp.mval V a (TK.slotListSet (calXe inp (steps 0) x)) := by
  have e : (calIn inp r 0 steps recut).acct.grants x =
      placedL r.v2.lay 0 x ++ (recut 0 x ++ calXe inp (steps 0) x) := rfl
  rw [e] at hpw ⊢
  obtain ⟨-, hpw2, hd1⟩ := pwDisj_append_iff.mp hpw
  obtain ⟨hpwR, -, hd2⟩ := pwDisj_append_iff.mp hpw2
  rw [mval_append a hd1, mval_append a hd2]
  have hR : inp.mval V a (TK.slotListSet (recut 0 x)) =
      ((recut 0 x).map fun S => inp.mval V a S.toSet).sum :=
    val_slotListSet_of_pw (V (inp.reader a)) hpwR
  rw [hR]
  ring

/-- **The gap of a nomination on the account of layout `0`.** For an edge `(i, l)` of the entrance,
the table of `calIn` gains at least the list gap of the nomination `(i, l)` at the stopped match of
row `i`, less row `i`'s value of the held chart. -/
theorem gap_transfer {r : FinePrelimReady n K k} {steps : Fin 2 → List (ChildStep n K k)}
    {recut : Fin 2 → Fin k → List CakeSlot}
    (hh : RunHyp C_w j₀ V inp blk r.v2 r.v2.st r.v2.ext steps recut)
    (hfine : r.v2.lay.S.kind = .fine) (hb0 : ∀ i, r.v2.st.bErr i = 0)
    {res : OracleDenseF5Probe.RecutProbeRes k}
    (hres : res.Valid V inp r.v2.st r.v2.ext (spareHost r.v2) steps recut)
    {t : ChildStep n K k} (ht : (steps 0).getLast? = some t) {i l : Fin k}
    (hil : (i, l) ∈ inp.G.edges) :
    listGap V inp i (nomL r.v2.ext recut (stopM inp steps) (i, l))
        (nomR r.v2.ext recut (stopM inp steps) (i, l)) -
        inp.mval V i (TK.wslotSet (OracleDenseHandOff.lastHeld t)) ≤
      gTable V inp (calIn inp r 0 steps recut).acct.grants i (stopM inp steps i) -
        gTable V inp (calIn inp r 0 steps recut).acct.grants i l := by
  have hc := hh.ctx
  have hr := hh.ready
  have hext := hh.ext_valid
  obtain ⟨-, -, hMR⟩ := hc.lastFacts 0 ht
  have hm : stopM inp steps i = OracleDenseHandOff.lastMatch t i := by
    unfold stopM; rw [recMatch_of ht]
  have him : (i, stopM inp steps i) ∈ inp.G.edges := by rw [hm]; exact hMR i
  have hlay : layReserve r.v2.st 0 = some r.v2.lay.S.C0 :=
    OracleDenseFinePayExits.layReserve_fineV2 hr hfine 0
  obtain ⟨hcov, -, -, -⟩ := OracleDenseEqualCompComplete.calIn_factsX hc 0 hlay ht
  set m := stopM inp steps i with hmdef
  set g := (calIn inp r 0 steps recut).acct.grants with hg
  have hgx : ∀ x, (i, x) ∈ inp.G.edges → gTable V inp g i x =
      inp.A_mod i x + r.v2.ext.placedVal 0 i x + ((recut 0 x).map fun S => inp.mval V i S.toSet).sum +
        inp.mval V i (TK.slotListSet (calXe inp (steps 0) x)) := by
    intro x hx
    unfold gTable EnclosedLevelInput.score
    rw [ite_eq_left hx, mval_calIn_grants (hcov.grants_pw x) i, hext.placedVal_eq 0 i x hx,
      hr.placed_eq 0 x]
    ring
  -- the debits bound the table from above at `l`, and from below at the stopped match
  have hle := hext.parent_table_le 0 i l hil
  have hge := hext.parent_table_ge 0 i m him (by rw [hm]; exact hres.unclipped 0 t ht i)
  rw [hb0 i, sub_zero] at hge
  -- the held chart at the depot
  have hXm : 0 ≤ inp.mval V i (TK.slotListSet (calXe inp (steps 0) m)) := mval_nonneg i _
  have hXl : inp.mval V i (TK.slotListSet (calXe inp (steps 0) l)) ≤
      inp.mval V i (TK.wslotSet (OracleDenseHandOff.lastHeld t)) := by
    unfold calXe
    rw [slotListSet_ite, recHeld_of ht]
    split_ifs
    · exact le_rfl
    · exact mval_mono i (Set.empty_subset _)
  -- the list gap
  have hgap : listGap V inp i (nomL r.v2.ext recut (stopM inp steps) (i, l))
      (nomR r.v2.ext recut (stopM inp steps) (i, l)) =
      listVal (V (inp.reader i)) (r.v2.ext.debits 0 i l) +
        ((recut 0 m).map fun S => inp.mval V i S.toSet).sum -
      (listVal (V (inp.reader i)) (r.v2.ext.debits 0 i m) +
        ((recut 0 l).map fun S => inp.mval V i S.toSet).sum) := by
    unfold listGap nomL nomR
    simp only [List.map_append, List.sum_append]
    rfl
  rw [hgap, hgx m him, hgx l hil]
  linarith

end GapTransfer

end LeanCubic.UpperBound.OracleDenseFineRootWit

namespace LeanCubic.UpperBound.OracleDenseFineRootWit

open LeanCubic.UpperBound
open LeanCubic.UpperBound.TrialToolkit
open LeanCubic.UpperBound.OracleDenseTypes
open LeanCubic.UpperBound.OracleDenseH1Recut
open LeanCubic.UpperBound.OracleDenseBlockPrelim
open LeanCubic.UpperBound.OracleDensePrelimV2
open LeanCubic.UpperBound.OracleDenseFinePrelim
open Set MeasureTheory
open scoped BigOperators

/-! ## Part 9: The calibrated exit of passed nominations

At the calibrated exit every demand is below `N^{-83}` times its reserve, and the attaining row's
anchor below `N^{-85}` times its reserve. The shares agree, so every row's anchor is below
`6 N^{-85}` of its reserve and its account at most three times its reserve (`calL_U_le`). Since the
held chart is at most `N^{-996}` of the account in effective value and at most `N^{84}` times that
physically, every row values it at most `3 N^{-912} c_a`. With the probe's bound, the account of
layout `0` then falls short by at most `10 N^{-912} c_a` in every row (`nomExit_short`).

These are the scales that decide the exit. A nominated true gap is at least `h_D c_i = N^{-844} c_i`,
which dwarfs both the held chart and the `k` shortfalls of the matching, so every nominated edge
leaves the kept graph of the account's table in pool units, and the placement predicts progress
(`modelOK_of_nominations`). A missing nomination needs `3 λ v_r(Z) < 2 v_r(E_0)` with
`λ = u_fee / (8 k) ≈ N^{-836}`, which the held chart cannot meet. So, the fixed placement of
Part 7 pays (`runFineNomCalExit_spec`). -/

section NomArith

open LeanCubic.UpperBound.OracleDenseAuditF5 (ypow ypow_pos ypow_le_one ypow_add' ypow_anti
  ypow_one k_mul_y ypow_def)

variable {k : ℕ}

/-- `k N^{-912} ≤ N^{-844} / 1000`. -/
lemma k_y912 (hk : 1 ≤ k) : (k : ℝ) * ypow k 912 ≤ ypow k 844 / 1000 := by
  have hy : (k : ℝ) * ypow k 1 = 1 / 1000 := by rw [ypow_one]; exact k_mul_y hk
  have e : ypow k 912 = ypow k 844 * (ypow k 1 * ypow k 67) := by
    rw [← ypow_add' k (show 1 + 67 = 68 by norm_num), ← ypow_add' k (show 844 + 68 = 912 by norm_num)]
  have h67 := ypow_le_one hk 67
  have h844 := (ypow_pos hk 844).le
  have e2 : (k : ℝ) * ypow k 912 = ypow k 844 * ypow k 67 * ((k : ℝ) * ypow k 1) := by rw [e]; ring
  rw [e2, hy]
  nlinarith

/-- `y912 ≤ k y912`. -/
lemma y912_le_k (hk : 1 ≤ k) : ypow k 912 ≤ (k : ℝ) * ypow k 912 := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have := (ypow_pos hk 912).le
  nlinarith

/-- `8 k² (10 N^{-912}) ≤ 1`. -/
lemma short_aff (hk : 1 ≤ k) : 8 * (k : ℝ) ^ 2 * (10 * ypow k 912) ≤ 1 := by
  have h1 := k_y912 hk
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hy : (k : ℝ) * ypow k 1 = 1 / 1000 := by rw [ypow_one]; exact k_mul_y hk
  have e : ypow k 844 = ypow k 1 * ypow k 843 := ypow_add' k (by norm_num)
  have h843 := ypow_le_one hk 843
  have hp1 := (ypow_pos hk 1).le
  have hkn : (k : ℝ) * ypow k 844 ≤ 1 / 1000 := by
    rw [e]
    have : (k : ℝ) * (ypow k 1 * ypow k 843) = (k * ypow k 1) * ypow k 843 := by ring
    rw [this, hy]; nlinarith
  have : 8 * (k : ℝ) ^ 2 * (10 * ypow k 912) = 80 * k * (k * ypow k 912) := by ring
  rw [this]
  have h2 : (k : ℝ) * ypow k 912 ≤ ypow k 844 / 1000 := h1
  have hk0 : (0 : ℝ) ≤ k := by positivity
  nlinarith

/-- The threshold of the exit, `η / (1000 k²)`, is below `N^{-912}`. -/
lemma thrC_le_y912 (hk : 1 ≤ k) : OracleDenseCompCalExit.thrC k ≤ ypow k 912 := by
  unfold OracleDenseCompCalExit.thrC OracleDenseC2Prelim.ηS
  rw [← ypow_eq_yp]
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h1 : ypow k 1411 ≤ ypow k 912 := ypow_anti hk (by norm_num)
  have hp := (ypow_pos hk 912).le
  have hk2 : (1 : ℝ) ≤ 1000 * (k : ℝ) ^ 2 := by nlinarith
  rw [div_le_iff₀ (by positivity)]
  have : ypow k 912 * 1 ≤ ypow k 912 * (1000 * (k : ℝ) ^ 2) := mul_le_mul_of_nonneg_left hk2 hp
  linarith

/-- `t_F = N^{-1328} ≤ N^{-912}`. -/
lemma tF_le_y912 (hk : 1 ≤ k) : OracleDenseFineNeutral.tF k ≤ ypow k 912 := by
  unfold OracleDenseFineNeutral.tF
  rw [← ypow_eq_yp]
  exact ypow_anti hk (by norm_num)

/-- **The nominations dwarf the exit's errors**: `thr + k (10 N^{-912}) + 3 N^{-912} ≤ h_D`. -/
lemma nom_arith (hk : 1 ≤ k) :
    OracleDenseCompCalExit.thrC k + k * (10 * ypow k 912) + 3 * ypow k 912 ≤
      OracleDenseFineCycleStage.hD k := by
  have h1 := k_y912 hk
  have h2 := y912_le_k hk
  have h3 := thrC_le_y912 hk
  have h844 := (ypow_pos hk 844).le
  have e : OracleDenseFineCycleStage.hD k = ypow k 844 := by
    unfold OracleDenseFineCycleStage.hD; rw [ypow_eq_yp]
  rw [e]
  nlinarith

/-- **A missing nomination needs a large held chart**: `6 N^{-912} < 3 λ` with `λ = u_fee / (8 k)`. -/
lemma held_lt_lamHi (hk : 1 ≤ k) : 6 * ypow k 912 < 3 * OracleDenseFineCycleStage.lamHi k := by
  have h1 := k_y912 hk
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have e : OracleDenseFineCycleStage.uFee k = ypow k 836 := by
    unfold OracleDenseFineCycleStage.uFee; rw [ypow_eq_yp]
  have h836 : ypow k 844 ≤ ypow k 836 := ypow_anti hk (by norm_num)
  have hp := ypow_pos hk 836
  unfold OracleDenseFineCycleStage.lamHi
  rw [e]
  rw [show 3 * (ypow k 836 / (8 * k)) = 3 * ypow k 836 / (8 * k) by ring,
    lt_div_iff₀ (by positivity)]
  nlinarith

end NomArith

end LeanCubic.UpperBound.OracleDenseFineRootWit

namespace LeanCubic.UpperBound.OracleDenseFineRootWit

open LeanCubic.UpperBound
open LeanCubic.UpperBound.TrialToolkit
open LeanCubic.UpperBound.OracleDenseTypes
open LeanCubic.UpperBound.OracleDenseH1Recut
open LeanCubic.UpperBound.OracleDenseBlockPrelim
open LeanCubic.UpperBound.OracleDensePrelimV2
open LeanCubic.UpperBound.OracleDenseFinePrelim
open Set MeasureTheory
open scoped BigOperators

section CalFacts

open Classical
open LeanCubic.UpperBound.OracleDenseAuditF5
open LeanCubic.UpperBound.OracleDenseAuditG3 (DenseAuditExtData)
open LeanCubic.UpperBound.OracleDenseG3Restore (held_effVal_nonneg)
open LeanCubic.UpperBound.OracleDenseF1Transfer (KtaxF)
open LeanCubic.UpperBound.OracleDenseF5Probe (RecutProbeRes)
open LeanCubic.UpperBound.OracleDenseF5Recut (SmallEData)
open LeanCubic.UpperBound.OracleDenseFinePayExits (FineCb FCtx unfunded_rows ypow_small gGap_le_tF)

variable {n K k : ℕ} {C_w : ℝ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k}
  {j₀ : ℕ} {r : PrelimV2Ready n K k} {st : DensePrelimState n K k} {ext : DenseAuditExtData n K k}
  {steps : Fin 2 → List (ChildStep n K k)} {recut : Fin 2 → Fin k → List CakeSlot}
  {cb : FineCb n K k} {res : RecutProbeRes k} {dem : Fin k → ℝ} {u : Fin k} {D : SmallEData k}

/-- **The calibrated exit keeps every account near its reserve**: every row's anchor is below
`6 N^{-85}` of its reserve, and its account is at most three times its reserve. -/
theorem calL_U_le (hfine : r.lay.S.kind = .fine)
    (hctx : OracleDenseFineRootWit.CalCtxL C_w j₀ V inp r st ext steps recut cb res dem u D)
    (a : Fin k) :
    D.RV a < 6 * ypow k 85 * D.cV a ∧ D.acct.effVal V inp a ≤ 3 * D.cV a := by
  have hF := hctx.fctx
  have hk : 1 ≤ k := le_trans (by norm_num) hF.ctx.inp_valid.two_le_k
  have pf := hF.poolFacts hfine
  have hyp := hF.hyp
  have hsem := hF.sem
  have hs0 : ∀ a, 0 ≤ D.d.sRec a := fun a => by
    rw [hyp.sRec a]; exact held_effVal_nonneg hyp.held hk _
  have hs : ∀ a, D.d.sRec a ≤ ypow k 996 * D.acct.effVal V inp a := fun a => by
    rw [hyp.sRec a]; exact hF.smallE a
  have he8 : ypow k 996 ≤ 1 / 8 := (ypow_small hk (by norm_num)).trans (by norm_num)
  obtain ⟨hall, -⟩ := unfunded_rows (e := ypow k 996) (g := gGap k) (t := ypow k 85)
    (s := D.d.sRec) (c := D.cV) (R := D.RV) (U := fun a => D.acct.effVal V inp a) he8
    (le_of_lt (by unfold gGap; exact ypow_pos hk _)) (gGap_le_tF hk) (ypow_pos hk 85).le
    (ypow_small hk (by norm_num)) pf.U_eq hsem.2.2.1 hs0 pf.RV0 hs
    (fun a b => by rw [hF.cV_eq a, hF.cV_eq b]; exact (hsem.2.2.2 a b).2.1)
    (fun a b => by rw [hF.RV_eq a, hF.RV_eq b]; exact (hsem.2.2.2 a b).2.2) hctx.unfR
  refine ⟨hall a, ?_⟩
  have hU := pf.U_eq a
  have hsa := hs a
  have hUa := hsem.2.2.1 a
  have hc0 := pf.cV0 a
  have h6 : 6 * ypow k 85 ≤ 1 := by
    have := ypow_small hk (show 1 ≤ 85 by norm_num); linarith
  have hR : D.RV a ≤ D.cV a := by
    have := hall a
    have : 6 * ypow k 85 * D.cV a ≤ 1 * D.cV a := mul_le_mul_of_nonneg_right h6 hc0
    linarith
  have hy : ypow k 996 * D.acct.effVal V inp a ≤ 1 / 8 * D.acct.effVal V inp a :=
    mul_le_mul_of_nonneg_right he8 hUa.le
  linarith

end CalFacts

end LeanCubic.UpperBound.OracleDenseFineRootWit

namespace LeanCubic.UpperBound.OracleDenseFineRootWit

open LeanCubic.UpperBound
open LeanCubic.UpperBound.TrialToolkit
open LeanCubic.UpperBound.OracleDenseTypes
open LeanCubic.UpperBound.OracleDenseH1Recut
open LeanCubic.UpperBound.OracleDenseBlockPrelim
open LeanCubic.UpperBound.OracleDensePrelimV2
open LeanCubic.UpperBound.OracleDenseFinePrelim
open Set MeasureTheory
open scoped BigOperators

section NomExit

open Classical
open LeanCubic.UpperBound.OracleDenseAuditF5
open LeanCubic.UpperBound.OracleDenseAuditG3 (DenseAuditExtData plainSlot)
open LeanCubic.UpperBound.OracleDenseG3Restore (held_effVal_nonneg)
open LeanCubic.UpperBound.OracleDenseG3F5Bridge (layReserve)
open LeanCubic.UpperBound.OracleDenseF1Transfer (KtaxF intactGrants)
open LeanCubic.UpperBound.OracleDenseF1Complete (AuditPost)
open LeanCubic.UpperBound.OracleDenseF5Probe (RecutProbeRes)
open LeanCubic.UpperBound.OracleDenseF5ProbeBridge (RunHyp DtOf le_demOf_D)
open LeanCubic.UpperBound.OracleDenseF5Recut (spareHost recHeld recMatch recHeld_of recMatch_of
  SmallEData)
open LeanCubic.UpperBound.OracleDenseC2Prelim (depot₀)
open LeanCubic.UpperBound.OracleDenseEqualCompStep (calIn calXe plainSlot_effVal lastTol_xi_le)
open LeanCubic.UpperBound.OracleDenseEqualCompComplete (CalValidC calIn_factsX)
open LeanCubic.UpperBound.OracleDenseFinePayExits (FineCb nilF)
open LeanCubic.UpperBound.OracleDenseProp334 (gTable ModelOK PlOutcome)
open LeanCubic.UpperBound.OracleDenseFineRootPass (OrientedReady OrientedOK NomFacts stopM
  cyc_edge_mem)
open LeanCubic.UpperBound.OracleDenseFineRootComplete (refBuyers ref_mem_refBuyers root_cal_ref)
open LeanCubic.UpperBound.OracleDenseFineRootNonNeutral (resC modelOK_of_nominations)
open LeanCubic.UpperBound.OracleDenseFineCycleStage (nom_not_kept lamHi lamHi_pos)
open LeanCubic.UpperBound.OracleDenseFineRootTail (unfunded_le_tF)
open LeanCubic.UpperBound.OracleDenseCompCalExit (rowShortfall_le_of refundVal_zero)

variable {n K k : ℕ}

/-- **The calibrated exit of passed nominations** (Sections F.4 and F.5): the fixed placement on
the account of layout `0`, paid from `C₀`. -/
noncomputable def runFineNomCalExit (inp : EnclosedLevelInput n K k) (r : FinePrelimReady n K k)
    (steps : Fin 2 → List (ChildStep n K k)) (recut : Fin 2 → Fin k → List CakeSlot) :
    RWTree n (EnclosedLevelOutcome k) :=
  (runFixedCalExit inp r (calIn inp r 0 steps recut)).map fun o =>
    match o with
    | .done out => out
    | .declined => nilF inp

variable {C_w : ℝ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {j₀ : ℕ}
  {β : Type*} [DecidableEq β] {blk : Fin k → β}

/-- **The held chart and the shortfall at the calibrated exit.** On the default layout `0`, every
row values the child's held chart at most `3 N^{-912} c_a`, and the account of layout `0` falls
short by at most `10 N^{-912} c_a`. -/
theorem nomExit_short {r : FinePrelimReady n K k} {steps : Fin 2 → List (ChildStep n K k)}
    {recut : Fin 2 → Fin k → List CakeSlot}
    (hh : RunHyp C_w j₀ V inp blk r.v2 r.v2.st r.v2.ext steps recut)
    (hfine : r.v2.lay.S.kind = .fine) (hb0 : ∀ i, r.v2.st.bErr i = 0)
    {cb : FineCb n K k} (hdst : cb.defaultDst = 0) {res : RecutProbeRes k} {dem : Fin k → ℝ}
    {u : Fin k} {D : SmallEData k}
    (hctx : CalCtxL C_w j₀ V inp r.v2 r.v2.st r.v2.ext steps recut cb res dem u D)
    {t : ChildStep n K k} (ht : (steps 0).getLast? = some t) :
    (∀ a, inp.mval V a (TK.wslotSet (OracleDenseHandOff.lastHeld t)) ≤
      3 * ypow k 912 * r.v2.st.c0 a) ∧
    ∀ a, inp.G.rowShortfall ((calIn inp r 0 steps recut).acct.effScore V inp)
      (calIn inp r 0 steps recut).acct.M_acct a ≤ 10 * ypow k 912 * r.v2.st.c0 a := by
  have hc := hh.ctx
  have hinp := hh.inp_valid
  have hdense := hh.dense
  have hr := hh.ready
  have hk : 1 ≤ k := hc.hk
  have hF := hctx.fctx
  rw [hdst] at hF
  have hlay := OracleDenseFinePayExits.layReserve_fineV2 hr hfine 0
  obtain ⟨-, -, hshortR, hphys⟩ := calIn_factsX hc 0 hlay ht
  have hheldR := (hc.lastFacts 0 ht).2.1
  have hcV : ∀ a, D.cV a = r.v2.st.c0 a := fctx_cV hfine hF
  have hE : D.d.E = OracleDenseHandOff.lastHeld t := by
    obtain ⟨_, _, _, _, hd⟩ := hF.data
    rw [hd]; exact recHeld_of ht
  have hev : ∀ a, TK.wslotEffVal (V (inp.reader a)) (OracleDenseHandOff.lastHeld t) ≤
      ypow k 996 * D.acct.effVal V inp a := fun a => by rw [← hE]; exact hF.smallE a
  have hU3 : ∀ a, D.acct.effVal V inp a ≤ 3 * r.v2.st.c0 a := fun a => by
    rw [← hcV a]; exact (calL_U_le hfine hctx a).2
  have hc0nn : ∀ a, 0 ≤ r.v2.st.c0 a := fun a => by
    rw [← hcV a]; exact (hF.poolFacts hfine).cV0 a
  have hy : ypow k 996 = ypow k 84 * ypow k 912 := ypow_add' k (by norm_num)
  have hev3 : ∀ a, TK.wslotEffVal (V (inp.reader a)) (OracleDenseHandOff.lastHeld t) ≤
      ypow k 996 * (3 * r.v2.st.c0 a) := fun a =>
    (hev a).trans (mul_le_mul_of_nonneg_left (hU3 a) (ypow_pos hk _).le)
  have hheld : ∀ a, inp.mval V a (TK.wslotSet (OracleDenseHandOff.lastHeld t)) ≤
      3 * ypow k 912 * r.v2.st.c0 a := by
    intro a
    have h1 := (hphys a).trans (hev3 a)
    have e : ypow k 996 * (3 * r.v2.st.c0 a) = ypow k 84 * (3 * ypow k 912 * r.v2.st.c0 a) := by
      rw [hy]; ring
    rw [e] at h1
    exact le_of_mul_le_mul_left h1 (ypow_pos hk 84)
  refine ⟨hheld, fun a => ?_⟩
  have h1 := hshortR a
  have h2 := hctx.probe.short_bound 0 t ht a
  rw [hb0 a] at h2
  have hτ : OracleDenseHandOff.lastTol K k inp.j t + OracleDenseF5Probe.xiTol k ≤ 1 := by
    have h1 := lastTol_xi_le hinp hdense t
    have h2 := OracleDensePayPlan.a_tol_le hk inp.j
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have ha0 : 0 ≤ a_tol TK.A_trial k inp.j := a_tol_nonneg hk _ _
    have h3 : a_tol TK.A_trial k inp.j / k ≤ a_tol TK.A_trial k inp.j :=
      div_le_self ha0 hk1
    have h4 : a_tol TK.A_trial k inp.j ≤ 1 := by nlinarith
    linarith
  set τ := OracleDenseHandOff.lastTol K k inp.j t + OracleDenseF5Probe.xiTol k
  set ev := TK.wslotEffVal (V (inp.reader a)) (OracleDenseHandOff.lastHeld t)
  have hev0 : 0 ≤ ev := held_effVal_nonneg hheldR hk _
  have hτev : τ * ev ≤ ev := by
    rcases le_or_gt 0 τ with hτ0 | hτ0
    · nlinarith
    · nlinarith
  have hD : res.D_tr a ≤ dem a :=
    ((le_max_left _ _).trans (le_demOf_D (st := r.v2.st) (Dt := DtOf res cb.extraD)
      (aux := cb.aux_p) a)).trans (hctx.dem_ge a)
  have hdem : dem a < OracleDenseFineNeutral.tF k * r.v2.st.c0 a :=
    unfunded_le_tF hk (le_of_eq (hcV a)) (hctx.unfunded a)
  have htF := tF_le_y912 hk
  have h996 : ypow k 996 ≤ ypow k 912 := ypow_anti hk (by norm_num)
  have hc := hc0nn a
  have e1 : OracleDenseFineNeutral.tF k * r.v2.st.c0 a ≤ ypow k 912 * r.v2.st.c0 a :=
    mul_le_mul_of_nonneg_right htF hc
  have e2 : ypow k 996 * (3 * r.v2.st.c0 a) ≤ ypow k 912 * (3 * r.v2.st.c0 a) :=
    mul_le_mul_of_nonneg_right h996 (by linarith)
  have e3 := hev3 a
  have e4 := hheld a
  linarith

/-- The shortfall of the table in pool units. -/
lemma normShort_le {r : FinePrelimReady n K k} {child : EnclosedLevelInput n K k}
    {X : CalExitIn n K k} (hX : CalValidC C_w j₀ V inp blk r child X)
    (hE0 : ∀ e ∈ X.acct.E, ∀ l, e.refund l = 0)
    (hc0 : ∀ a, 0 < inp.mval V a r.v2.lay.S.C0.toSet) {t₀ : ℝ}
    (hshort : ∀ i, inp.G.rowShortfall (X.acct.effScore V inp) X.acct.M_acct i ≤
      t₀ * inp.mval V i r.v2.lay.S.C0.toSet) (a : Fin k) :
    inp.G.rowShortfall (fun a t => gTable V inp X.acct.grants a t /
      inp.mval V a r.v2.lay.S.C0.toSet) X.acct.M_acct a ≤ t₀ := by
  have hacct := hX.acct_valid
  have hM₀ : inp.G.IsPerfectMatching X.acct.M_acct := fun a => hacct.G_div_sub (hacct.matching a)
  refine rowShortfall_le_of hM₀ fun l hl => ?_
  have hb := hc0 a
  show gTable V inp X.acct.grants a l / inp.mval V a r.v2.lay.S.C0.toSet -
    gTable V inp X.acct.grants a (X.acct.M_acct a) / inp.mval V a r.v2.lay.S.C0.toSet ≤ t₀
  unfold gTable
  rw [ite_eq_left hl, ite_eq_left (hM₀ a), ← sub_div, div_le_iff₀ hb]
  have h1 := inp.G.sub_le_rowShortfall (X.acct.effScore V inp) X.acct.M_acct hl
  unfold EnclosedAccount.effScore at h1
  rw [refundVal_zero hE0, refundVal_zero hE0, add_zero, add_zero] at h1
  exact h1.trans (hshort a)

/-- **The calibrated exit of passed nominations pays** (Sections F.4 and F.5). After an oriented
trial, if Section F.5 reached its calibrated exit on the default layout `0`, the exit returns a
verified outcome with the guarantee of the audit within `(4/64)` of the level budget. A missing
nomination cannot happen there, since the held chart of layout `0` is far below `λ v_r(Z)`. Passing
nominations leave the kept graph of the account's table in pool units, since their true gaps
`h_D c_i` exceed the exit's threshold, the shortfalls of the stopped matching and the held chart at
the depot together, so the fixed placement predicts progress and pays. -/
theorem runFineNomCalExit_spec (hCw : C_w_fine_prelim ≤ C_w) (hinp : inp.Valid j₀ V)
    (hdense : inp.j ≤ GlobalComplexity.levelsH K)
    (hedges : (inp.G.numEdges : ℝ) ≤ 500 * GlobalComplexity.budgetA K (inp.j - 1))
    {res : CalibrationPrefixResult (Fin k)} (hpass : res.passed = true)
    {o : OrientedReady inp} (hO : OrientedOK j₀ V inp res o)
    (hcomp : ∀ i ∈ refBuyers inp, i ∈ (OracleDenseStockPrelim.mkMeta inp).compBuyers)
    {steps : Fin 2 → List (ChildStep n K k)} {recut : Fin 2 → Fin k → List CakeSlot}
    (hh : RunHyp C_w j₀ V inp blk o.r.v2 o.r.v2.st o.r.v2.ext steps recut)
    {nr : Option ((Fin o.c₃ → Fin k × Fin k) × (Fin o.c₃ → ℝ))}
    (hnr : NomFacts V inp res o steps recut nr)
    {cb : FineCb n K k} (hdst : cb.defaultDst = 0) {res' : RecutProbeRes k} {dem : Fin k → ℝ}
    {u : Fin k} {D : SmallEData k}
    (hctx : CalCtxL C_w j₀ V inp o.r.v2 o.r.v2.st o.r.v2.ext steps recut cb res' dem u D) :
    SpecDep V (fun out q => (q : ℝ) ≤ (4 / 64 : ℝ) * levelWorkBudget C_w K inp.j ∧
      AuditPost C_w V inp blk out) (runFineNomCalExit inp o.r steps recut) := by
  have hr := hO.ready
  have hfine := hO.fine
  have hk : 1 ≤ k := le_trans (by norm_num) hinp.two_le_k
  have hk0 : 0 < k := hk
  have hc := hh.ctx
  obtain ⟨t, ht⟩ := hc.last 0
  have hlay := OracleDenseFinePayExits.layReserve_fineV2 hr.v2 hfine 0
  obtain ⟨hcov, hM, -, -⟩ := calIn_factsX hc 0 hlay ht
  obtain ⟨hheld, hshort⟩ := nomExit_short hh hfine hO.bErr0 hdst hctx ht
  have hc0 : ∀ a, o.r.v2.st.c0 a = inp.mval V a o.r.v2.lay.S.C0.toSet := c0_eq_C0 hinp hr.v2
  have hc0pos : ∀ a, 0 < o.r.v2.st.c0 a := fun a => by
    rw [hr.v2.c0_eq]; exact mul_pos (hO.pos a) (hinp.mval_pos a)
  have hCpos : ∀ a, 0 < inp.mval V a o.r.v2.lay.S.C0.toSet := fun a => by
    rw [← hc0 a]; exact hc0pos a
  have hshort' : ∀ a, inp.G.rowShortfall ((calIn inp o.r 0 steps recut).acct.effScore V inp)
      (calIn inp o.r 0 steps recut).acct.M_acct a ≤
        10 * ypow k 912 * inp.mval V a o.r.v2.lay.S.C0.toSet := fun a => by
    rw [← hc0 a]; exact hshort a
  -- the input of the exit is valid
  have heff : ∀ a, (calIn inp o.r 0 steps recut).acct.effVal V inp a =
      inp.mval V a o.r.v2.lay.S.C0.toSet := fun a => plainSlot_effVal _ _
  have hX : CalValidC C_w j₀ V inp blk o.r (o.r.v2.st.layout 0).child
      (calIn inp o.r 0 steps recut) := by
    refine ⟨OracleDenseFineRootTail.recutCtxS hh.st_valid hh.co hh.children 0 (hh.recut_ok 0), ?_,
      ⟨hcov, ?_, ?_, ?_, ?_, subset_rfl, hM, ?_, fun a => ?_⟩, fun a => by rw [heff]; exact hCpos a,
      ?_, by simp [calIn], rfl⟩
    · -- the held chart at the depot
      have hH := hc.recHeld_len hh.children.Elen 0
      have hcap := OracleDenseHandOff.divSlotCap_succ_le_stockM hinp.K_cutoff hdense
      have e : ∑ l, (calXe inp (steps 0) l).length = (recHeld (steps 0)).length := by
        unfold calXe
        rw [Finset.sum_eq_single (depot₀ inp)]
        · simp
        · intro l _ hl; simp [hl]
        · simp
      show ∑ l, (calXe inp (steps 0) l).length ≤ _
      rw [e]
      omega
    · intro e he l
      simp only [calIn, List.mem_singleton] at he
      rw [he]; simp [plainSlot]
    · intro e he
      simp only [calIn, List.mem_singleton] at he
      rw [he, floor_eq]
      have : TK.wslotResidual (plainSlot o.r.v2.lay.S.C0 : TK.WeightedSlot (Fin k)) = 1 := by
        simp [TK.wslotResidual, plainSlot]
      rw [this]
      exact ypow_le_one hk 84
    · intro e he
      simp only [calIn, List.mem_singleton] at he
      rw [he]; simp [plainSlot]
    · have : (calIn inp o.r 0 steps recut).acct.refundTitles = ∅ := by
        unfold EnclosedAccount.refundTitles
        simp [calIn, plainSlot]
      rw [this]; simp
    · intro a b h1 h2
      exact absurd h1 h2
    · -- the shortfall fits the allowance
      have h1 := hshort' a
      have ha := OracleDensePrelimFull.a_tol_div_ge_of_valid hinp
      rw [ypow_def] at ha
      have h2 : ypow k 912 ≤ ypow k 22 := ypow_anti hk (by norm_num)
      have h3 : 10 * ypow k 912 ≤ ypow k 22 / 4 := by
        have h4 : ypow k 912 ≤ ypow k 22 * (1 / 1000) := by
          rw [show ypow k 912 = ypow k 22 * ypow k 890 from ypow_add' k (by norm_num)]
          exact mul_le_mul_of_nonneg_left (OracleDenseFinePayExits.ypow_small hk (by norm_num))
            (ypow_pos hk 22).le
        have := (ypow_pos hk 22).le
        linarith
      have hc0' := (hCpos a).le
      rw [heff]
      show inp.G.rowShortfall _ _ a ≤ _
      have h5 : 10 * ypow k 912 * inp.mval V a o.r.v2.lay.S.C0.toSet ≤
          ypow k 22 / 4 * inp.mval V a o.r.v2.lay.S.C0.toSet := mul_le_mul_of_nonneg_right h3 hc0'
      have h22 := (ypow_pos hk 22).le
      have h6 : ypow k 22 / 4 * inp.mval V a o.r.v2.lay.S.C0.toSet ≤
          a_tol TK.A_trial k inp.j / ↑k * inp.mval V a o.r.v2.lay.S.C0.toSet :=
        mul_le_mul_of_nonneg_right (by linarith) hc0'
      linarith
    · simp [calIn, TK.wslotSet, plainSlot, TK.slotListSet_singleton]
  have hE0 : ∀ e ∈ (calIn inp o.r 0 steps recut).acct.E, ∀ l, e.refund l = 0 := by
    intro e he l
    simp only [calIn, List.mem_singleton] at he
    rw [he]; rfl
  -- the fixed placement pays
  have hM' := OracleDensePrelim.perfectMatchings_nonempty hinp
  have hpays : (fixP o.r (calIn inp o.r 0 steps recut) hk0).Pays V inp hM' := by
    refine fixP_pays hinp hX hk0 hM' hCpos rfl hE0
      (by have := (ypow_pos hk 912).le; positivity) (short_aff hk) hshort' ?_
    rcases nr with _ | ⟨nom, g⟩
    · -- a missing nomination needs a large held chart
      exfalso
      obtain ⟨t', ht', hbig⟩ := hnr
      obtain rfl : t = t' := Option.some.inj (ht.symm.trans ht')
      obtain ⟨hcpos, hcZ, -⟩ := root_cal_ref hinp hr hfine hO.cal hpass hO.pos hcomp
        ref_mem_refBuyers
      have hcr : resC o.r inp.r_ref = o.r.v2.st.c0 inp.r_ref := rfl
      have h1 := hheld inp.r_ref
      have hl := held_lt_lamHi hk
      have hlam := lamHi_pos hk
      rw [hcr] at hcpos hcZ
      have e1 : 3 * lamHi k * o.r.v2.st.c0 inp.r_ref ≤
          3 * lamHi k * inp.mval V inp.r_ref res.Z.toSet :=
        mul_le_mul_of_nonneg_left hcZ (by linarith)
      have e2 : 6 * ypow k 912 * o.r.v2.st.c0 inp.r_ref <
          3 * lamHi k * o.r.v2.st.c0 inp.r_ref := mul_lt_mul_of_pos_right hl hcpos
      linarith
    · -- passing nominations leave the kept graph
      refine modelOK_of_nominations hinp hdense hedges hM' o.cyc hO.disj nom
        (fun y => (hnr y).1) hO.count fun y => ?_
      obtain ⟨hmem, -, hgy, hDg⟩ := hnr y
      have hil : ((nom y).1, (nom y).2) ∈ inp.G.edges := by
        rw [Prod.mk.eta]; exact cyc_edge_mem (o.cyc y) hmem
      have hgt := gap_transfer hh hfine hO.bErr0 hctx.probe ht hil
      rw [Prod.mk.eta, ← hgy] at hgt
      refine nom_not_kept inp hM' _ _ hM ?_
      set i := (nom y).1 with hi
      have hsum : ∑ a, inp.G.rowShortfall (fun a t =>
          gTable V inp (calIn inp o.r 0 steps recut).acct.grants a t /
            inp.mval V a o.r.v2.lay.S.C0.toSet) (calIn inp o.r 0 steps recut).acct.M_acct a ≤
          k * (10 * ypow k 912) := by
        have h := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) =>
          normShort_le hX hE0 hCpos hshort' a
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
        exact h
      have hthr : (calIn inp o.r 0 steps recut).thr = OracleDenseCompCalExit.thrC k := rfl
      have hstop : (calIn inp o.r 0 steps recut).acct.M_acct = stopM inp steps := rfl
      rw [hthr, hstop]
      rw [hstop] at hsum
      show _ ≤ gTable V inp (calIn inp o.r 0 steps recut).acct.grants i (stopM inp steps i) /
          inp.mval V i o.r.v2.lay.S.C0.toSet -
        gTable V inp (calIn inp o.r 0 steps recut).acct.grants i (nom y).2 /
          inp.mval V i o.r.v2.lay.S.C0.toSet
      rw [← sub_div, le_div_iff₀ (hCpos i)]
      have harith := nom_arith hk
      have hci := hCpos i
      have hDg' : OracleDenseFineCycleStage.hD k * inp.mval V i o.r.v2.lay.S.C0.toSet ≤ g y := by
        rw [← hc0 i]; exact hDg
      have hheld' : inp.mval V i (TK.wslotSet (OracleDenseHandOff.lastHeld t)) ≤
          3 * ypow k 912 * inp.mval V i o.r.v2.lay.S.C0.toSet := by
        rw [← hc0 i]; exact hheld i
      have e1 : (OracleDenseCompCalExit.thrC k + k * (10 * ypow k 912) + 3 * ypow k 912) *
          inp.mval V i o.r.v2.lay.S.C0.toSet ≤
          OracleDenseFineCycleStage.hD k * inp.mval V i o.r.v2.lay.S.C0.toSet :=
        mul_le_mul_of_nonneg_right harith hci.le
      have e2 : (OracleDenseCompCalExit.thrC k + ∑ a, inp.G.rowShortfall (fun a t =>
          gTable V inp (calIn inp o.r 0 steps recut).acct.grants a t /
            inp.mval V a o.r.v2.lay.S.C0.toSet) (stopM inp steps) a) *
          inp.mval V i o.r.v2.lay.S.C0.toSet ≤
          (OracleDenseCompCalExit.thrC k + k * (10 * ypow k 912)) *
            inp.mval V i o.r.v2.lay.S.C0.toSet :=
        mul_le_mul_of_nonneg_right (by linarith) hci.le
      nlinarith
  unfold runFineNomCalExit
  refine (runFixedCalExit_spec hCw hinp hdense hh.blocks hh.contig hr hX).map
    fun x q ⟨hq, hpost, hp⟩ => ?_
  obtain ⟨out, hout⟩ := hp hk0 hM' hpays
  subst hout
  exact ⟨hq, hpost out rfl⟩


end NomExit

/-! ## Part 10: Section F.5 after the nominations, without the exit callback

`OracleDenseFineRootPass.passF5` runs Section F.5 after the nomination stage with a
`FineF5Runner` and the callback `PassCalExit`. With the runner of Part 4, the calibrated exit runs
on the default layout `0`, so the exit of Part 9 serves every report of the nomination stage
(`passF5L`). A failed nomination keeps its extra demand, whose witness hosts are special slots
among `W_0`, the calibration host and the spare, all whole at the depot of layout `1`, and the
calibrated exit stays out of its reach (`failL_cal_absurd`). The stage needs one fact that
`OrientedOK` does not record, namely that the oriented hand-off's children are linked
(`ChildLink`). -/

section PassF5L

open LeanCubic.UpperBound.OracleDenseFineRootNonNeutral (resC)
open LeanCubic.UpperBound.OracleDenseFineRootComplete (W0 zHost spare0 refBuyers root_cal_ref
  rootLow_disc_post comp_of_heavyBuyer inRetained_ref_of_heavyBuyer)
open LeanCubic.UpperBound.OracleDenseFineCycleStage (lamHi HighPost highGap_gt)
open LeanCubic.UpperBound.OracleDenseFineRootFinish (noWit)
open LeanCubic.UpperBound.OracleDenseFineRootPass (OrientedReady OrientedOK PassOut PassPost
  failExtra failWit hostPair hostPair_mem failWit_ok failDem_ok zeroDem_ok)
open LeanCubic.UpperBound.OracleDenseFineRootTail (PassCtx nilOut unfunded_le_tF)
open LeanCubic.UpperBound.OracleDenseF5ProbeBridge (RunHyp DtOf le_demOf_D)
open LeanCubic.UpperBound.OracleDenseF5Probe (C_w_f5_probe)
open LeanCubic.UpperBound.OracleDenseFinePayExits (FineCb HostIdx)
open LeanCubic.UpperBound.OracleDenseF1Complete (AuditPost)
open LeanCubic.UpperBound.OracleDenseC2Prelim (yp yp_pos)
open LeanCubic.UpperBound.OracleDenseF5Probe (RecutProbeRes)

variable {n K k : ℕ} {C_w : ℝ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k}
  {j₀ : ℕ}

/-- **Section F.5 after the nominations**, with the runner of Part 4 and, for every report of the
nomination stage, the calibrated exit of Part 9. -/
noncomputable def passF5L (inp : EnclosedLevelInput n K k) (o : OrientedReady inp)
    (steps : Fin 2 → List (ChildStep n K k)) (recut : Fin 2 → Fin k → List CakeSlot) :
    PassOut k o.c₃ → RWTree n (EnclosedLevelOutcome k)
  | .disc out => .pure out
  | .big => fineF5RunnerL.run inp o.r.v2 o.r.v2.st o.r.v2.ext steps recut (fun _ => 0) (fun _ => 0)
      (fun _ => 0) (noWit inp) 0 (fun _ _ => .pure (nilOut inp))
      fun _ => runFineNomCalExit inp o.r steps recut
  | .pass _ _ => fineF5RunnerL.run inp o.r.v2 o.r.v2.st o.r.v2.ext steps recut (fun _ => 0)
      (fun _ => 0) (fun _ => 0) (noWit inp) 0 (fun _ _ => .pure (nilOut inp))
      fun _ => runFineNomCalExit inp o.r steps recut
  | .fail i X Y vX vY => fineF5RunnerL.run inp o.r.v2 o.r.v2.st o.r.v2.ext steps recut (fun _ => 0)
      (failExtra i vX vY) (fun _ => 0) (failWit inp o.r X Y) 0 (fun _ _ => .pure (nilOut inp))
      fun _ => .pure (nilOut inp)

/-- **A failed nomination never reaches the calibrated exit**, as
`OracleDenseFineRootPass.fail_cal_absurd`, for the context `CalCtxL`. -/
theorem failL_cal_absurd (hinp : inp.Valid j₀ V) {r : FinePrelimReady n K k}
    (hfine : r.v2.lay.S.kind = .fine) {i : Fin k} (hc : 0 < resC r i) {X Y : CakeSlot}
    {vX vY : ℝ} (hvX : vX = inp.mval V i X.toSet) (hvY : vY = inp.mval V i Y.toSet) {t : ℕ}
    (hP : (6 * ((t + 1 : ℕ) : ℝ) + 4) * yp k 2 ≤ 1)
    (hsep : ∀ P : ℝ, 6 * ((t + 1 : ℕ) : ℝ) + 4 ≤ P →
      lamHi k * resC r i / (32 * P) ≤ |inp.mval V i X.toSet - inp.mval V i Y.toSet|)
    {st : DensePrelimState n K k} {ext : OracleDenseAuditG3.DenseAuditExtData n K k}
    {steps : Fin 2 → List (ChildStep n K k)} {recut : Fin 2 → Fin k → List CakeSlot}
    {cb : FineCb n K k} (hext : cb.extraD i = |vX - vY|) {res' : RecutProbeRes k}
    {dem : Fin k → ℝ} {u : Fin k} {Dd : OracleDenseF5Recut.SmallEData k}
    (hctx : CalCtxL C_w j₀ V inp r.v2 st ext steps recut cb res' dem u Dd) : False := by
  have hk : 1 ≤ k := le_trans (by norm_num) hinp.two_le_k
  have h2 := unfunded_le_tF hk (le_of_eq (fctx_cV hfine hctx.fctx i)) (hctx.unfunded i)
  have h3 : cb.extraD i ≤ dem i := by
    have e1 : cb.extraD i ≤ DtOf res' cb.extraD i := le_max_right _ _
    have e2 : DtOf res' cb.extraD i ≤ OracleDenseFinePayExits.demF st res' cb i :=
      le_demOf_D (st := st) (Dt := DtOf res' cb.extraD) (aux := cb.aux_p) i
    exact (e1.trans e2).trans (hctx.dem_ge i)
  have hP1 : (1 : ℝ) ≤ 6 * ((t + 1 : ℕ) : ℝ) + 4 := by
    have : (0 : ℝ) ≤ ((t + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    linarith
  have h5 := highGap_gt hk hP1 hP hc
  have h6 := hsep _ le_rfl
  rw [← hvX, ← hvY] at h6
  have htF : 0 ≤ OracleDenseFineNeutral.tF k := (yp_pos hk _).le
  have e : resC r i = r.v2.st.c0 i := rfl
  rw [e] at h5 h6 hc
  have h7 : OracleDenseFineNeutral.tF k * r.v2.st.c0 i ≤
      2 * OracleDenseFineNeutral.tF k * r.v2.st.c0 i := by
    have : 0 ≤ OracleDenseFineNeutral.tF k * r.v2.st.c0 i := mul_nonneg htF hc.le
    linarith
  rw [hext] at h3
  linarith

/-- **Section F.5 after the nominations meets its budget**, without an exit callback. On the
oriented hand-off with linked children, after a report of the nomination stage, Section F.5 and
its exits return an outcome with the guarantee of the audit within `16/64` of the level budget. -/
theorem passF5L_spec (hCw : C_w_fine_prelim ≤ C_w) (hCf : C_w_f5_probe ≤ C_w) {β : Type}
    [DecidableEq β] (blk : Fin k → β) {r : FinePrelimReady n K k}
    {res : CalibrationPrefixResult (Fin k)}
    {D : OracleDenseFineRootComplete.CycleSites k r.v2.lay.S.numForeground}
    {mk : Fin D.c₂ → ℝ × ℝ × ℝ} {hZ : ℝ} (hP : PassCtx C_w j₀ V inp r res D mk hZ)
    {o : OrientedReady inp} (hok : OrientedOK j₀ V inp res o)
    (hlink : OracleDenseEqualCompComplete.ChildLink inp o.r.v2.st)
    {steps : Fin 2 → List (ChildStep n K k)} {recut : Fin 2 → Fin k → List CakeSlot}
    (hh : RunHyp C_w j₀ V inp blk o.r.v2 o.r.v2.st o.r.v2.ext steps recut)
    {t : ChildStep n K k} (ht : (steps 0).getLast? = some t) (x : PassOut k o.c₃)
    (hx : PassPost C_w V inp res o steps recut
      (2 * inp.mval V inp.r_ref (TK.wslotSet (OracleDenseHandOff.lastHeld t))) x) :
    SpecDep V (fun out q => (q : ℝ) ≤ (16 / 64 : ℝ) * levelWorkBudget C_w K inp.j ∧
      AuditPost C_w V inp blk out) (passF5L inp o steps recut x) := by
  have hinp := hh.inp_valid
  have hL0 := levelWorkBudget_nonneg hh.hCw K inp.j
  have hcomp : ∀ i ∈ refBuyers inp, i ∈ (OracleDenseStockPrelim.mkMeta inp).compBuyers :=
    fun a ha => comp_of_heavyBuyer hP.href ha
  have hnoW : ∀ (ex : Fin k → ℝ), (∀ i, ex i = 0) → ∀ (w : Fin k →
      OracleDenseFineRootFinish.ExtraWit k), ExtraWitOKL V inp o.r.v2 ex (fun _ => 0) w :=
    fun ex h0 w i hi => absurd (h0 i ▸ hi) (lt_irrefl 0)
  have hcalExit : ∀ (nr : Option ((Fin o.c₃ → Fin k × Fin k) × (Fin o.c₃ → ℝ))),
      OracleDenseFineRootPass.NomFacts V inp res o steps recut nr →
      ∀ res' dem u Dd, CalCtxL C_w j₀ V inp o.r.v2 o.r.v2.st o.r.v2.ext steps recut
        (cbOf (fun _ => 0) (fun _ => 0) (fun _ => 0) (noWit inp) 0
          (fun _ _ => .pure (nilOut inp)) fun _ => runFineNomCalExit inp o.r steps recut)
        res' dem u Dd →
      OracleDenseFinePayExits.ExitOK C_w V inp blk (5 / 64)
        (runFineNomCalExit inp o.r steps recut) := by
    intro nr hnr res' dem u Dd hC
    exact exitOK_mono45 hL0 (runFineNomCalExit_spec hCw hinp hP.dense hP.edges hP.passed hok
      hcomp hh hnr rfl hC)
  cases x with
  | disc out =>
      exact .pure ⟨by simp only [Nat.cast_zero]; linarith, rootLow_disc_post blk hx⟩
  | big =>
      exact fineF5RunnerL.spec C_w hCf V j₀ inp blk o.r.v2 o.r.v2.st o.r.v2.ext steps recut
        (fun _ => 0) (fun _ => 0) (fun _ => 0) (noWit inp) 0 _ _ hok.fine hh hlink hP.edges
        hok.bErr0 (zeroDem_ok hinp) (hnoW _ (fun _ => rfl) _)
        (fun res' u Dd hA => (auxL_absurd_zero hA fun _ => rfl).elim)
        (hcalExit none ⟨t, ht, hx⟩)
  | pass nom g =>
      exact fineF5RunnerL.spec C_w hCf V j₀ inp blk o.r.v2 o.r.v2.st o.r.v2.ext steps recut
        (fun _ => 0) (fun _ => 0) (fun _ => 0) (noWit inp) 0 _ _ hok.fine hh hlink hP.edges
        hok.bErr0 (zeroDem_ok hinp) (hnoW _ (fun _ => rfl) _)
        (fun res' u Dd hA => (auxL_absurd_zero hA fun _ => rfl).elim)
        (hcalExit (some (nom, g)) hx)
  | fail i X Y vX vY =>
      obtain ⟨hi, hvX, hvY, tl, hPt, ⟨hhost, heq, hsep, hfit⟩⟩ := hx
      have hret := inRetained_ref_of_heavyBuyer hinp hP.dense hP.href
      have hc := (root_cal_ref hinp hok.ready hok.fine hok.cal hP.passed hok.pos hcomp hi).1
      have hW : ExtraWitOKL V inp o.r.v2 (failExtra i vX vY) (fun _ => 0) (failWit inp o.r X Y) := by
        intro a ha
        obtain ⟨hne, hX, hY, -, -, heq', hreach, hle⟩ :=
          failWit_ok hinp hok.ready hret hi hvX hvY hhost heq a ha
        obtain ⟨hm1, hm2⟩ := hostPair_mem o.r X Y
        have hidx : ∀ s : Fin 8, (s = 0 ∨ s = 2 ∨ s = 7) → HostIdx (Fin.rev 0) s := by
          intro s hs
          rcases hs with rfl | rfl | rfl <;> (unfold HostIdx; decide)
        exact ⟨hne, hidx _ hm1, hidx _ hm2, hX, hY, heq', hreach, hle⟩
      exact fineF5RunnerL.spec C_w hCf V j₀ inp blk o.r.v2 o.r.v2.st o.r.v2.ext steps recut
        (fun _ => 0) (failExtra i vX vY) (fun _ => 0) (failWit inp o.r X Y) 0 _ _ hok.fine hh hlink
        hP.edges hok.bErr0 (failDem_ok hinp hok.ready hvX hvY hfit) hW
        (fun res' u Dd hA => (auxL_absurd_zero hA fun _ => rfl).elim)
        fun res' dem u Dd hC => (failL_cal_absurd hinp hok.fine hc hvX hvY hPt hsep
          (ite_eq_left rfl) hC).elim

end PassF5L


end LeanCubic.UpperBound.OracleDenseFineRootWit
