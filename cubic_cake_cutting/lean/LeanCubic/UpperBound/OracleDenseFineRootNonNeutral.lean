import LeanCubic.UpperBound.OracleDenseFinePrelim
import LeanCubic.UpperBound.OracleDensePropBridge
import LeanCubic.UpperBound.OracleLastFineLayout

/-!
# The fine nonneutral dichotomy at a root dense entrance

At a genuine dense entrance with fine stock, Appendix E chooses between three constructions. If at
least a quarter of the fine pairs admit a neutral back, the threshold construction of Lemma C.1
applies. This module treats the other case, where fewer than `m / 4` pairs admit a neutral back
among the `12 d_j` candidate heads of the reference buyer (Sections E.3, E.4 and F.4). We want to
know which of the two remaining constructions applies, and we want each of them to end in an
outcome with the guarantee of the audit, `OracleDenseF1Complete.AuditPost`.

## What the module proves

1. *The dichotomy on the recorded readings* (Parts 1, 2 and 11). The differences `v_i(P_s) - v_i(Q_s)`
   are the arm readings of the preliminary stage (`pairD`), the reference buyer reads none
   (`pairD_ref`), and the tolerances are multiples of the recorded reserve values (`resC`). So, the
   protocol chooses without a query. `root_nonneutral_dichotomy` gives either `q ≥ d_j / 8` angles
   at distinct heads (`AngleRegime`) or a pair `s₀` with `10 d_j` heads (`OnePieceRegime`), by
   `BipOpenGraph.fine_nonneutral_dichotomy`. `exists_rootHeads` chooses the candidate heads.
2. *The cycle regime* (Parts 2, 3, 10 and 11). The angles pack into at least `c_ord d_j`
   edge-disjoint cycles of the reference buyer's heavy component (`angles_cycles`,
   `root_angles_cycles`, by Lemma E.1 and `K / d_j ≤ d_j / 10⁴`). Their nominated edges are distinct,
   so deleting them is an ordinary batch of the root entrance (`nominated_batch`), and a table whose
   kept graph loses them predicts progress (`modelOK_of_nominations`). The calibrated exit of
   `OracleDenseFinePrelim` then returns a verified outcome with `AuditPost` within `5/64` of the
   level budget (`cycleExit_done`). The low-window test of a cycle's angle runs at the dense level
   (`lowWinD`, `lowWinD_spec`). Its signed pair is a verified discrepancy when it is large
   (`signedPick_sem`), and it cannot reach the unfunded calibrated exit (`signed_unfunded_absurd`).
3. *The one-piece regime* (Parts 4 and 6 to 9). The demand `p_i = |v_i(P) - v_i(Q)|` on the readers
   of the heads is measured in units of the working slot (`opAux`). A demand that misses the anchor
   at `K_tax = N^{1245}` is a verified discrepancy with the reference buyer (`opPick_sem`). At the
   unfunded calibrated exit the regime is out of reach (`onePiece_unfunded_absurd`). At the funded
   exit we pay the one-piece placement in the stock's order (`runOnePieceExit`):
   * every verified outcome satisfies `AuditPost`, within `(5/64) levelWorkBudget C_w K j` queries
     (`runOnePieceExit_spec`);
   * the placement pays under the facts of Section F.5 on the bank (`OPBank`), so the exit always
     returns a verified outcome (`opPays`, `runOnePieceExit_done`).
   `runOnePieceBranch` combines the demand check with the exit (`runOnePieceBranch_spec`).
4. *The runs of holdings in which home backups move* (Part 5). The one-piece candidates move a home
   backup to the depot, so their holdings are not the pieces of a layout. `ownGen` counts the home
   backups of the heads like promoted ones, as pieces that add one run each, and `frag2_gen`
   gives `DenseGrantsFrag2` for the families, the recut grants, further pieces and a payment in the
   stock's order.

## Choices that differ from the prompt

* *Where the placement is made.* `OracleDensePrelimV2` fixes the sites of all arms (those of
  Lemma C.2 at a root entrance) before this module runs, and its layouts are what the audit
  recut. So, we build the one-piece placement at the exit, on the stopped layout. `P_{s₀}` sits at
  the depot, which serves as `h₀`. The backup `D_h` of a head is its first home backup, the only
  whole slot of the stopped layout at every head. The public near-stock slots of the prompt lie in
  the layout's leftover, merged with other cake, so they are not whole pieces there.
* *The backup bound.* `OracleDenseProp334.onePiece_pays` asks every row to value each backup within
  `e_D` pool units of `Q`, but its proof uses this bound only at the readers of the two changed
  columns. The stock bounds a home backup only in the readers of its title and of the depot. So,
  `onePiece_pays_rd` restates the proposition with the bound at those readers. Its proof is that of
  `onePiece_pays`, with the unused rows dropped, and `home_near_Q` supplies `6 η` reserve units.
* *The pool* is a single slot `run`. A payment from one slot is one family in the stock's order,
  which is what the run count handles. A second pool slot would add a second family.
* *The low-window pair.* We follow Section F.5. A large pair is returned as a measurement, and a small
  one is a signed demand on the anchor, which the unfunded exit cannot meet. We do not refund the
  pair to the depot.
* *The tolerances* `e_in`, `e_out` and the trigger `t` enter as parameters, with `2 t ≤ e_out`
  (respectively `16 t < e`) where a contradiction needs them.

## What the module does not build

* *The face-debit marks* of the cycle regime and their reading in the reference measure. The
  preliminary stage records no face-debit marks, so the interval `I` of `lowWinD` is an input, and
  so is the decision between the low window and the orientation.
* *The orientation of the cycles, the boost and the high-window check.* `cycleExit_done` takes an
  orientation whose table loses every nominated edge, and the certified plans, as hypotheses.
* *The facts of Section F.5.* The audit on recut grants (`OracleDenseF1Complete.HandOffSpec`) is not
  built. So, the gain `g₀` at one reader, the scale of `e_in` in pool units, the reserve inside the
  bank, the payment floor and the affordable matching enter as `OPBank`. The account of the exit,
  its further pieces and the decomposition of the working slot enter as `OPExitIn.Valid`.
* *The funded signed exchange of a low-window pair* (Proposition 3.3.4), which also needs the anchor
  of Section F.5.
* `ScaleConditions` at `d_j`, the heavy degree of the reference buyer and the count of pairs with a
  neutral back are hypotheses of the theorems that use them.
-/

namespace LeanCubic.UpperBound.OracleDenseFineRootNonNeutral

open LeanCubic.UpperBound
open LeanCubic.UpperBound.TrialToolkit
open LeanCubic.UpperBound.OracleDenseTypes
open LeanCubic.UpperBound.OracleDenseH1Recut
open LeanCubic.UpperBound.OracleDenseBlockPrelim
open LeanCubic.UpperBound.OracleDensePrelimV2
open LeanCubic.UpperBound.OracleDenseFinePrelim
open Set MeasureTheory
open scoped BigOperators

/-! ## Part 1: The readings of the fine pairs -/

section Readings

open OracleDenseC2Prelim

variable {n K k : ℕ}

/-- Row `i`'s difference `v_i(P_s) - v_i(Q_s)` between the two arms of pair `s`, from the arm
readings of the preliminary stage. -/
noncomputable def pairD (r : FinePrelimReady n K k) (s : Fin r.v2.lay.S.numForeground)
    (i : Fin k) : ℝ :=
  (r.v2.fgRead i s).1 - (r.v2.fgRead i s).2

/-- Row `i`'s value `c_i = v_i(C_0)` of the reserve, as the stage recorded it. -/
noncomputable def resC (r : FinePrelimReady n K k) (i : Fin k) : ℝ := r.v2.st.c0 i

variable {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {j₀ : ℕ}
  {r : FinePrelimReady n K k}

lemma pairD_eq (hr : r.Valid j₀ V inp) (s : Fin r.v2.lay.S.numForeground) (i : Fin k) :
    pairD r s i = inp.mval V i (r.v2.lay.S.fgLeft s).toSet -
      inp.mval V i (r.v2.lay.S.fgRight s).toSet := by
  unfold pairD; rw [hr.v2.fgRead_eq]

lemma resC_eq (hinp : inp.Valid j₀ V) (hr : r.Valid j₀ V inp) (i : Fin k) :
    resC r i = inp.mval V i r.v2.lay.S.C0.toSet := by
  unfold resC
  rw [hr.v2.c0_eq, bVal_eq_r hinp hr.v2]
  have := hinp.mval_pos i
  field_simp

lemma resC_nonneg (hinp : inp.Valid j₀ V) (hr : r.Valid j₀ V inp) (i : Fin k) :
    0 ≤ resC r i := by
  rw [resC_eq hinp hr]; exact (V _).val_nonneg _

/-- The two arms of a pair have the reference value `F`, so the reference row reads no
difference. -/
lemma pairD_ref (hinp : inp.Valid j₀ V) (hr : r.Valid j₀ V inp)
    (s : Fin r.v2.lay.S.numForeground) : pairD r s inp.r_ref = 0 := by
  obtain ⟨h0, h1⟩ := hr.v2.stock_valid.hFgRef s
  rw [hr.v2.P_frame.2.1, c2Bank_normVal hr.v2.sv_eq (sv_pos hinp hr.v2.sv_eq)] at h0 h1
  rw [pairD_eq hr]
  have hW := hinp.mval_pos inp.r_ref
  rw [div_eq_iff hW.ne'] at h0 h1
  rw [h0, h1, sub_self]

/-- In fine stock there are `m = m_j` pairs, at least as many as the heavy cutoff `d_j`. -/
lemma cutoffD_le_nf (hr : r.Valid j₀ V inp) (hfine : r.v2.lay.S.kind = .fine) :
    GlobalComplexity.cutoffD K inp.j ≤ r.v2.lay.S.numForeground := by
  have hne : r.v2.lay.S.kind ≠ .equal := by rw [hfine]; decide
  rw [(hr.v2.stock_valid.hNonemptyCutoff hne).2.2.1, hr.v2.P_m]
  exact OracleEncBotFull.cutoffD_le_stockM K inp.j

lemma nf_eq_m (hr : r.Valid j₀ V inp) (hfine : r.v2.lay.S.kind = .fine) :
    r.v2.lay.S.numForeground = GlobalComplexity.stockM K inp.j := by
  have hne : r.v2.lay.S.kind ≠ .equal := by rw [hfine]; decide
  rw [(hr.v2.stock_valid.hNonemptyCutoff hne).2.2.1, hr.v2.P_m]

end Readings

/-! ## Part 2: The fine nonneutral dichotomy at a root entrance

At a genuine dense entrance, fewer than `m / 4` of the fine pairs admit a neutral back among the
`12 d` candidate heads of the reference buyer. We want to know which of the two constructions of
Section E.3 applies. By `BipOpenGraph.fine_nonneutral_dichotomy`, either a matching of at least
`d / 8` nonneutral angles at distinct heads exists (`AngleRegime`), or one remaining pair and `10 d`
remaining heads carry the one-piece placement of Section E.4 (`OnePieceRegime`). The differences
are the recorded arm readings (`pairD`) and the tolerances are multiples of the recorded reserve
values (`resC`), so the protocol can make this choice without a query. -/

section Dichotomy

variable {k : ℕ}

/-- **The angles of Section E.3**: `q ≥ d / 8` distinct pairs at distinct candidate heads of `r`,
each with a witness `wit x ≠ r` at its head who has a second heavy incidence and reads a difference
above `e_in c` on her pair. -/
structure AngleRegime {σ : Type*} (G : BipOpenGraph (Fin k) (Fin k)) (d : ℕ) (r : Fin k)
    (cand : Finset (Fin k)) (Δ : σ → Fin k → ℝ) (c : Fin k → ℝ) (e_in : ℝ) (q : ℕ)
    (pairOf : Fin q → σ) (head wit : Fin q → Fin k) : Prop where
  d_le : d ≤ 8 * q
  pair_inj : Function.Injective pairOf
  head_inj : Function.Injective head
  head_mem : ∀ x, head x ∈ cand
  head_nbr : ∀ x, head x ∈ G.heavyNbrs d r
  wit_edge : ∀ x, (wit x, head x) ∈ G.edges
  wit_ne : ∀ x, wit x ≠ r
  second : ∀ x, ∃ l₂ ∈ G.heavyNbrs d (wit x), l₂ ≠ head x
  gap : ∀ x, e_in * c (wit x) < |Δ (pairOf x) (wit x)|

/-- **The one-piece regime of Section E.3**: a pair `s₀` and `10 d` candidate heads `J`. At each
head, every nonpendant reader reads a difference of at most `e_in c`, every reader who reads more
is pendant with a protected incidence there, and some reader reads more than `e_out c`. -/
structure OnePieceRegime {σ : Type*} (G : BipOpenGraph (Fin k) (Fin k)) (d : ℕ)
    (cand : Finset (Fin k)) (Δ : σ → Fin k → ℝ) (c : Fin k → ℝ) (e_in e_out : ℝ) (s₀ : σ)
    (J : Finset (Fin k)) : Prop where
  sub : J ⊆ cand
  card : J.card = 10 * d
  nonp : ∀ h ∈ J, d ≤ 2 * (G.nonpendantReaders d h).card
  small : ∀ h ∈ J, ∀ i ∈ G.readers h, G.heavyBuyerDeg d i ≠ 1 → |Δ s₀ i| ≤ e_in * c i
  prot : ∀ h ∈ J, ∀ i ∈ G.readers h, e_in * c i < |Δ s₀ i| →
    (i, h) ∈ G.protectedEdges d ∧ G.heavyNbrs d i = {h}
  large : ∀ h ∈ J, ∃ w ∈ G.readers h, e_out * c w < |Δ s₀ w|

/-- **The two nonneutral regimes** (Section E.3, lines 2489–2515). Let `cand` be `12 d` candidate
heads of `r`, each with at least `d / 2` nonpendant readers, and let `r` read no difference on any
of the `m ≥ d` pairs. If fewer than `m / 4` pairs admit a neutral back among `cand`, then either the
angles of a large matching exist or the one-piece regime does. -/
theorem nonneutral_regimes {σ : Type*} [Fintype σ] [DecidableEq σ]
    (G : BipOpenGraph (Fin k) (Fin k)) {d m : ℕ} (r : Fin k) (cand : Finset (Fin k))
    (Δ : σ → Fin k → ℝ) (c : Fin k → ℝ) {e_in e_out : ℝ}
    (hdm : d ≤ m) (hm : Fintype.card σ = m) (hcard : cand.card = 12 * d)
    (hheads : cand ⊆ G.heavyNbrs d r)
    (hnonp : ∀ h ∈ cand, d ≤ 2 * (G.nonpendantReaders d h).card) (hc : ∀ i, 0 ≤ c i)
    (he_in : 0 ≤ e_in) (hr : ∀ s, Δ s r = 0)
    (hfew : 4 * (G.neutralBackPairs Δ c e_out cand Finset.univ).card < m) :
    (∃ q pairOf head wit, AngleRegime G d r cand Δ c e_in q pairOf head wit) ∨
      ∃ s₀ J, OnePieceRegime G d cand Δ c e_in e_out s₀ J := by
  classical
  set NB := G.neutralBackPairs Δ c e_out cand Finset.univ with hNB
  obtain ⟨-, hnone, -⟩ := G.neutral_back_split Δ c e_out cand Finset.univ
  set Pnon := Finset.univ \ NB with hPnon_def
  have hsub : NB ⊆ Finset.univ := Finset.subset_univ _
  have hcardP : Pnon.card = m - NB.card := by
    rw [hPnon_def, Finset.card_sdiff_of_subset hsub, Finset.card_univ, hm]
  have hPnon : 3 * m ≤ 4 * Pnon.card := by rw [hcardP]; omega
  have hnoNeutral : ∀ s ∈ Pnon, ∀ h ∈ cand, ∃ i ∈ G.readers h, e_out * c i < |Δ s i| := by
    intro s hs h hh
    have hn := hnone s hs h hh
    unfold BipOpenGraph.IsNeutralBack at hn
    push Not at hn
    exact hn
  obtain ⟨Mb, -, hcase⟩ := G.fine_nonneutral_dichotomy r Pnon cand Δ c hdm hPnon hcard hheads
    hnonp hc he_in (fun s _ => hr s) hnoNeutral
  rcases hcase with ⟨h8, -, pairOf, head, wit, hpi, hhi, hall⟩ |
      ⟨-, -, -, -, s₀, -, J, hJsub, hJcard, hall⟩
  · left
    refine ⟨Mb.card, pairOf, head, wit, ⟨h8, hpi, hhi, fun x => (hall x).2.2.1,
      fun x => hheads (hall x).2.2.1, fun x => (hall x).2.2.2.2.1,
      fun x => (hall x).2.2.2.2.2.1, fun x => (hall x).2.2.2.2.2.2.2.1,
      fun x => (hall x).2.2.2.2.2.2.2.2⟩⟩
  · right
    refine ⟨s₀, J, ⟨hJsub.trans Finset.sdiff_subset, hJcard, fun h hh => (hall h hh).1,
      fun h hh => (hall h hh).2.1, fun h hh => (hall h hh).2.2.1, fun h hh => ?_⟩⟩
    obtain ⟨w, hw, hgt, -⟩ := (hall h hh).2.2.2
    exact ⟨w, hw, hgt⟩

/-- **The angles pack into at least `c_ord d` cycles** (Lemma E.1 in the heavy component of `r`).
Above the scale cutoff `K / d ≤ d / 10⁴`, so `q ≥ d / 8` angles give at least `d / 2000` edge-disjoint
cycles, each through its own designated angle. -/
theorem angles_cycles {σ : Type*} (G : BipOpenGraph (Fin k) (Fin k)) {d K : ℕ} {C_star : ℝ}
    (hscale : ScaleConditions C_star K d) (hkK : k ≤ K) {r : Fin k} {cand : Finset (Fin k)}
    {Δ : σ → Fin k → ℝ} {c : Fin k → ℝ} {e_in : ℝ} {q : ℕ} {pairOf : Fin q → σ}
    {head wit : Fin q → Fin k} (hA : AngleRegime G d r cand Δ c e_in q pairOf head wit) :
    ∃ (c' : ℕ) (cyc : Fin c' → AltCycle (G.compSubgraph d r)) (which : Fin c' ↪ Fin q),
      TK.c_ord_trial * (d : ℝ) ≤ (c' : ℝ) ∧
      (∀ x : Fin c', ∃ h2 : 2 ≤ (cyc x).len,
        (cyc x).buyer ⟨0, by omega⟩ = r ∧
        (cyc x).title ⟨0, by omega⟩ = head (which x) ∧
        (cyc x).buyer ((cyc x).next ⟨0, by omega⟩) = wit (which x)) ∧
      Pairwise (fun x₁ x₂ : Fin c' => Disjoint (cyc x₁).edgeSet (cyc x₂).edgeSet) := by
  have hd : 0 < d := by have := hscale.2.1; omega
  have hB : Fintype.card (Fin k) ≤ K := by rw [Fintype.card_fin]; exact hkK
  obtain ⟨c', cyc, which, hcount, hstart, hdisj, -⟩ := G.matched_angles_pack_cycles hd hB r head
    hA.head_inj hA.head_nbr wit hA.wit_ne hA.wit_edge hA.second
  refine ⟨c', cyc, which, ?_, hstart, hdisj⟩
  have hKd : ((K / d : ℕ) : ℝ) ≤ (d : ℝ) / 10000 :=
    (Nat.cast_div_le).trans hscale.2.2.2.1
  have h1 : q ≤ 8 * c' + K / d := by omega
  have h1' : (q : ℝ) ≤ 8 * (c' : ℝ) + ((K / d : ℕ) : ℝ) := by exact_mod_cast h1
  have h2 : (d : ℝ) ≤ 8 * (q : ℝ) := by exact_mod_cast hA.d_le
  have hc0 : (0 : ℝ) ≤ c' := Nat.cast_nonneg _
  unfold TK.c_ord_trial
  linarith

end Dichotomy

/-! ## Part 3: The nominated edges of the cycles are a batch of the entrance

Each passing cycle nominates one of its own edges. We want these nominations to be progress of the
entrance when the payment deletes them. Since the cycles are edge-disjoint, the nominations are
distinct, so at least `c_ord d_j` incidences of the full graph disappear at once, which is an
ordinary batch of a root entrance (`OracleDensePlacements.rootBatch_event`). -/

section Nominations

variable {n K k : ℕ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {j₀ : ℕ}

/-- **Deleting the nominated edges is a leaf event** at a root entrance. -/
theorem nominated_batch (hinp : inp.Valid j₀ V) (hdense : inp.j ≤ GlobalComplexity.levelsH K)
    (hroot : (inp.G.numEdges : ℝ) ≤ 500 * GlobalComplexity.budgetA K (inp.j - 1))
    {d : ℕ} {r : Fin k} {c' : ℕ} (cyc : Fin c' → AltCycle (inp.G.compSubgraph d r))
    (hdisj : Pairwise (fun x₁ x₂ : Fin c' => Disjoint (cyc x₁).edgeSet (cyc x₂).edgeSet))
    (nom : Fin c' → Fin k × Fin k) (hnom : ∀ x, nom x ∈ (cyc x).edgeSet)
    (hcount : TK.c_ord_trial * (GlobalComplexity.cutoffD K inp.j : ℝ) ≤ (c' : ℝ))
    {G'' : BipOpenGraph (Fin k) (Fin k)} (hdel : ∀ x, nom x ∉ G''.edges) :
    PhaseLeafEvent TK.c_ord_trial TK.c_sp_trial inp.inPB inp.inPT inp.G G'' inp.j := by
  classical
  have hinj : Function.Injective nom := by
    intro x₁ x₂ h
    by_contra hne
    have := Finset.disjoint_left.mp (hdisj hne) (hnom x₁)
    rw [h] at this
    exact this (hnom x₂)
  have hcard : (Finset.univ.image nom).card = c' := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  refine OracleDensePlacements.rootBatch_event hinp hdense hroot (B := Finset.univ.image nom)
    (fun e he => ?_) (by rw [hcard]; exact hcount)
  obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp he
  have hG : nom x ∈ (inp.G.compSubgraph d r).edges := (cyc x).edgeSet_subset (hnom x)
  exact Finset.mem_sdiff.mpr ⟨(BipOpenGraph.mem_compSubgraph_edges.mp hG).1, hdel x⟩

open LeanCubic.UpperBound.OracleDenseProp334 in
/-- **A table whose kept graph loses every nominated edge predicts progress.** -/
theorem modelOK_of_nominations (hinp : inp.Valid j₀ V)
    (hdense : inp.j ≤ GlobalComplexity.levelsH K)
    (hroot : (inp.G.numEdges : ℝ) ≤ 500 * GlobalComplexity.budgetA K (inp.j - 1))
    (hM : inp.G.perfectMatchings.Nonempty)
    {d : ℕ} {r : Fin k} {c' : ℕ} (cyc : Fin c' → AltCycle (inp.G.compSubgraph d r))
    (hdisj : Pairwise (fun x₁ x₂ : Fin c' => Disjoint (cyc x₁).edgeSet (cyc x₂).edgeSet))
    (nom : Fin c' → Fin k × Fin k) (hnom : ∀ x, nom x ∈ (cyc x).edgeSet)
    (hcount : TK.c_ord_trial * (GlobalComplexity.cutoffD K inp.j : ℝ) ≤ (c' : ℝ))
    {T : Fin k → Fin k → ℝ} {thr : ℝ}
    (hdel : ∀ x, nom x ∉ (keptGraph inp hM T thr).edges) :
    ModelOK inp hM T thr := by
  have hd := OracleDensePlacements.one_le_cutoffD hinp hdense
  have hc'0 : 0 < c' := by
    have h1 : (0 : ℝ) < TK.c_ord_trial * (GlobalComplexity.cutoffD K inp.j : ℝ) := by
      unfold TK.c_ord_trial
      have : (1 : ℝ) ≤ (GlobalComplexity.cutoffD K inp.j : ℝ) := by exact_mod_cast hd
      positivity
    have : (0 : ℝ) < c' := lt_of_lt_of_le h1 hcount
    exact_mod_cast this
  have hne : (keptGraph inp hM T thr).edges ≠ inp.G.edges := by
    intro he
    have hG : nom ⟨0, hc'0⟩ ∈ (inp.G.compSubgraph d r).edges :=
      (cyc _).edgeSet_subset (hnom ⟨0, hc'0⟩)
    have h1 := (BipOpenGraph.mem_compSubgraph_edges.mp hG).1
    rw [← he] at h1
    exact hdel _ h1
  exact modelOK_of_event hM hne ⟨inp.j, le_rfl,
    nominated_batch hinp hdense hroot cyc hdisj nom hnom hcount hdel⟩

end Nominations

/-! ## Part 4: The demand of the one-piece placement

Section F.5 checks the demand `p_i = |v_i(P) - v_i(Q)|` of the one-piece placement along with its
other demands, on the readers of the candidate heads (Section E.4). We measure it in units of the
working slot, like the other demands (`opAux`). Before we let the anchor fund it, we want it to fit
the anchor, `K_tax p_i ≤ F / (200 k)`. The reference buyer values both arms at `F`, so a larger
demand separates row `i` from the reference buyer on `P` or on `Q` by more than `N^{-18000}`, which
is a verified discrepancy on the intact working slot (`opPick_sem`). -/

section OnePieceDemand

open OracleDenseC2Prelim

variable {n K k : ℕ}

/-- **The auxiliary demand of the one-piece placement**: `|v_i(P_{s₀}) - v_i(Q_{s₀})|` in units of
the working slot on the readers of the heads `J`, and `0` elsewhere. -/
noncomputable def opAux (inp : EnclosedLevelInput n K k) (r : FinePrelimReady n K k)
    (s₀ : Fin r.v2.lay.S.numForeground) (J : Finset (Fin k)) (i : Fin k) : ℝ :=
  if i ∈ J.biUnion inp.G.readers then |pairD r s₀ i| / r.v2.full.sv i else 0

/-- Some demand of the one-piece placement misses the anchor at `K_tax = N^{1245}`. -/
def OpBig (inp : EnclosedLevelInput n K k) (r : FinePrelimReady n K k)
    (s₀ : Fin r.v2.lay.S.numForeground) (J : Finset (Fin k)) : Prop :=
  ∃ i, OracleDenseAuditF5.Fm k / (200 * k) < OracleDenseF1Transfer.KtaxF k * opAux inp r s₀ J i

/-- The discrepancy of a large demand of row `i`: the arm `P` or `Q`, whichever separates `i`
from the reference buyer more in units of the working slot. -/
noncomputable def opPick (inp : EnclosedLevelInput n K k) (r : FinePrelimReady n K k)
    (s₀ : Fin r.v2.lay.S.numForeground) (i : Fin k) : EnclosedLevelOutcome k :=
  if |(r.v2.fgRead i s₀).1 / r.v2.full.sv i -
        (r.v2.fgRead inp.r_ref s₀).1 / r.v2.full.sv inp.r_ref| ≤
      |(r.v2.fgRead i s₀).2 / r.v2.full.sv i -
        (r.v2.fgRead inp.r_ref s₀).2 / r.v2.full.sv inp.r_ref| then
    .discrepancy (r.v2.lay.S.fgRight s₀) i inp.r_ref
  else .discrepancy (r.v2.lay.S.fgLeft s₀) i inp.r_ref

variable {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {j₀ : ℕ}
  {r : FinePrelimReady n K k}

lemma opAux_nonneg (hinp : inp.Valid j₀ V) (hr : r.Valid j₀ V inp)
    (s₀ : Fin r.v2.lay.S.numForeground) (J : Finset (Fin k)) (i : Fin k) :
    0 ≤ opAux inp r s₀ J i := by
  unfold opAux
  split_ifs
  · rw [hr.v2.sv_eq]; exact div_nonneg (abs_nonneg _) (hinp.mval_pos i).le
  · exact le_rfl

/-- On a reader of a head, the demand in measure units is the pair's difference. -/
lemma opAux_mul (hinp : inp.Valid j₀ V) (hr : r.Valid j₀ V inp)
    {s₀ : Fin r.v2.lay.S.numForeground} {J : Finset (Fin k)} {i : Fin k}
    (hi : i ∈ J.biUnion inp.G.readers) :
    opAux inp r s₀ J i * r.v2.full.sv i = |pairD r s₀ i| := by
  have hW := hinp.mval_pos i
  simp only [opAux, hi, ↓reduceIte]
  rw [hr.v2.sv_eq]
  field_simp

/-- Without a large demand, every demand fits the anchor. -/
lemma opAux_fit {s₀ : Fin r.v2.lay.S.numForeground} {J : Finset (Fin k)}
    (h : ¬ OpBig inp r s₀ J) (i : Fin k) :
    OracleDenseF1Transfer.KtaxF k * opAux inp r s₀ J i ≤ OracleDenseAuditF5.Fm k / (200 * k) := by
  by_contra hlt
  exact h ⟨i, lt_of_not_ge hlt⟩

/-- **The discrepancy of a large one-piece demand is verified.** If `K_tax p_i > F / (200 k)`,
the arm that separates row `i` from the reference buyer more does so by more than `N^{-18000}` in
units of the working slot, since the reference buyer values both arms at `F`. -/
theorem opPick_sem {C_w : ℝ} (hinp : inp.Valid j₀ V) (hr : r.Valid j₀ V inp)
    {s₀ : Fin r.v2.lay.S.numForeground} {J : Finset (Fin k)} {i : Fin k}
    (hi : OracleDenseAuditF5.Fm k / (200 * k) <
      OracleDenseF1Transfer.KtaxF k * opAux inp r s₀ J i) :
    (opPick inp r s₀ i).Sem C_w V inp := by
  have hk1 : 1 ≤ k := by have := hinp.two_le_k; omega
  have hKt : 0 < OracleDenseF1Transfer.KtaxF k := lt_of_lt_of_le one_pos (KtaxF_ge_one hk1)
  have hmem : i ∈ J.biUnion inp.G.readers := by
    by_contra hn
    simp only [opAux, hn, ↓reduceIte, mul_zero] at hi
    exact absurd hi (not_lt.mpr (Fm_div_pos hk1).le)
  set W : Fin k → ℝ := fun x => inp.mval V x inp.W_slot.toSet with hWdef
  have hWi : 0 < W i := hinp.mval_pos i
  have hWr : 0 < W inp.r_ref := hinp.mval_pos inp.r_ref
  set Pc := r.v2.lay.S.fgLeft s₀
  set Qc := r.v2.lay.S.fgRight s₀
  -- the reference buyer reads both arms at `F`
  obtain ⟨h0, h1⟩ := hr.v2.stock_valid.hFgRef s₀
  rw [hr.v2.P_frame.2.1, c2Bank_normVal hr.v2.sv_eq (sv_pos hinp hr.v2.sv_eq)] at h0 h1
  have hbb : inp.mval V inp.r_ref Pc.toSet / W inp.r_ref =
      inp.mval V inp.r_ref Qc.toSet / W inp.r_ref := h0.trans h1.symm
  -- the demand in units of the working slot
  have haux : opAux inp r s₀ J i =
      |inp.mval V i Pc.toSet / W i - inp.mval V i Qc.toSet / W i| := by
    simp only [opAux, hmem, ↓reduceIte]
    rw [pairD_eq hr, hr.v2.sv_eq, ← sub_div, abs_div, abs_of_pos hWi]
  have hbig : OracleDenseAuditF5.Fm k / (200 * k) / OracleDenseF1Transfer.KtaxF k <
      opAux inp r s₀ J i := by
    rw [div_lt_iff₀ hKt]; linarith [mul_comm (OracleDenseF1Transfer.KtaxF k) (opAux inp r s₀ J i)]
  have hgap := aux_gap hk1
  have htri : |inp.mval V i Pc.toSet / W i - inp.mval V i Qc.toSet / W i| ≤
      |inp.mval V i Pc.toSet / W i - inp.mval V inp.r_ref Pc.toSet / W inp.r_ref| +
        |inp.mval V i Qc.toSet / W i - inp.mval V inp.r_ref Qc.toSet / W inp.r_ref| := by
    rw [hbb]
    have := abs_sub_le (inp.mval V i Pc.toSet / W i)
      (inp.mval V inp.r_ref Qc.toSet / W inp.r_ref) (inp.mval V i Qc.toSet / W i)
    rw [abs_sub_comm (inp.mval V inp.r_ref Qc.toSet / W inp.r_ref)] at this
    exact this
  rw [haux] at hbig
  unfold opPick
  simp only [hr.v2.fgRead_eq, hr.v2.sv_eq]
  split_ifs with hle
  · refine ⟨(hr.v2.stock_valid.hFgSub s₀).2, ?_⟩
    rw [disc_thr_eq]
    linarith
  · refine ⟨(hr.v2.stock_valid.hFgSub s₀).1, ?_⟩
    rw [disc_thr_eq]
    push Not at hle
    linarith

/-- Every pick is a discrepancy. -/
lemma opPick_disc (inp : EnclosedLevelInput n K k) (r : FinePrelimReady n K k)
    (s₀ : Fin r.v2.lay.S.numForeground) (i : Fin k) :
    ∃ D i₁ i₂, opPick inp r s₀ i = .discrepancy D i₁ i₂ := by
  unfold opPick
  split_ifs
  · exact ⟨_, _, _, rfl⟩
  · exact ⟨_, _, _, rfl⟩

/-- **The one-piece demand is funded at a calibrated exit.** At the exit that pays from the
reserve, every demand is at most `2 t c_i` in measure units. Some reader of a head reads more than
`e_out c_w`, so this exit is out of reach as soon as `2 t ≤ e_out`. -/
theorem onePiece_unfunded_absurd (hinp : inp.Valid j₀ V) (hr : r.Valid j₀ V inp) {d : ℕ}
    {cand : Finset (Fin k)} {e_in e_out t : ℝ} {s₀ : Fin r.v2.lay.S.numForeground}
    {J : Finset (Fin k)}
    (hreg : OnePieceRegime inp.G d cand (pairD r) (resC r) e_in e_out s₀ J) (hJ : J.Nonempty)
    (ht : 2 * t ≤ e_out)
    (hcal : ∀ i, opAux inp r s₀ J i * r.v2.full.sv i ≤ 2 * t * resC r i) : False := by
  obtain ⟨h, hh⟩ := hJ
  obtain ⟨w, hw, hgt⟩ := hreg.large h hh
  have hmem : w ∈ J.biUnion inp.G.readers := Finset.mem_biUnion.mpr ⟨h, hh, hw⟩
  have h1 := hcal w
  rw [opAux_mul hinp hr hmem] at h1
  have hc := resC_nonneg hinp hr w
  have h2 : 2 * t * resC r w ≤ e_out * resC r w := mul_le_mul_of_nonneg_right ht hc
  linarith

/-- In the one-piece regime the heads are nonempty: there are `10 d ≥ 10⁴` of them. -/
lemma onePiece_J_nonempty {G : BipOpenGraph (Fin k) (Fin k)} {d : ℕ} {cand : Finset (Fin k)}
    {σ : Type*} {Δ : σ → Fin k → ℝ} {c : Fin k → ℝ} {e_in e_out : ℝ} {s₀ : σ}
    {J : Finset (Fin k)} (hreg : OnePieceRegime G d cand Δ c e_in e_out s₀ J) (hd : 1 ≤ d) :
    J.Nonempty := by
  rw [← Finset.card_pos, hreg.card]; omega

end OnePieceDemand

/-! ## Part 5: The runs of the level's own pieces when some home backups move

The one-piece placement moves the first home backup of a candidate head to the depot, so the
holdings of its candidates are not the pieces of a layout, and `ownPieces_layout` does not apply.
We want the extended invariant for them all the same. In the run count of Appendix H.1, only the
bases, the shell grants and the pairs of home backups are counted as families. Every other piece
counts on its own. So, we treat the home backups of the heads `Jx` like promoted ones. They join
the pieces that count on their own, wherever they sit (`famPl`, `ownGen`), and only the size of
`Jx` enters the bound. `frag2_gen` combines this with the facts of the audit on the stopped layout,
as `OracleDenseFinePrelim.frag2_exit` does. -/

section OwnGen

open OracleDenseC2Prelim

variable {n k : ℕ} {P : StockParams (Fin k) (Fin k)}

/-- The level's pieces at title `t` that form the three families of the run count: the base grant,
the shell grant away from the depot, and the two home backups of a title outside `Jx` whose
backups were not promoted. -/
noncomputable def famPl (L : LayV2 k P) (a : Fin 2) (Jx : Finset (Fin k)) (t : Fin k) :
    List CakeSlot :=
  [L.base t] ++ ((if t = L.d then [] else [L.sg a t]) ++
    (if UnpromT L.S t ∧ t ∉ Jx then [atom L.S (.home t 0), atom L.S (.home t 1)] else []))

lemma length_famPl_le (L : LayV2 k P) (a : Fin 2) (Jx : Finset (Fin k)) (t : Fin k) :
    (famPl L a Jx t).length ≤ 4 := by
  unfold famPl; split_ifs <;> simp

/-- **The runs of the families and of further pieces** (Appendix H.1). Let the joint blocks be
intervals of the stock's order, at most `B_*` of them. The three families of `famPl`, one further
family cut consecutively in the stock's order and further pieces `Y` satisfy the hypotheses
`hPElen`, `hPEe` and `hPEruns` of `denseGrantsFrag2_of_layout`, as long as `Y` and `Jx` fit the
allowance. -/
theorem ownGen {K j : ℕ} {β : Type*} [DecidableEq β] {blk : Fin k → β} (hk : 1 ≤ k)
    {B : EntranceBank n (Fin k)} {V : Fin n → CakeValuation} {ne : Bool} {L : LayV2 k P}
    (hL : LayOKV2 L B V ne) (hPk : P.k = k)
    (hpos : ∀ t, ((stockPos P t : Fin P.k) : ℕ) = (stockOrder k t : ℕ))
    (hbase : IsConsecutiveShellPartition hk (atom L.S .baseR)
      fun p => L.base ((stockOrder k).symm p))
    (a : Fin 2) (hsg : IsConsecutiveShellPartition hk (atom L.S (.sp (tI a)))
      fun i => L.sg a (shellTitle L.d i))
    (hB : (Finset.univ.image blk).card ≤ Bmax K) (hc : ContigBlk (blk ∘ (stockOrder k).symm))
    {Te : CakeSlot} {Fe : Fin k → CakeSlot} (hFe : IsConsecutiveShellPartition hk Te Fe)
    (Jx : Finset (Fin k)) (Y : Fin k → List CakeSlot)
    (hpw : GrantsPW fun l => famPl L a Jx l ++ (famGrants Fe (stockOrder k) ∅ l ++ Y l))
    (hbud : 200 * P.m + Jx.card + 1 + ∑ l, (Y l).length ≤ ownX K j) :
    ∃ eo : Fin k → ℕ,
      (∀ l, (famPl L a Jx l).length + (famGrants Fe (stockOrder k) ∅ l ++ Y l).length ≤
        P0 + eo l) ∧
      ∑ l, eo l ≤ ownX K j ∧
      blockRuns blk (fun l => famPl L a Jx l ++ (famGrants Fe (stockOrder k) ∅ l ++ Y l)) ≤
        ownRuns K j := by
  classical
  have hS := hL.stock
  set σ := stockOrder k
  set p0 : Fin k → List CakeSlot := fun t => [L.base t] with hp0
  set p1 : Fin k → List CakeSlot := fun t => if t = L.d then [] else [L.sg a t] with hp1
  set p2 : Fin k → List CakeSlot := fun t =>
    if UnpromT L.S t ∧ t ∉ Jx then [atom L.S (.home t 0), atom L.S (.home t 1)] else [] with hp2
  set p3 : Fin k → List CakeSlot := fun t => famGrants Fe σ ∅ t with hp3
  have heq : (fun l => famPl L a Jx l ++ (famGrants Fe σ ∅ l ++ Y l)) =
      fun t => p0 t ++ (p1 t ++ (p2 t ++ (p3 t ++ Y t))) := by
    funext t; simp only [famPl, hp0, hp1, hp2, hp3, List.append_assoc]
  have hR : GrantsPW fun t => p0 t ++ (p1 t ++ (p2 t ++ (p3 t ++ Y t))) := by
    rw [← heq]; exact hpw
  obtain ⟨-, h1r, -⟩ := hR.split
  obtain ⟨-, h2r, -⟩ := h1r.split
  obtain ⟨-, h3r, -⟩ := h2r.split
  obtain ⟨-, hY, -⟩ := h3r.split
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
  have r2 : blockRuns blk p2 ≤ (Finset.univ.image blk).card + (promTitles L.S ∪ Jx).card := by
    have hU : ∀ t, TK.slotListSet (p2 t) =
        TK.slotListSet (famGrants (pairSlot L.S hPk) σ ((promTitles L.S ∪ Jx).image σ) t) := by
      intro t
      have hmem : σ t ∈ (promTitles L.S ∪ Jx).image σ ↔ ¬ (UnpromT L.S t ∧ t ∉ Jx) := by
        rw [σ.injective.mem_finset_image, Finset.mem_union]
        simp only [promTitles, Finset.mem_filter, Finset.mem_univ, true_and]
        tauto
      simp only [hp2, famGrants]
      by_cases hu : UnpromT L.S t ∧ t ∉ Jx
      · rw [ite_eq_left hu, ite_eq_right (fun h => (hmem.mp h) hu), TK.slotListSet_singleton,
          ← homes_pairSlot hL.adj hPk hpos t]
        rw [TK.slotListSet_cons, TK.slotListSet_singleton]
        show (L.S.homeBackup (t, 0)).toSet ∪ (L.S.homeBackup (t, 1)).toSet = _
        rw [hS.hUnpromotedEq _ hu.1.1, hS.hUnpromotedEq _ hu.1.2]
      · rw [ite_eq_right hu, ite_eq_left (hmem.mpr hu)]
    have e : blockRuns blk p2 =
        blockRuns blk (famGrants (pairSlot L.S hPk) σ ((promTitles L.S ∪ Jx).image σ)) :=
      blockRuns_congr blk fun b => by simp only [grantUnion, hU]
    have := blockRuns_famGrants_le (pairSlot_consec hL.adj hPk hk) blk σ hc
      ((promTitles L.S ∪ Jx).image σ)
    rw [e]
    exact this.trans (Nat.add_le_add_left Finset.card_image_le _)
  have r3 : blockRuns blk p3 ≤ (Finset.univ.image blk).card := by
    have := blockRuns_famGrants_le hFe blk σ hc ∅
    simpa using this
  have rY : blockRuns blk Y ≤ ∑ t, (Y t).length := blockRuns_le_length blk hY
  have hprom := card_promTitles_le hS
  have hun : (promTitles L.S ∪ Jx).card ≤ (promTitles L.S).card + Jx.card :=
    Finset.card_union_le _ _
  have hruns : blockRuns blk (fun t => p0 t ++ (p1 t ++ (p2 t ++ (p3 t ++ Y t)))) ≤
      blockRuns blk p0 + (blockRuns blk p1 + (blockRuns blk p2 + (blockRuns blk p3 +
        blockRuns blk Y))) := by
    have a0 := blockRuns_append_le blk hR
    have a1 := blockRuns_append_le blk h1r
    have a2 := blockRuns_append_le blk h2r
    have a3 := blockRuns_append_le blk h3r
    omega
  refine ⟨fun t => (Y t).length, fun l => ?_, ?_, ?_⟩
  · have h1 := length_famPl_le L a Jx l
    have h2 := famGrants_length_le Fe σ ∅ l
    simp only [List.length_append]
    unfold P0
    omega
  · show ∑ t, (Y t).length ≤ ownX K j
    omega
  · rw [heq]
    have hB4 : 4 * (Finset.univ.image blk).card ≤ 16 * (Bmax K + 1) := by
      have := Nat.mul_le_mul_left 4 hB
      generalize Bmax K = Bm at this ⊢
      omega
    unfold ownRuns
    generalize Bmax K = Bm at hB4 ⊢
    generalize ownX K j = X at hbud ⊢
    omega

end OwnGen

section OwnGenReady

open OracleDenseC2Prelim
open LeanCubic.UpperBound.OracleDenseF1Complete (grantsPW_drop_mid)

variable {n K k : ℕ} {C_w : ℝ} {j₀ : ℕ} {V : Fin n → CakeValuation}
  {inp : EnclosedLevelInput n K k}

/-- **The extended invariant for the families, further pieces and a payment.** In layout `a` of
a ready hand-off, the families of `famPl`, the recut grants, further pieces `Y` and a payment that
is one family in the stock's order satisfy `DenseGrantsFrag2` at level `j`, whenever they are
disjoint and `Y` and `Jx` fit the allowance. -/
theorem frag2_gen (hinp : inp.Valid j₀ V) (hdense : inp.j ≤ GlobalComplexity.levelsH K)
    {β : Type*} [DecidableEq β] {blk : Fin k → β}
    (hB : (Finset.univ.image blk).card ≤ Bmax K) (hc : ContigBlk (blk ∘ (stockOrder k).symm))
    {r : FinePrelimReady n K k} (hr : r.Valid j₀ V inp) (a : Fin 2)
    {recut : Fin k → List CakeSlot}
    (hctx : RecutCtx C_w j₀ V inp blk (r.v2.st.layout a).child recut)
    (Jx : Finset (Fin k)) (Y : Fin k → List CakeSlot)
    (hbud : 200 * GlobalComplexity.stockM K inp.j + Jx.card + 2 + ∑ l, (Y l).length ≤
      2000 * GlobalComplexity.stockM K inp.j + 500)
    (hk : 1 ≤ k) {pay : Fin k → List CakeSlot} (hpay : PayFam hk (stockOrder k) pay)
    (hpw : GrantsPW fun l => (famPl r.v2.lay a Jx l ++ (recut l ++ Y l)) ++ pay l) :
    DenseGrantsFrag2 K inp.j inp.G inp.reader blk
      (fun l => (famPl r.v2.lay a Jx l ++ (recut l ++ Y l)) ++ pay l) := by
  classical
  obtain ⟨X, F, hF, hset, hlen⟩ := hpay
  set σ := stockOrder k
  set ex : Fin k → List CakeSlot := fun l => famGrants F σ ∅ l ++ (Y l ++ lastE0 k l) with hex
  have hfam : ∀ l, famGrants F σ ∅ l = [F (σ l)] := fun l => by simp [famGrants]
  have hpw1 : GrantsPW fun l => (famPl r.v2.lay a Jx l ++ (recut l ++ Y l)) ++ [F (σ l)] :=
    grantsPW_replace hpw fun l => (hset l).symm
  have hpw2 : GrantsPW fun l =>
      ((famPl r.v2.lay a Jx l ++ (recut l ++ Y l)) ++ [F (σ l)]) ++ lastE0 k l :=
    grantsPW_append_empties hpw1 fun l T hT => by
      unfold lastE0 at hT
      split_ifs at hT
      · rw [List.mem_singleton.mp hT]; exact e0_toSet
      · simp at hT
  have hpwg' : GrantsPW fun l => famPl r.v2.lay a Jx l ++ (recut l ++ ex l) := by
    refine hpw2.perm fun l => ?_
    simp only [hex, hfam, List.append_assoc]
    rw [← Multiset.coe_eq_coe]
    simp only [← Multiset.coe_add, ← Multiset.cons_coe, ← Multiset.singleton_add,
      Multiset.coe_nil, add_zero]
    abel
  have hpwPE : GrantsPW fun l =>
      famPl r.v2.lay a Jx l ++ (famGrants F σ ∅ l ++ (Y l ++ lastE0 k l)) :=
    grantsPW_drop_mid (A := famPl r.v2.lay a Jx) (B := recut) (C := ex) (by
      refine hpwg'.perm fun l => ?_
      rfl)
  have hm : r.v2.P.m = GlobalComplexity.stockM K inp.j := hr.v2.P_m
  have hX : ownX K inp.j = 2000 * GlobalComplexity.stockM K inp.j + 500 := by
    unfold ownX; rw [min_eq_left hdense]
  have hd : r.v2.lay.d = depot₀ inp := hr.v2.lay_d
  have hsg : IsConsecutiveShellPartition hk (atom r.v2.lay.S (.sp (tI a)))
      fun i => r.v2.lay.sg a (shellTitle r.v2.lay.d i) := by
    rw [hd]; exact (hr.v2.shells a).2 hk
  have hE0 := sum_lastE0 k
  obtain ⟨eo, hPElen, hPEe, hPEruns⟩ := ownGen (K := K) (j := inp.j) hk hr.v2.lay_ok hr.v2.P_k
    hr.v2.pos_eq (hr.v2.base_raw hk) a hsg hB hc hF Jx (fun l => Y l ++ lastE0 k l) hpwPE (by
      rw [hX, hm]
      have : ∑ l, (Y l ++ lastE0 k l).length = ∑ l, (Y l).length + ∑ l, (lastE0 k l).length := by
        rw [← Finset.sum_add_distrib]; simp
      rw [this]
      omega)
  obtain ⟨s, rest, hrec, hshr, hfr, hpost⟩ := hctx.steps
  have hmain := denseGrantsFrag2_of_layout hinp hdense hctx.child_valid hctx.child_j hctx.child_G
    hctx.coarse hrec hshr blk hfr hpost (famPl r.v2.lay a Jx) ex hpwg' eo hPElen hPEe hPEruns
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

end OwnGenReady

/-! ## Part 6: The one-piece placement on the stopped layout

At the exit of Section E.4, we place the outlier `P = P_{s₀}` at the depot and keep the first home
backup `D_h` of every head `h ∈ J` at its head (`opOne`). Candidate `h ∈ J` moves `P` to `h` and
`D_h` to the depot (`OracleDenseProp334.onePiecePlacement`), so the depot serves as `h₀`. Every
other piece stays where the stopped layout `dst` put it. The fixed pieces of a title are the
families of `famPl` with `Jx = J`, the recut grants of the children, the further pieces `Xe` at the
depot, and the remaining pieces of the layout (`opRest`): the depot's shell grant and whole slots,
the leftover, the arms other than `P`, and the home backups of `J` and of promoted titles that are
not movable. The holdings of every candidate are then `famPl` and the recut grants followed by
further pieces, which is what `frag2_gen` needs. -/

section OnePieceDef

open OracleDenseC2Prelim

variable {n K k : ℕ}

/-- The remaining pieces of title `t` in layout `a`: the depot's shell grant, the home backups of
`t` that are neither in a family nor movable, the arms other than `P_{s₀}`, and the depot's whole
slots and leftover. -/
noncomputable def opRest {P : StockParams (Fin k) (Fin k)} (L : LayV2 k P) (a : Fin 2)
    (J : Finset (Fin k)) (s₀ : Fin L.S.numForeground) (t : Fin k) : List CakeSlot :=
  (if t = L.d then [L.sg a t] else []) ++
    ((if UnpromT L.S t ∧ t ∉ J then []
      else if t ∈ J then [atom L.S (.home t 1)]
      else [atom L.S (.home t 0), atom L.S (.home t 1)]) ++
    (((armsAt L t).filter fun x => x ≠ AIdx.arm s₀ 0).map (atom L.S) ++
      (if t = L.d then (extraV2 k L.S.numForeground a).map (atom L.S) ++ L.depT.map Prod.fst
       else [])))

/-- **The remaining pieces are `O(m)`**: at most `7 + |leftover| + 2 |promoted| + |J| + 2 m`. -/
lemma sum_opRest_le {P : StockParams (Fin k) (Fin k)} (L : LayV2 k P) (a : Fin 2)
    (J : Finset (Fin k)) (s₀ : Fin L.S.numForeground) :
    ∑ t, (opRest L a J s₀ t).length ≤
      7 + L.depT.length + 2 * (promTitles L.S).card + J.card + 2 * L.S.numForeground := by
  classical
  have e : ∀ t, (opRest L a J s₀ t).length ≤
      (if t = L.d then 7 + L.depT.length else 0) +
        ((if t ∈ J then 1 else 0) + (if UnpromT L.S t then 0 else 2)) +
          nArmOf L.site L.d t := by
    intro t
    have harm : (((armsAt L t).filter fun x => x ≠ AIdx.arm s₀ 0).map (atom L.S)).length ≤
        nArmOf L.site L.d t := by
      rw [List.length_map, ← length_armsAt]; exact List.length_filter_le _ _
    have hh : (if UnpromT L.S t ∧ t ∉ J then []
        else if t ∈ J then [atom L.S (.home t 1)]
        else [atom L.S (.home t 0), atom L.S (.home t 1)] : List CakeSlot).length ≤
        (if t ∈ J then 1 else 0) + (if UnpromT L.S t then 0 else 2) := by
      by_cases hu : UnpromT L.S t <;> by_cases hJ : t ∈ J <;> simp [hu, hJ]
    unfold opRest
    simp only [List.length_append]
    by_cases ht : t = L.d
    · simp only [ht, ↓reduceIte, List.length_append, List.length_map,
        extraV2, List.length_cons, List.length_nil] at hh harm ⊢
      omega
    · simp only [ht, ↓reduceIte, List.length_nil] at hh harm ⊢
      omega
  have hp : ∑ t, (if UnpromT L.S t then 0 else 2) = 2 * (promTitles L.S).card := by
    rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, smul_eq_mul, mul_comm]
    rfl
  have hJs : ∑ t, (if t ∈ J then 1 else 0) = J.card := by
    rw [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter, Nat.cast_id]
  have hd : ∑ t, (if t = L.d then 7 + L.depT.length else 0) = 7 + L.depT.length := by
    rw [Finset.sum_ite_eq']; simp
  calc ∑ t, (opRest L a J s₀ t).length
      ≤ ∑ t, ((if t = L.d then 7 + L.depT.length else 0) +
          ((if t ∈ J then 1 else 0) + (if UnpromT L.S t then 0 else 2)) +
            nArmOf L.site L.d t) := Finset.sum_le_sum fun t _ => e t
    _ = 7 + L.depT.length + 2 * (promTitles L.S).card + J.card + 2 * L.S.numForeground := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, hp, hJs, hd,
        sum_nArmOf]
      ring

/-- The data of the one-piece exit: the stopped layout, its recut grants, the further pieces at
the depot, the saved account and the paying slot. -/
structure OPExitIn (n K k : ℕ) where
  dst : Fin 2
  recut : Fin k → List CakeSlot
  Xe : Fin k → List CakeSlot
  acct : EnclosedAccount k
  run : CakeSlot

/-- **The pieces of the one-piece placement** (Section E.4): `P = P_{s₀}` at the depot, the first
home backup of every head of `J` at its head as `D_h`, and `Q = Q_{s₀}` as the comparison piece. -/
noncomputable def opOne (r : FinePrelimReady n K k) (X : OPExitIn n K k) (J : Finset (Fin k))
    (s₀ : Fin r.v2.lay.S.numForeground) : OracleDenseProp334.OnePiece k where
  base t := famPl r.v2.lay X.dst J t ++ (X.recut t ++ (opRest r.v2.lay X.dst J s₀ t ++ X.Xe t))
  Pc := atom r.v2.lay.S (.arm s₀ 0)
  Qc := atom r.v2.lay.S (.arm s₀ 1)
  D s := if s ∈ J then [atom r.v2.lay.S (.home s 0)] else []
  J := J
  h₀ := r.v2.lay.d

/-- **The one-piece placement**, paid from the single slot `run`. -/
noncomputable def opPlacement (r : FinePrelimReady n K k) (X : OPExitIn n K k)
    (J : Finset (Fin k)) (s₀ : Fin r.v2.lay.S.numForeground) (lam : ℝ) (hk : 0 < k) :
    OracleDenseProp334.Placement k 2 (Option (Fin k)) (Fin k) :=
  OracleDenseProp334.onePiecePlacement hk X.acct X.run [] (opOne r X J s₀) lam

open Classical in
/-- **The one-piece exit** (Sections E.4 and F.5): select a head by Proposition 3.3.5, move `P`
there, and pay a certified plan from `run` in the stock's order. -/
noncomputable def runOnePieceExit (inp : EnclosedLevelInput n K k) (r : FinePrelimReady n K k)
    (X : OPExitIn n K k) (J : Finset (Fin k)) (s₀ : Fin r.v2.lay.S.numForeground) (lam : ℝ) :
    RWTree n (OracleDenseProp334.PlOutcome k) :=
  if hk : 0 < k then runPlacementOrd inp (opPlacement r X J s₀ lam hk) (stockOrder k).symm
  else .pure .declined

/-- The movable pieces that candidate `c` gives title `l`. -/
noncomputable def owned (r : FinePrelimReady n K k) (X : OPExitIn n K k) (J : Finset (Fin k))
    (s₀ : Fin r.v2.lay.S.numForeground) (c l : Fin k) : List CakeSlot :=
  (Finset.univ.filter fun i => (opOne r X J s₀).own c i = l).toList.flatMap (opOne r X J s₀).piece

lemma opHold_eq (r : FinePrelimReady n K k) (X : OPExitIn n K k) (J : Finset (Fin k))
    (s₀ : Fin r.v2.lay.S.numForeground) (lam : ℝ) (hk : 0 < k) (c l : Fin k) :
    (opPlacement r X J s₀ lam hk).hold c l = famPl r.v2.lay X.dst J l ++
      (X.recut l ++ ((opRest r.v2.lay X.dst J s₀ l ++ X.Xe l) ++ owned r X J s₀ c l)) := by
  have hb : (opOne r X J s₀).base l = famPl r.v2.lay X.dst J l ++
      (X.recut l ++ (opRest r.v2.lay X.dst J s₀ l ++ X.Xe l)) := rfl
  show (opOne r X J s₀).base l ++ owned r X J s₀ c l = _
  rw [hb]
  simp only [List.append_assoc]

/-- **Every candidate moves `1 + |J|` pieces in total.** -/
lemma sum_owned_le (r : FinePrelimReady n K k) (X : OPExitIn n K k) (J : Finset (Fin k))
    (s₀ : Fin r.v2.lay.S.numForeground) (c : Fin k) :
    ∑ l, (owned r X J s₀ c l).length ≤ 1 + J.card := by
  classical
  have e : ∀ l, (owned r X J s₀ c l).length =
      ∑ i ∈ Finset.univ.filter (fun i => (opOne r X J s₀).own c i = l),
        ((opOne r X J s₀).piece i).length := by
    intro l
    unfold owned
    rw [List.length_flatMap, Finset.sum_map_toList]
  simp only [e]
  rw [Finset.sum_fiberwise, Fintype.sum_option]
  have hD : ∑ s : Fin k, ((opOne r X J s₀).piece (some s)).length = J.card := by
    have e2 : ∀ s : Fin k, ((opOne r X J s₀).piece (some s)).length = if s ∈ J then 1 else 0 := by
      intro s; simp only [OracleDenseProp334.OnePiece.piece, opOne]; split_ifs <;> simp
    simp only [e2]
    rw [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter, Nat.cast_id]
  rw [hD]
  simp [OracleDenseProp334.OnePiece.piece, opOne]

end OnePieceDef

/-! ## Part 7: The one-piece exit returns outcomes with the guarantee of the audit

The exit receives the facts of the audit on the stopped layout `dst` (`RecutCtx`), the saved
account, whose grants are the layout's pieces, the recut grants and the further pieces at the depot,
and the decomposition of the working slot outside the paying slot into the fixed and the movable
pieces (`OPExitIn.Valid`). Every candidate's holdings, with a payment in the stock's order, satisfy
the extended invariant (`frag2_opHold`), and so do the saved grants (`frag2_opSaved`). Hence every
verified outcome satisfies `AuditPost`, and the exit asks at most `(5/64) levelWorkBudget C_w K j`
queries (`runOnePieceExit_spec`). -/

section OnePieceSpec

open OracleDenseC2Prelim
open LeanCubic.UpperBound.OracleDenseProp334
open LeanCubic.UpperBound.OracleDenseNarrowPay (costNarrow)
open LeanCubic.UpperBound.OracleDenseF1Complete (AuditPost)
open LeanCubic.UpperBound.OracleDenseAuditG3 (outGrants titleReaders)

variable {n K k : ℕ} {C_w : ℝ} {j₀ : ℕ} {V : Fin n → CakeValuation}
  {inp : EnclosedLevelInput n K k}

/-- **What the one-piece exit needs.** The audit's facts on the stopped layout `dst`, at most
`762 m + 466` further pieces, at most `10 m` heads, a valid saved account on the paying slot `run`
(with at most `33` slots) whose grants are the layout's pieces, the recut grants and the further
pieces, and the decomposition of the working slot outside `run` into the fixed and the movable
pieces of `opOne`. -/
structure OPExitIn.Valid (C_w : ℝ) (j₀ : ℕ) (V : Fin n → CakeValuation)
    (inp : EnclosedLevelInput n K k) {β : Type*} [DecidableEq β] (blk : Fin k → β)
    (r : FinePrelimReady n K k) (X : OPExitIn n K k) (J : Finset (Fin k))
    (s₀ : Fin r.v2.lay.S.numForeground) : Prop where
  ctx : RecutCtx C_w j₀ V inp blk (r.v2.st.layout X.dst).child X.recut
  Xe_le : ∑ l, (X.Xe l).length ≤ 762 * GlobalComplexity.stockM K inp.j + 466
  J_le : J.card ≤ 10 * GlobalComplexity.stockM K inp.j
  acct_valid : X.acct.Valid V inp
  acct_pos : ∀ a, 0 < X.acct.effVal V inp a
  acct_E : TK.wslotSet X.acct.E = X.run.toSet
  acct_E_len : X.acct.E.length ≤ 33
  acct_grants : X.acct.grants = fun l => placedL r.v2.lay X.dst l ++ (X.recut l ++ X.Xe l)
  run_sub : X.run.toSet ⊆ inp.W_slot.toSet
  pieces : OracleLastStep2.PiecesValid (inp.W_slot.toSet \ X.run.toSet) (opOne r X J s₀).base
    (opOne r X J s₀).piece

variable {β : Type*} [DecidableEq β] {blk : Fin k → β} {r : FinePrelimReady n K k}
  {X : OPExitIn n K k} {J : Finset (Fin k)} {s₀ : Fin r.v2.lay.S.numForeground}

/-- The placement of the exit is valid. -/
theorem opPlacement_valid (hX : X.Valid C_w j₀ V inp blk r J s₀) (lam : ℝ) (hk : 0 < k) :
    (opPlacement r X J s₀ lam hk).Valid V inp := by
  have hset : TK.slotListSet [X.run] = X.run.toSet := TK.slotListSet_singleton _
  refine ⟨hX.acct_valid, hX.acct_pos, List.pairwise_singleton _ _, ?_, ?_, ?_⟩
  · show TK.slotListSet [X.run] = _
    rw [hset]; exact hX.acct_E.symm
  · show TK.slotListSet [X.run] ⊆ _
    rw [hset]; exact hX.run_sub
  · show OracleLastStep2.PiecesValid (inp.W_slot.toSet \ TK.slotListSet [X.run]) _ _
    rw [hset]; exact hX.pieces

/-- **The holdings of every candidate, with a payment in the stock's order, satisfy the extended
invariant.** -/
theorem frag2_opHold (hinp : inp.Valid j₀ V) (hdense : inp.j ≤ GlobalComplexity.levelsH K)
    (hB : (Finset.univ.image blk).card ≤ Bmax K) (hc : ContigBlk (blk ∘ (stockOrder k).symm))
    (hr : r.Valid j₀ V inp) (hX : X.Valid C_w j₀ V inp blk r J s₀) {lam : ℝ} (hk : 0 < k)
    (c : Fin k) {pay : Fin k → List CakeSlot} (hpay : PayFam hk (stockOrder k) pay)
    (hpw : GrantsPW fun l => (opPlacement r X J s₀ lam hk).hold c l ++ pay l) :
    DenseGrantsFrag2 K inp.j inp.G inp.reader blk
      fun l => (opPlacement r X J s₀ lam hk).hold c l ++ pay l := by
  have heq : (fun l => (opPlacement r X J s₀ lam hk).hold c l ++ pay l) = fun l =>
      (famPl r.v2.lay X.dst J l ++ (X.recut l ++
        ((opRest r.v2.lay X.dst J s₀ l ++ X.Xe l) ++ owned r X J s₀ c l))) ++ pay l := by
    funext l; rw [opHold_eq]
  rw [heq] at hpw ⊢
  refine frag2_gen hinp hdense hB hc hr X.dst hX.ctx J _ ?_ hk hpay hpw
  have hO := sum_opRest_le r.v2.lay X.dst J s₀
  have hW := sum_owned_le r X J s₀ c
  have hdep := hr.v2.depT_len
  have hprom := card_promTitles_le hr.v2.stock_valid
  have hnf := nf_le_m hr.v2.stock_valid
  have hm := hr.v2.P_m
  have hXe := hX.Xe_le
  have hJ := hX.J_le
  have hsum : ∑ l, ((opRest r.v2.lay X.dst J s₀ l ++ X.Xe l) ++ owned r X J s₀ c l).length =
      ∑ l, (opRest r.v2.lay X.dst J s₀ l).length + ∑ l, (X.Xe l).length +
        ∑ l, (owned r X J s₀ c l).length := by
    simp only [List.length_append, Finset.sum_add_distrib]
  rw [hsum]
  rw [hm] at hdep hprom hnf
  omega

/-- **The saved grants satisfy the extended invariant.** -/
theorem frag2_opSaved (hinp : inp.Valid j₀ V) (hdense : inp.j ≤ GlobalComplexity.levelsH K)
    (hB : (Finset.univ.image blk).card ≤ Bmax K) (hc : ContigBlk (blk ∘ (stockOrder k).symm))
    (hr : r.Valid j₀ V inp) (hX : X.Valid C_w j₀ V inp blk r J s₀) (hk : 1 ≤ k)
    (hpw : GrantsPW X.acct.grants) :
    DenseGrantsFrag2 K inp.j inp.G inp.reader blk X.acct.grants := by
  have e1 : X.acct.grants = fun l =>
      (placedL (flipLay r.v2.lay fun _ => false) X.dst l ++ (X.recut l ++ X.Xe l)) ++ [] := by
    rw [hX.acct_grants, flipLay_false]; simp
  rw [e1] at hpw ⊢
  exact frag2_exit hinp hdense hB hc hr X.dst hX.ctx (by have := hX.Xe_le; omega) _ hk
    (payFam_nil hk) hpw

/-- **The holdings of every candidate are cheap to read**: at most `21002 A_{j-1}` readings. -/
theorem readCost_opHold_le (hinp : inp.Valid j₀ V) (hdense : inp.j ≤ GlobalComplexity.levelsH K)
    (hB : (Finset.univ.image blk).card ≤ Bmax K) (hc : ContigBlk (blk ∘ (stockOrder k).symm))
    (hr : r.Valid j₀ V inp) (hX : X.Valid C_w j₀ V inp blk r J s₀) {lam : ℝ} (hk : 0 < k)
    (c : Fin k) :
    (readCost inp ((opPlacement r X J s₀ lam hk).hold c) : ℝ) ≤
      21002 * GlobalComplexity.budgetA K (inp.j - 1) := by
  have hP := opPlacement_valid hX lam hk
  have hpw : GrantsPW fun l => (opPlacement r X J s₀ lam hk).hold c l ++ [] :=
    grantsPW_append_nil (GrantsPW.ofSetCover (OracleDenseAuditG3.SetCover.ofSlotCover (hP.cover c)))
  have hfrag := frag2_opHold hinp hdense hB hc hr hX hk c (payFam_nil hk) hpw
  have h := sum_titleReaders_le_of_frag2 hinp hfrag
  have e1 : readCost inp ((opPlacement r X J s₀ lam hk).hold c) =
      ∑ l, ((opPlacement r X J s₀ lam hk).hold c l ++ []).length * (titleReaders inp l).card := by
    unfold readCost titleReaders; simp
  rw [e1]
  have : (Dcoef + 10002) * GlobalComplexity.budgetA K (inp.j - 1) =
      21002 * GlobalComplexity.budgetA K (inp.j - 1) := by unfold Dcoef; ring
  linarith

/-- **The queries of the exit** fit `(5/64)` of the level budget for `C_w ≥ C_w_fine_prelim`. -/
theorem costNarrow_op_le (hCw : C_w_fine_prelim ≤ C_w) (hinp : inp.Valid j₀ V)
    (hdense : inp.j ≤ GlobalComplexity.levelsH K)
    (hB : (Finset.univ.image blk).card ≤ Bmax K) (hc : ContigBlk (blk ∘ (stockOrder k).symm))
    (hr : r.Valid j₀ V inp) (hX : X.Valid C_w j₀ V inp blk r J s₀) {lam : ℝ} (hk : 0 < k) :
    (costNarrow inp (opPlacement r X J s₀ lam hk) : ℝ) ≤
      (5 / 64 : ℝ) * levelWorkBudget C_w K inp.j := by
  classical
  set P := opPlacement r X J s₀ lam hk
  set A := GlobalComplexity.budgetA K (inp.j - 1) with hAdef
  have hA1 := OracleDenseF1Complete.one_le_A hinp
  have hkA := OracleDenseF1Complete.k_le_A hinp
  have hact := OracleDenseF1Complete.active_le_A hinp
  have h0 := readCost_opHold_le hinp hdense hB hc hr hX (lam := lam) hk P.c₀
  obtain ⟨c, -, hcmax⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin k))
    ⟨⟨0, hk⟩, Finset.mem_univ _⟩ fun c => readCost inp (P.hold c)
  have hmax : (P.maxRead inp : ℝ) ≤ 21002 * A := by
    unfold Placement.maxRead
    rw [hcmax]
    exact readCost_opHold_le hinp hdense hB hc hr hX (lam := lam) hk c
  have hpool : P.pool.length = 1 := rfl
  have hoth : P.others.length = 0 := rfl
  have hcost : costNarrow inp P = readCost inp (P.hold P.c₀) +
      (1 * k + (1 + (2 * k + (P.maxRead inp + (P.payQ inp + 2 * (0 + 2)))))) := by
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

/-- **The one-piece exit.** Every verified outcome has the guarantee of the audit: it is verified,
its grants satisfy the extended invariant at level `j`, and its account holds at most
`divSlotCap K j` slots. The exit asks at most `(5/64) levelWorkBudget C_w K j` queries for
`C_w ≥ C_w_fine_prelim`, and it returns a verified outcome whenever the placement pays. -/
theorem runOnePieceExit_spec (hCw : C_w_fine_prelim ≤ C_w) (hinp : inp.Valid j₀ V)
    (hdense : inp.j ≤ GlobalComplexity.levelsH K)
    (hB : (Finset.univ.image blk).card ≤ Bmax K) (hc : ContigBlk (blk ∘ (stockOrder k).symm))
    (hr : r.Valid j₀ V inp) (hX : X.Valid C_w j₀ V inp blk r J s₀) (lam : ℝ) :
    SpecDep V (fun o q => (q : ℝ) ≤ (5 / 64 : ℝ) * levelWorkBudget C_w K inp.j ∧
        (∀ out, o = .done out → AuditPost C_w V inp blk out) ∧
        ∀ (hk : 0 < k) (hM : inp.G.perfectMatchings.Nonempty),
          (opPlacement r X J s₀ lam hk).Pays V inp hM → ∃ out, o = .done out)
      (runOnePieceExit inp r X J s₀ lam) := by
  classical
  have hk : 0 < k := by have := hinp.two_le_k; omega
  have hCw0 : 0 ≤ C_w := le_trans (le_of_lt C_w_fine_prelim_pos) hCw
  unfold runOnePieceExit
  rw [dite_eq_left hk]
  have hP := opPlacement_valid hX lam hk
  refine (SpecDep.of_spec (runPlacementOrd_spec C_w hCw0 hinp hdense hP rfl
    (stockOrder k).symm)).mono fun o q ⟨⟨hsem, hpays, hshape, hElen⟩, hq⟩ => ⟨?_, ?_, ?_⟩
  · exact le_trans (by exact_mod_cast hq) (costNarrow_op_le hCw hinp hdense hB hc hr hX hk)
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
          exact frag2_opHold hinp hdense hB hc hr hX hk c hpay hpwg
      | earlyDivision acct kind =>
          show DenseGrantsFrag2 K inp.j inp.G inp.reader blk acct.grants
          have hpwg : GrantsPW acct.grants := hpwO
          rcases hsh with ⟨pay, hpay, hg⟩ | hg
          · rw [hg] at hpwg ⊢
            exact frag2_opHold hinp hdense hB hc hr hX hk c hpay hpwg
          · rw [hg] at hpwg ⊢
            exact frag2_opSaved hinp hdense hB hc hr hX hk hpwg
      | discrepancy D i₁ i₂ => exact hsh.elim
    · have h1 := hElen _ rfl acct' kind h
      have h2 : max 1 (3 * X.acct.E.length) ≤ 100 := max_le (by norm_num) (by
        have := hX.acct_E_len; show 3 * X.acct.E.length ≤ 100; omega)
      exact (h1.trans h2).trans (OracleDenseF1Complete.hundred_le_divSlotCap K inp.j)
  · intro hk' hM hpay
    exact hpays hM hpay

end OnePieceSpec

/-! ## Part 8: When the one-piece exit pays

`OracleDenseProp334.onePiece_pays` asks every row to value each backup `D_h` within `e_D` pool
units of `Q`. Its proof uses this bound only at the readers of the two columns that a candidate
changes, the head `h` and `h₀`. Our backups are the first home backups of the heads, and the stock
bounds a home backup only in the readers of its title and of the depot (`hHomeBackupBound`). So we
restate the proposition with the bound at those readers (`onePiece_pays_rd`; the proof is that of
`onePiece_pays`). With `h₀` the depot, the fine stock supplies the bound at `6 η` reserve units
(`home_near_Q`). The regime of Section E.3 supplies the neutral and protected readers, and
Section F.5 supplies the gain `g₀` at one reader, the scale of `e_in` in pool units, the shortfall of
the saved table and the bound on the gains (`OPBank`). Then the exit pays (`opPays`) and returns a
verified outcome with the guarantee of the audit (`runOnePieceExit_done`). -/

section OnePiecePays

open LeanCubic.UpperBound.OracleDenseProp334
open LeanCubic.UpperBound.OracleDenseAuditF5 (ypow)

variable {n K k : ℕ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {j₀ : ℕ}

/-- **Proposition 3.3.5 makes the one-piece placement pay, with the backup bound at the readers of
the changed columns.** The hypotheses are those of `OracleDenseProp334.onePiece_pays`, except that
`hDQ` is required only at the readers of the head `h` and of `h₀`. -/
theorem onePiece_pays_rd (hinp : inp.Valid j₀ V) (hk : 0 < k) {acct : EnclosedAccount k}
    {run : CakeSlot} {others : List CakeSlot} {O : OnePiece k} {lam : ℝ}
    (hP : (onePiecePlacement hk acct run others O lam).Valid V inp)
    (hM : inp.G.perfectMatchings.Nonempty)
    (hrun : ypow k 40 * inp.mval V inp.r_ref (TK.slotListSet (run :: others)) ≤
      inp.mval V inp.r_ref run.toSet)
    {C_star : ℝ} {d : ℕ} (hC_star : 1 ≤ C_star) (hscale : ScaleConditions C_star K d)
    {r : Fin k} (hJ : O.J ⊆ inp.G.neighbors r) (hJcard : 10 * d ≤ O.J.card)
    {g₀ e : ℝ} (hg₀ : 0 < g₀) (he : 0 ≤ e) (he_le : e ≤ g₀ / 1000)
    (hlam : lam = g₀ / (10000 * (k : ℝ)))
    (hmax : ∃ j ∈ O.J, ∃ i ∈ inp.G.readers j, g₀ ≤ |opZ V inp (run :: others) O i|)
    (hneutral : ∀ j ∈ O.J, ((d : ℝ) / 2) ≤
      (((inp.G.readers j).filter fun i => |opZ V inp (run :: others) O i| ≤ e).card : ℝ))
    (hprotected : ∀ j ∈ O.J, ∀ i ∈ inp.G.readers j,
      |opZ V inp (run :: others) O i| ≤ e ∨ inp.G.IsProtectedIncidence d i j)
    (hbridge : Bridge335 inp d)
    {e_D : ℝ} (he_D : 0 ≤ e_D)
    (hDQ : ∀ h ∈ O.J, h ≠ O.h₀ → ∀ a, (a ∈ inp.G.readers h ∨ a ∈ inp.G.readers O.h₀) →
      |inp.mval V a (TK.slotListSet (O.D h)) -
      inp.mval V a O.Qc.toSet| ≤ e_D * inp.mval V a (TK.slotListSet (run :: others)))
    (hlamfl : (k : ℝ) * ypow k 2000 ≤ lam - 2 * k * e_D)
    {M₀ : Fin k ≃ Fin k} (hM₀ : inp.G.IsPerfectMatching M₀) {t₀ zmax : ℝ}
    (ht₀ : ∀ a, inp.G.rowShortfall (opBase V inp (run :: others) O) M₀ a ≤ t₀)
    (hz : ∀ a, |opZ V inp (run :: others) O a| ≤ zmax) (ht0 : 0 ≤ t₀)
    (haff : 8 * (k : ℝ) ^ 2 * (t₀ + 2 * zmax + 2 * e_D) ≤ 1) :
    (onePiecePlacement hk acct run others O lam).Pays V inp hM := by
  classical
  set P := onePiecePlacement hk acct run others O lam with hPdef
  set z := opZ V inp (run :: others) O with hz_def
  set T₀ := opBase V inp (run :: others) O with hT₀
  have hbank : ∀ a, 0 < inp.mval V a (TK.slotListSet (run :: others)) := hP.bank_pos
  have hk1 : 1 ≤ k := hk
  have hlam_pos : 0 < lam := by rw [hlam]; positivity
  have hzmax : 0 ≤ zmax := le_trans (abs_nonneg _) (hz ⟨0, hk⟩)
  have hmodel : ∀ h, P.model V inp h = fun a t => T₀ a t + O.shift z h a t := fun h =>
    onePiece_model hk acct run others O lam h
  -- the selection, by Proposition 3.3.5 with zero model error
  have hsel : ∃ c, ModelOK inp hM (P.model V inp c) (P.thr c) := by
    set A : Fin k → Fin k → ℝ := fun a t => T₀ a t - (if t = O.h₀ then z a else 0) with hA
    have herr : ∀ j ∈ O.J, ∀ Q ∈ inp.G.perfectMatchings,
        |BipOpenGraph.matchingScore (P.model V inp j) Q -
          (BipOpenGraph.matchingScore A Q + z (Q.symm j) + (0 : ℝ))| ≤ 0 := by
      intro j hj Q _
      have hsh : P.model V inp j = fun a t => T₀ a t + exShift z (some (j, O.h₀)) a t := by
        rw [hmodel]; funext a t; simp [OnePiece.shift, exShift, hj]
      have hA' : BipOpenGraph.matchingScore A Q =
          BipOpenGraph.matchingScore T₀ Q - z (Q.symm O.h₀) := by
        unfold BipOpenGraph.matchingScore
        rw [hA]
        simp only [Finset.sum_sub_distrib, sum_ite_symm]
      rw [hsh, matchingScore_exShift, hA']
      have h0 : BipOpenGraph.matchingScore T₀ Q + z (Q.symm j) - z (Q.symm O.h₀) -
          (BipOpenGraph.matchingScore T₀ Q - z (Q.symm O.h₀) + z (Q.symm j) + 0) = 0 := by ring
      rw [h0, abs_zero]
    have h335 := BipOpenGraph.proposition_3_3_5 inp.G hinp.elementary hC_star hscale
      (Fintype.card_fin k) (Fintype.card_fin k) hk1 hinp.k_le hM r O.J hJ hJcard A z
      (fun _ => 0) (fun j => BipOpenGraph.matchingScore (P.model V inp j)) hg₀ he he_le le_rfl
      (by positivity) herr hmax hneutral hprotected
    dsimp only at h335
    rw [← hlam] at h335
    have hd : 1000 ≤ d := hscale.2.1
    obtain ⟨h, -, halt⟩ := h335
    refine ⟨h, ?_⟩
    have hthr : P.thr h = lam := rfl
    rw [hthr]
    rcases halt with h1 | h1 | h1 | h1
    · exact modelOK_of_split hinp hM h1
    · have hne : (keptGraph inp hM (P.model V inp h) lam).edges ≠ inp.G.edges := by
        obtain ⟨i, j, hprot, hnot⟩ := h1
        intro he
        exact hnot (show (i, j) ∈ (keptGraph inp hM (P.model V inp h) lam).edges by
          rw [he]; exact hprot.1)
      exact modelOK_of_event hM hne (hbridge _ (keptGraph_sub hM _ _) hne (Or.inl h1))
    · have hne : (keptGraph inp hM (P.model V inp h) lam).edges ≠ inp.G.edges := by
        intro he
        have h2 : d / 100 ≤ inp.G.edges.card - (keptGraph inp hM (P.model V inp h) lam).edges.card :=
          h1
        rw [he, Nat.sub_self] at h2
        have : 1 ≤ d / 100 := (Nat.one_le_div_iff (by norm_num)).mpr (by omega)
        omega
      exact modelOK_of_event hM hne (hbridge _ (keptGraph_sub hM _ _) hne (Or.inr h1))
    · exact modelOK_of_cert hinp hM hlam_pos h1
  -- each actual table is within `ε h` of its model
  set ε : Fin k → ℝ := fun h => if h ∈ O.J ∧ h ≠ O.h₀ then e_D else 0 with hε
  have hε0 : ∀ h, 0 ≤ ε h := by intro h; simp only [hε]; split_ifs <;> linarith
  have hεle : ∀ h, ε h ≤ e_D := by intro h; simp only [hε]; split_ifs <;> linarith
  refine pays_of_close hinp hM hrun hsel ε (fun _ => t₀ + 2 * zmax) ?_ ?_ ?_ ?_ ?_
  · intro h a l hal
    have hhold0 : P.hold O.h₀ = OracleLastStep2.ownedHold O.base O.piece (O.own O.h₀) := rfl
    have hg : ∀ h', gTable V inp (P.hold h') a l =
        inp.A_mod a l + (V (inp.reader a)).val (TK.slotListSet (P.hold h' l)) := by
      intro h'; unfold gTable; rw [ite_eq_left hal]; rfl
    by_cases hmv : h ∈ O.J ∧ h ≠ O.h₀
    · have hεc : ε h = e_D := by simp only [hε]; rw [ite_eq_left hmv]
      rw [hεc, hmodel]
      set B := (V (inp.reader a)).val (TK.slotListSet (run :: others)) with hBdef
      set A := inp.A_mod a l with hAdef
      set v₀ := (V (inp.reader a)).val (TK.slotListSet
        (OracleLastStep2.ownedHold O.base O.piece (O.own O.h₀) l)) with hv₀
      set v₁ := (V (inp.reader a)).val (TK.slotListSet
        (OracleLastStep2.ownedHold O.base O.piece (O.own h) l)) with hv₁
      set p := (V (inp.reader a)).val O.Pc.toSet with hp
      set q := (V (inp.reader a)).val O.Qc.toSet with hq
      set dh := (V (inp.reader a)).val (TK.slotListSet (O.D h)) with hdh
      set s : ℝ := (if h = l then 1 else 0) - (if O.h₀ = l then 1 else 0) with hs
      have hB : 0 < B := hbank a
      have hdiff : v₁ - v₀ = (p - dh) * s := O.val_diff hP.pieces (V (inp.reader a)) hmv.1 hmv.2 l
      have hs1 : |s| ≤ 1 := by
        rw [hs]
        by_cases h1 : h = l <;> by_cases h2 : O.h₀ = l
        · exact absurd (h1.trans h2.symm) hmv.2
        all_goals simp [h1, h2]
      have hsh' : O.shift z h a l = s * z a := by
        unfold OnePiece.shift
        rw [ite_eq_left hmv.1, hs]
        by_cases h1 : h = l <;> by_cases h2 : O.h₀ = l
        · exact absurd (h1.trans h2.symm) hmv.2
        · have h1' : l = h := h1.symm
          have h2' : ¬ l = O.h₀ := fun e => h2 e.symm
          rw [ite_eq_left h1', ite_eq_right h2', ite_eq_left h1, ite_eq_right h2]; ring
        · have h1' : ¬ l = h := fun e => h1 e.symm
          have h2' : l = O.h₀ := h2.symm
          rw [ite_eq_right h1', ite_eq_left h2', ite_eq_right h1, ite_eq_left h2]; ring
        · have h1' : ¬ l = h := fun e => h1 e.symm
          have h2' : ¬ l = O.h₀ := fun e => h2 e.symm
          rw [ite_eq_right h1', ite_eq_right h2', ite_eq_right h1, ite_eq_right h2]; ring
      have hg1 : gTable V inp (P.hold h) a l = A + v₁ := by
        unfold gTable; rw [ite_eq_left hal]; rfl
      have hT : T₀ a l = (A + v₀) / B := by
        rw [hT₀]; unfold opBase gTable; rw [ite_eq_left hal]; rfl
      have hzv : z a = (p - q) / B := rfl
      show |T₀ a l + O.shift z h a l - gTable V inp (P.hold h) a l / B| ≤ e_D
      rw [hT, hsh', hzv, hg1]
      have hX : (A + v₀) / B + s * ((p - q) / B) - (A + v₁) / B = s * ((dh - q) / B) := by
        have : v₁ = v₀ + (p - dh) * s := by linarith
        rw [this]; field_simp; ring
      rw [hX, abs_mul, abs_div, abs_of_pos hB]
      by_cases hl : h = l ∨ O.h₀ = l
      · have ha : a ∈ inp.G.readers h ∨ a ∈ inp.G.readers O.h₀ := by
          rcases hl with hl | hl
          · left; rw [BipOpenGraph.mem_readers, hl]; exact hal
          · right; rw [BipOpenGraph.mem_readers, hl]; exact hal
        have hQ : |dh - q| ≤ e_D * B := hDQ h hmv.1 hmv.2 a ha
        have hQ' : |dh - q| / B ≤ e_D := by rw [div_le_iff₀ hB]; exact hQ
        have hnn : 0 ≤ |dh - q| / B := by positivity
        calc |s| * (|dh - q| / B) ≤ 1 * (|dh - q| / B) := mul_le_mul_of_nonneg_right hs1 hnn
          _ ≤ e_D := by rw [one_mul]; exact hQ'
      · push Not at hl
        have hs0 : s = 0 := by rw [hs, ite_eq_right hl.1, ite_eq_right hl.2, sub_zero]
        rw [hs0, abs_zero, zero_mul]
        exact he_D
    · have hεc : ε h = 0 := by simp only [hε]; rw [ite_eq_right hmv]
      have hhold : P.hold h = P.hold O.h₀ := by
        show OracleLastStep2.ownedHold O.base O.piece (O.own h) = _
        rw [O.own_stay hmv]; rfl
      have hsh : O.shift z h a l = 0 := by
        unfold OnePiece.shift
        by_cases hJh : h ∈ O.J
        · rw [ite_eq_left hJh]
          have hh : h = O.h₀ := by by_contra hh; exact hmv ⟨hJh, hh⟩
          rw [hh, sub_self]
        · rw [ite_eq_right hJh]
      rw [hεc, hmodel]
      show |T₀ a l + O.shift z h a l -
        gTable V inp (P.hold h) a l / inp.mval V a (TK.slotListSet (run :: others))| ≤ 0
      rw [hsh, add_zero, hhold, hT₀, opBase, ← hhold0, sub_self, abs_zero]
  · intro h
    show (k : ℝ) * ypow k 2000 ≤ lam - 2 * k * ε h
    have := hεle h
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    nlinarith
  · intro h
    refine ⟨M₀, hM₀, fun a => ?_⟩
    have hcl : ∀ a l, (a, l) ∈ inp.G.edges → |T₀ a l - P.model V inp h a l| ≤ zmax := by
      intro a l _
      rw [hmodel]
      simp only [sub_add_cancel_left, abs_neg]
      exact (O.abs_shift_le z h a l).trans (hz a)
    have := rowShortfall_le_of_close hcl hM₀ a
    linarith [ht₀ a]
  · intro h
    have := hε0 h
    linarith
  · intro h
    have h1 := hεle h
    have hk2 : (0 : ℝ) ≤ 8 * (k : ℝ) ^ 2 := by positivity
    have : 8 * (k : ℝ) ^ 2 * (t₀ + 2 * zmax + 2 * ε h) ≤
        8 * (k : ℝ) ^ 2 * (t₀ + 2 * zmax + 2 * e_D) :=
      mul_le_mul_of_nonneg_left (by linarith) hk2
    linarith



/-- **The one-piece placement pays at a root entrance**, with the backup bound at the readers of
the changed columns, and no bridge: `OracleDensePlacements.bridge335_root` charges the structural
alternatives. -/
theorem onePiece_pays_root_rd (hinp : inp.Valid j₀ V) (hdense : inp.j ≤ GlobalComplexity.levelsH K)
    (hroot : (inp.G.numEdges : ℝ) ≤ 500 * GlobalComplexity.budgetA K (inp.j - 1))
    (hk : 0 < k) {acct : EnclosedAccount k}
    {run : CakeSlot} {others : List CakeSlot} {O : OnePiece k} {lam : ℝ}
    (hP : (onePiecePlacement hk acct run others O lam).Valid V inp)
    (hM : inp.G.perfectMatchings.Nonempty)
    (hrun : ypow k 40 * inp.mval V inp.r_ref (TK.slotListSet (run :: others)) ≤
      inp.mval V inp.r_ref run.toSet)
    (hscale : ScaleConditions TK.C_star_trial K (GlobalComplexity.cutoffD K inp.j))
    {r : Fin k} (hJ : O.J ⊆ inp.G.neighbors r)
    (hJcard : 10 * GlobalComplexity.cutoffD K inp.j ≤ O.J.card)
    {g₀ e : ℝ} (hg₀ : 0 < g₀) (he : 0 ≤ e) (he_le : e ≤ g₀ / 1000)
    (hlam : lam = g₀ / (10000 * (k : ℝ)))
    (hmax : ∃ j ∈ O.J, ∃ i ∈ inp.G.readers j, g₀ ≤ |opZ V inp (run :: others) O i|)
    (hneutral : ∀ j ∈ O.J, (((GlobalComplexity.cutoffD K inp.j : ℕ) : ℝ) / 2) ≤
      (((inp.G.readers j).filter fun i => |opZ V inp (run :: others) O i| ≤ e).card : ℝ))
    (hprotected : ∀ j ∈ O.J, ∀ i ∈ inp.G.readers j,
      |opZ V inp (run :: others) O i| ≤ e ∨
        inp.G.IsProtectedIncidence (GlobalComplexity.cutoffD K inp.j) i j)
    {e_D : ℝ} (he_D : 0 ≤ e_D)
    (hDQ : ∀ h ∈ O.J, h ≠ O.h₀ → ∀ a, (a ∈ inp.G.readers h ∨ a ∈ inp.G.readers O.h₀) →
      |inp.mval V a (TK.slotListSet (O.D h)) - inp.mval V a O.Qc.toSet| ≤
        e_D * inp.mval V a (TK.slotListSet (run :: others)))
    (hlamfl : (k : ℝ) * ypow k 2000 ≤ lam - 2 * k * e_D)
    {M₀ : Fin k ≃ Fin k} (hM₀ : inp.G.IsPerfectMatching M₀) {t₀ zmax : ℝ}
    (ht₀ : ∀ a, inp.G.rowShortfall (opBase V inp (run :: others) O) M₀ a ≤ t₀)
    (hz : ∀ a, |opZ V inp (run :: others) O a| ≤ zmax) (ht0 : 0 ≤ t₀)
    (haff : 8 * (k : ℝ) ^ 2 * (t₀ + 2 * zmax + 2 * e_D) ≤ 1) :
    (onePiecePlacement hk acct run others O lam).Pays V inp hM := by
  have hC : (1 : ℝ) ≤ TK.C_star_trial := by unfold TK.C_star_trial; norm_num
  exact onePiece_pays_rd hinp hk hP hM hrun hC hscale hJ hJcard hg₀ he he_le hlam hmax hneutral
    hprotected (OracleDensePlacements.bridge335_root hinp hdense hroot (by
      have := hscale.2.1; omega)) he_D hDQ hlamfl hM₀ ht₀ hz ht0 haff

end OnePiecePays

section OnePieceBank

open OracleDenseC2Prelim
open LeanCubic.UpperBound.OracleDenseProp334
open LeanCubic.UpperBound.OracleDenseF1Complete (AuditPost)
open LeanCubic.UpperBound.OracleDenseAuditF5 (ypow)

variable {n K k : ℕ} {C_w : ℝ} {j₀ : ℕ} {V : Fin n → CakeValuation}
  {inp : EnclosedLevelInput n K k} {r : FinePrelimReady n K k}

/-- **A home backup is near `Q` in fine stock** (Sections C.2 and E.4): in the readers of its
title and of the depot, within `6 η c_a` of every near arm, with `c_a = v_a(C_0)`. -/
lemma home_near_Q (hinp : inp.Valid j₀ V) (hr : r.Valid j₀ V inp)
    (hfine : r.v2.lay.S.kind = .fine) (t : Fin k) (b : Fin 2) {a : Fin k}
    (ha : a ∈ inp.G.readers t ∨ a ∈ inp.G.readers (depot₀ inp))
    (s : Fin r.v2.lay.S.numForeground) :
    |inp.mval V a (r.v2.lay.S.homeBackup (t, b)).toSet -
        inp.mval V a (r.v2.lay.S.fgRight s).toSet| ≤ 6 * r.v2.P.η * resC r a := by
  have hS := hr.v2.stock_valid
  obtain ⟨-, hfg⟩ := hS.hFine hfine
  obtain ⟨h8, -⟩ := hS.hSpecialFromPublic
  set r₀ : Fin r.v2.lay.S.publicStockCount := ⟨0, by omega⟩
  have ha' : a ∈ r.v2.P.G.readers (t, b).1 ∪ r.v2.P.G.readers r.v2.P.d_dep := by
    rw [hr.v2.P_frame.1, hr.v2.P_frame.2.2]
    rcases ha with ha | ha
    · exact Finset.mem_union_left _ ha
    · exact Finset.mem_union_right _ ha
  have hh := (hS.hHomeBackupBound (t, b) a ha').2 r₀
  simp only [StockParams.e0, hfine] at hh
  obtain ⟨-, -, hpub⟩ := hfg s
  have hp := hpub r₀ a
  have hpos := sv_pos hinp hr.v2.sv_eq
  have hW := hinp.mval_pos a
  rw [c2Bank_normVal hr.v2.sv_eq hpos, c2Bank_normVal hr.v2.sv_eq hpos, bVal_eq_r hinp hr.v2,
    ← sub_div, abs_div, abs_of_pos hW] at hh hp
  have hh' := (div_le_iff₀ hW).mp hh
  have hp' := (div_le_iff₀ hW).mp hp
  have e1 : 5 * r.v2.P.η * (inp.mval V a r.v2.lay.S.C0.toSet / inp.mval V a inp.W_slot.toSet) *
      inp.mval V a inp.W_slot.toSet = 5 * r.v2.P.η * inp.mval V a r.v2.lay.S.C0.toSet := by
    field_simp
  have e2 : r.v2.P.η * (inp.mval V a r.v2.lay.S.C0.toSet / inp.mval V a inp.W_slot.toSet) *
      inp.mval V a inp.W_slot.toSet = r.v2.P.η * inp.mval V a r.v2.lay.S.C0.toSet := by
    field_simp
  rw [resC_eq hinp hr]
  calc _ ≤ |inp.mval V a (r.v2.lay.S.homeBackup (t, b)).toSet -
          inp.mval V a (r.v2.lay.S.publicStock r₀).toSet| +
        |inp.mval V a (r.v2.lay.S.publicStock r₀).toSet -
          inp.mval V a (r.v2.lay.S.fgRight s).toSet| := abs_sub_le _ _ _
    _ ≤ 6 * r.v2.P.η * inp.mval V a r.v2.lay.S.C0.toSet := by linarith

/-- **What Section F.5 supplies for the one-piece placement** ("The bank required for the
one-piece placement"), in units of the paying slot `B = run`: a gain of at least `g₀` at a reader
of a head (equality at the attaining row), the scale `e_in c_i ≤ (g₀ / 1000) B_i` of the
nonpendant tolerance, the reserve inside the bank, the payment floor of the threshold
`λ = g₀ / (10⁴ k)` beyond the backup error `6 η`, and an affordable matching of the saved table. -/
structure OPBank (V : Fin n → CakeValuation) (inp : EnclosedLevelInput n K k)
    (r : FinePrelimReady n K k) (X : OPExitIn n K k) (J : Finset (Fin k))
    (s₀ : Fin r.v2.lay.S.numForeground) (e_in g₀ : ℝ) : Prop where
  g₀_pos : 0 < g₀
  gain : ∃ h ∈ J, ∃ i ∈ inp.G.readers h, g₀ ≤ |opZ V inp [X.run] (opOne r X J s₀) i|
  e_in_scale : ∀ i, e_in * resC r i ≤ g₀ / 1000 * inp.mval V i X.run.toSet
  C0_le : ∀ i, inp.mval V i r.v2.lay.S.C0.toSet ≤ inp.mval V i X.run.toSet
  floor : (k : ℝ) * ypow k 2000 ≤ g₀ / (10000 * (k : ℝ)) - 2 * k * (6 * r.v2.P.η)
  afford : ∃ (M₀ : Fin k ≃ Fin k) (t₀ zmax : ℝ), inp.G.IsPerfectMatching M₀ ∧
    (∀ a, inp.G.rowShortfall (opBase V inp [X.run] (opOne r X J s₀)) M₀ a ≤ t₀) ∧
    (∀ a, |opZ V inp [X.run] (opOne r X J s₀) a| ≤ zmax) ∧ 0 ≤ t₀ ∧
    8 * (k : ℝ) ^ 2 * (t₀ + 2 * zmax + 2 * (6 * r.v2.P.η)) ≤ 1

variable {β : Type*} [DecidableEq β] {blk : Fin k → β} {X : OPExitIn n K k}
  {J : Finset (Fin k)} {s₀ : Fin r.v2.lay.S.numForeground}

/-- The gain of the one-piece placement in pool units is the pair's difference over the bank. -/
lemma opZ_eq (hr : r.Valid j₀ V inp) (i : Fin k) :
    opZ V inp [X.run] (opOne r X J s₀) i = pairD r s₀ i / inp.mval V i X.run.toSet := by
  unfold opZ
  rw [pairD_eq hr, TK.slotListSet_singleton]
  rfl

/-- **The one-piece exit pays** at a root entrance (Proposition 3.3.5 and Section E.4). In the
one-piece regime of Section E.3, with the facts of Section F.5 on the bank (`OPBank`), the
placement that moves `P_{s₀}` from the depot to a head pays at threshold `g₀ / (10⁴ k)`. -/
theorem opPays (hinp : inp.Valid j₀ V) (hdense : inp.j ≤ GlobalComplexity.levelsH K)
    (hroot : (inp.G.numEdges : ℝ) ≤ 500 * GlobalComplexity.budgetA K (inp.j - 1))
    (hr : r.Valid j₀ V inp) (hfine : r.v2.lay.S.kind = .fine)
    (hX : X.Valid C_w j₀ V inp blk r J s₀)
    (hscale : ScaleConditions TK.C_star_trial K (GlobalComplexity.cutoffD K inp.j))
    {cand : Finset (Fin k)}
    (hcand : cand ⊆ inp.G.heavyNbrs (GlobalComplexity.cutoffD K inp.j) inp.r_ref)
    {e_in e_out : ℝ} (hreg : OnePieceRegime inp.G (GlobalComplexity.cutoffD K inp.j) cand
      (pairD r) (resC r) e_in e_out s₀ J)
    {g₀ : ℝ} (hb : OPBank V inp r X J s₀ e_in g₀) (hk : 0 < k)
    (hM : inp.G.perfectMatchings.Nonempty) :
    (opPlacement r X J s₀ (g₀ / (10000 * (k : ℝ))) hk).Pays V inp hM := by
  classical
  set d := GlobalComplexity.cutoffD K inp.j
  have hk1 : 1 ≤ k := hk
  have hP := opPlacement_valid hX (g₀ / (10000 * (k : ℝ))) hk
  have hg₀ := hb.g₀_pos
  have hJh : J ⊆ inp.G.heavyNbrs d inp.r_ref := hreg.sub.trans hcand
  have hbank : ∀ i, 0 < inp.mval V i X.run.toSet := fun i => by
    have := hP.bank_pos i
    unfold Placement.bankTrue at this
    rw [show (opPlacement r X J s₀ (g₀ / (10000 * (k : ℝ))) hk).pool = [X.run] from rfl,
      TK.slotListSet_singleton] at this
    exact this
  -- the nonpendant readers are neutral in pool units
  have hnp : ∀ h ∈ J, ∀ i ∈ inp.G.readers h, inp.G.heavyBuyerDeg d i ≠ 1 →
      |opZ V inp [X.run] (opOne r X J s₀) i| ≤ g₀ / 1000 := by
    intro h hh i hi hnp
    rw [opZ_eq hr, abs_div, abs_of_pos (hbank i), div_le_iff₀ (hbank i)]
    exact (hreg.small h hh i hi hnp).trans (hb.e_in_scale i)
  obtain ⟨hJn, hneutral, hprotected⟩ := OracleDensePlacements.onePiece_hyps hJh hreg.nonp hnp
  obtain ⟨M₀, t₀, zmax, hM₀, ht₀, hz, ht0, haff⟩ := hb.afford
  have hη : 0 ≤ r.v2.P.η := r.v2.P.hη_pos.le
  refine onePiece_pays_root_rd hinp hdense hroot hk hP hM ?_ hscale (r := inp.r_ref) hJn
    (by rw [show (opOne r X J s₀).J = J from rfl, hreg.card]) hg₀ (by positivity) le_rfl rfl
    hb.gain hneutral hprotected (e_D := 6 * r.v2.P.η) (by positivity) ?_ hb.floor hM₀ ht₀ hz ht0
    haff
  · rw [TK.slotListSet_singleton]
    have h0 : 0 ≤ inp.mval V inp.r_ref X.run.toSet := (V _).val_nonneg _
    have h1 := OracleDenseAuditF5.ypow_le_one hk1 40
    nlinarith
  · intro h hh hne a ha
    have hD : (opOne r X J s₀).D h = [atom r.v2.lay.S (.home h 0)] := by
      show (if h ∈ J then _ else _) = _
      rw [ite_eq_left (show h ∈ J from hh)]
    have hh₀ : (opOne r X J s₀).h₀ = depot₀ inp := hr.v2.lay_d
    rw [hh₀] at ha
    rw [hD, TK.slotListSet_singleton, TK.slotListSet_singleton]
    have hQ := home_near_Q hinp hr hfine h 0 ha s₀
    have hc := hb.C0_le a
    rw [← resC_eq hinp hr] at hc
    have hc0 := resC_nonneg hinp hr a
    calc _ = |inp.mval V a (r.v2.lay.S.homeBackup (h, 0)).toSet -
          inp.mval V a (r.v2.lay.S.fgRight s₀).toSet| := rfl
      _ ≤ 6 * r.v2.P.η * resC r a := hQ
      _ ≤ 6 * r.v2.P.η * inp.mval V a X.run.toSet :=
          mul_le_mul_of_nonneg_left hc (by positivity)

/-- **The one-piece exit returns a verified outcome with the guarantee of the audit**, within
`(5/64) levelWorkBudget C_w K j` queries, at a root entrance in the one-piece regime with the facts
of Section F.5 on the bank. -/
theorem runOnePieceExit_done (hCw : C_w_fine_prelim ≤ C_w) (hinp : inp.Valid j₀ V)
    (hdense : inp.j ≤ GlobalComplexity.levelsH K)
    (hroot : (inp.G.numEdges : ℝ) ≤ 500 * GlobalComplexity.budgetA K (inp.j - 1))
    (hB : (Finset.univ.image blk).card ≤ Bmax K) (hc : ContigBlk (blk ∘ (stockOrder k).symm))
    (hr : r.Valid j₀ V inp) (hfine : r.v2.lay.S.kind = .fine)
    (hX : X.Valid C_w j₀ V inp blk r J s₀)
    (hscale : ScaleConditions TK.C_star_trial K (GlobalComplexity.cutoffD K inp.j))
    {cand : Finset (Fin k)}
    (hcand : cand ⊆ inp.G.heavyNbrs (GlobalComplexity.cutoffD K inp.j) inp.r_ref)
    {e_in e_out : ℝ} (hreg : OnePieceRegime inp.G (GlobalComplexity.cutoffD K inp.j) cand
      (pairD r) (resC r) e_in e_out s₀ J)
    {g₀ : ℝ} (hb : OPBank V inp r X J s₀ e_in g₀) :
    SpecDep V (fun o q => (q : ℝ) ≤ (5 / 64 : ℝ) * levelWorkBudget C_w K inp.j ∧
        ∃ out, o = .done out ∧ AuditPost C_w V inp blk out)
      (runOnePieceExit inp r X J s₀ (g₀ / (10000 * (k : ℝ)))) := by
  have hk : 0 < k := by have := hinp.two_le_k; omega
  have hM := OracleDensePrelim.perfectMatchings_nonempty hinp
  refine (runOnePieceExit_spec hCw hinp hdense hB hc hr hX _).mono
    fun o q ⟨hq, hpost, hpay⟩ => ?_
  obtain ⟨out, hout⟩ := hpay hk hM (opPays hinp hdense hroot hr hfine hX hscale hcand hreg hb hk hM)
  exact ⟨hq, out, hout, hpost out hout⟩

end OnePieceBank

/-! ## Part 9: The one-piece branch

The branch first checks whether some demand misses the anchor (`OpBig`), which is a verified
discrepancy (`opPick_sem`). Otherwise every demand fits the anchor (`opAux_fit`), Section F.5 audits
the stopped trials with these demands, and at the small held tail with a funded auxiliary signal it
pays the one-piece placement (`runOnePieceExit`). At the unfunded calibrated exit the branch is out
of reach (`onePiece_unfunded_absurd`). -/

section OnePieceBranch

open LeanCubic.UpperBound.OracleDenseProp334
open LeanCubic.UpperBound.OracleDenseF1Complete (AuditPost)

variable {n K k : ℕ} {C_w : ℝ} {j₀ : ℕ} {V : Fin n → CakeValuation}
  {inp : EnclosedLevelInput n K k} {r : FinePrelimReady n K k}

open Classical in
/-- **The one-piece branch** at the funded small-tail exit: a large demand is a discrepancy,
otherwise we pay the one-piece placement at threshold `g₀ / (10⁴ k)`. -/
noncomputable def runOnePieceBranch (inp : EnclosedLevelInput n K k) (r : FinePrelimReady n K k)
    (X : OPExitIn n K k) (J : Finset (Fin k)) (s₀ : Fin r.v2.lay.S.numForeground) (g₀ : ℝ) :
    RWTree n (PlOutcome k) :=
  if h : OpBig inp r s₀ J then .pure (.done (opPick inp r s₀ h.choose))
  else runOnePieceExit inp r X J s₀ (g₀ / (10000 * (k : ℝ)))

variable {β : Type*} [DecidableEq β] {blk : Fin k → β} {X : OPExitIn n K k}
  {J : Finset (Fin k)} {s₀ : Fin r.v2.lay.S.numForeground}

/-- **Specification of the one-piece branch.** Every verified outcome has the guarantee of the
audit, the branch asks at most `(5/64) levelWorkBudget C_w K j` queries, and in the one-piece regime
with the facts of Section F.5 on the bank it always returns a verified outcome. -/
theorem runOnePieceBranch_spec (hCw : C_w_fine_prelim ≤ C_w) (hinp : inp.Valid j₀ V)
    (hdense : inp.j ≤ GlobalComplexity.levelsH K)
    (hroot : (inp.G.numEdges : ℝ) ≤ 500 * GlobalComplexity.budgetA K (inp.j - 1))
    (hB : (Finset.univ.image blk).card ≤ Bmax K) (hc : ContigBlk (blk ∘ (stockOrder k).symm))
    (hr : r.Valid j₀ V inp) (hfine : r.v2.lay.S.kind = .fine)
    (hX : X.Valid C_w j₀ V inp blk r J s₀)
    (hscale : ScaleConditions TK.C_star_trial K (GlobalComplexity.cutoffD K inp.j))
    {cand : Finset (Fin k)}
    (hcand : cand ⊆ inp.G.heavyNbrs (GlobalComplexity.cutoffD K inp.j) inp.r_ref)
    {e_in e_out : ℝ} (hreg : OnePieceRegime inp.G (GlobalComplexity.cutoffD K inp.j) cand
      (pairD r) (resC r) e_in e_out s₀ J) (g₀ : ℝ) :
    SpecDep V (fun o q => (q : ℝ) ≤ (5 / 64 : ℝ) * levelWorkBudget C_w K inp.j ∧
        (∀ out, o = .done out → AuditPost C_w V inp blk out) ∧
        (OPBank V inp r X J s₀ e_in g₀ → ∃ out, o = .done out))
      (runOnePieceBranch inp r X J s₀ g₀) := by
  classical
  unfold runOnePieceBranch
  split_ifs with hbig
  · refine .pure ⟨?_, fun out hout => ?_, fun _ => ⟨_, rfl⟩⟩
    · have : (0 : ℝ) ≤ levelWorkBudget C_w K inp.j := by
        rw [levelWorkBudget_eq_budgetA]
        have hA := OracleDenseF1Complete.one_le_A hinp
        have hCw0 : 0 ≤ C_w := le_trans (le_of_lt C_w_fine_prelim_pos) hCw
        positivity
      simp only [Nat.cast_zero]
      linarith
    · cases hout
      have hs := opPick_sem (C_w := C_w) hinp hr hbig.choose_spec
      obtain ⟨D, i₁, i₂, he⟩ := opPick_disc inp r s₀ hbig.choose
      rw [he] at hs ⊢
      exact OracleDenseFinePrelim.auditPost_disc blk hs
  · refine (runOnePieceExit_spec hCw hinp hdense hB hc hr hX _).mono
      fun o q ⟨hq, hpost, hpay⟩ => ⟨hq, hpost, fun hb => ?_⟩
    have hk : 0 < k := by have := hinp.two_le_k; omega
    exact hpay hk (OracleDensePrelim.perfectMatchings_nonempty hinp)
      (opPays hinp hdense hroot hr hfine hX hscale hcand hreg hb hk _)

end OnePieceBranch

/-! ## Part 10: The low-window test of a nonneutral cycle

In the cycle regime, Section F.4 compares the interval between the two face-debit marks of a
designated angle with the calibration prefix `Z`. If the reference buyer sees this interval at
less than `u_fee H_Z`, the slot and the witness `w` disagree, and the low-window check of
Section A.3 gives a signed pair `(X, Y)` on two intact parents, of equal reference value and
differing by at least `e c_w / 8` in row `w` (`lowWinD`, `lowWinD_spec`). We want to know what this
pair is worth. A pair whose normalized difference reaches `2 N^{-18000}` is a verified discrepancy
between `w` and the reference buyer (`signedPick_sem`). Otherwise it enters the anchor of
Section F.5 as a signed demand, and at the unfunded calibrated exit, where every demand is at most
`2 t c`, it cannot occur once `16 t < e` (`signed_unfunded_absurd`). -/

section LowWindow

open LeanCubic.UpperBound.OracleLastFineLayout (segSlot val_cake_slotSeg segSlot_val_cake segSlot_subset_slot
  cake_restrict_toSet)

variable {n K k : ℕ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {j₀ : ℕ}

/-- **The low-window test at a dense level** (Sections A.3 and F.4): the reference buyer and the
witness `w` read the unit chart, and the check compares the interval `I` with a dyadic window on
the prefix `Z`. It returns `I` and the trimmed window. -/
noncomputable def lowWinD (inp : EnclosedLevelInput n K k) (w : Fin k) (Z I : CakeSlot) (u : ℝ) :
    RWTree n (CakeSlot × CakeSlot) :=
  (RWTree.askEval (inp.reader inp.r_ref) 0 1).bind fun vμ =>
  (RWTree.askEval (inp.reader w) 0 1).bind fun vv =>
  (lowWindowCalibrationCheck Chart.cake (inp.reader inp.r_ref) (inp.reader w) [vμ] [vv]
      (OracleLastStep2c.slotSeg Z) (OracleLastStep2c.slotSeg I) u).map fun IJ => (I, segSlot IJ.2)

lemma cake_wvals (v : CakeValuation) :
    Chart.cake.segs.map (fun s => v.val (Set.Icc s.a s.b)) = [v.val (Set.Icc 0 1)] := by
  simp [Chart.cake, ChartSeg.fullCake]

/-- **The low-window test returns a signed pair** (Section A.3, low-window check). Let `I` lie in
a host `H` disjoint from the host of `Z`, with `ε c ≤ v_w(I)`, `v_r(I) ≤ u v_r(Z)` and
`v_w(Z) ≤ 5 c`. Within `2 ⌊log₂(1/u)⌋ + 11` queries the test returns `X = I` and `Y ⊆ Z`, disjoint,
of equal reference value, with `v_w(X) - v_w(Y) ≥ ε c / 8`. -/
theorem lowWinD_spec (w : Fin k) {Z Zhost I H : CakeSlot} {u ε c : ℝ}
    (hIH : I.toSet ⊆ H.toSet) (hHZ : Disjoint H.toSet Zhost.toSet) (hZ : Z.toSet ⊆ Zhost.toSet)
    (hc : 0 < c) (hZr : 0 < (V (inp.reader inp.r_ref)).val Z.toSet)
    (hZw : (V (inp.reader w)).val Z.toSet ≤ 5 * c)
    (hu0 : 0 < u) (hu1 : u ≤ 1) (huε : u ≤ ε / 40)
    (hvI : ε * c ≤ (V (inp.reader w)).val I.toSet)
    (hμI : (V (inp.reader inp.r_ref)).val I.toSet ≤
      u * (V (inp.reader inp.r_ref)).val Z.toSet) :
    RWTree.Spec V (fun XY : CakeSlot × CakeSlot => XY.1 = I ∧ XY.2.toSet ⊆ Z.toSet ∧
        Disjoint XY.1.toSet XY.2.toSet ∧
        (V (inp.reader inp.r_ref)).val XY.1.toSet = (V (inp.reader inp.r_ref)).val XY.2.toSet ∧
        ε * c / 8 ≤ (V (inp.reader w)).val XY.1.toSet - (V (inp.reader w)).val XY.2.toSet)
      (2 * lowWindowScale u + 11) (lowWinD inp w Z I u) := by
  unfold lowWinD
  have hW := Chart.cake_valid
  have hdisj : Disjoint (Chart.cake.restrict (OracleLastStep2c.slotSeg I)).toSet
      (Chart.cake.restrict (OracleLastStep2c.slotSeg Z)).toSet := by
    rw [cake_restrict_toSet (OracleLastStep2c.slotSeg_valid _),
      cake_restrict_toSet (OracleLastStep2c.slotSeg_valid _)]
    exact OracleLastStep2c.slotSeg_disjoint ((hHZ.mono_left hIH).mono_right hZ)
  rw [show 2 * lowWindowScale u + 11 = 1 + (1 + (2 * lowWindowScale u + 9)) by ring]
  refine (RWTree.Spec.askEval _ (le_refl 0) zero_le_one le_rfl).bind fun vμ hvμ => ?_
  refine (RWTree.Spec.askEval _ (le_refl 0) zero_le_one le_rfl).bind fun vv hvv => ?_
  have hchk := lowWindowCalibrationCheck_spec V Chart.cake hW (inp.reader inp.r_ref)
    (inp.reader w) [vμ] [vv] (OracleLastStep2c.slotSeg Z) (OracleLastStep2c.slotSeg I) c ε u
    (by rw [hvμ, cake_wvals]) (by rw [hvv, cake_wvals]) (OracleLastStep2c.slotSeg_valid _)
    (OracleLastStep2c.slotSeg_valid _) hdisj hc (by rw [val_cake_slotSeg]; exact hZr)
    (by rw [val_cake_slotSeg]; exact hZw) hu0 hu1 huε (by rw [val_cake_slotSeg]; exact hvI)
    (by rw [val_cake_slotSeg, val_cake_slotSeg]; exact hμI)
  refine hchk.map fun IJ hIJ => ?_
  obtain ⟨h1, -, hv2, -, -, -, hJ, -, hμ, -, hgap⟩ := hIJ
  have hY : (segSlot IJ.2).toSet ⊆ Z.toSet := segSlot_subset_slot hv2 hJ
  refine ⟨rfl, hY, (hHZ.mono_left hIH).mono_right (hY.trans hZ), ?_, ?_⟩
  · show (V (inp.reader inp.r_ref)).val I.toSet = _
    rw [segSlot_val_cake _ hv2, ← hμ, h1, val_cake_slotSeg]
  · show ε * c / 8 ≤ (V (inp.reader w)).val I.toSet - _
    rw [segSlot_val_cake _ hv2]
    rw [h1, val_cake_slotSeg] at hgap
    exact hgap

/-- The discrepancy of a signed pair `(X, Y)`: whichever arm separates row `w` from the reference
buyer more, from the readings `x_w, y_w, x_r, y_r` in units of the working slot. -/
noncomputable def signedPick (inp : EnclosedLevelInput n K k) (X Y : CakeSlot) (w : Fin k)
    (xw yw xr yr : ℝ) : EnclosedLevelOutcome k :=
  if |xw - xr| ≤ |yw - yr| then .discrepancy Y w inp.r_ref else .discrepancy X w inp.r_ref

/-- **A large signed pair is a verified discrepancy.** If `X` and `Y` lie in the working slot, the
reference buyer values them equally, and row `w` separates them by at least `2 N^{-18000}` in units
of the working slot, then the arm that separates `w` from the reference buyer more is a verified
discrepancy. -/
theorem signedPick_sem {C_w : ℝ} {X Y : CakeSlot} {w : Fin k}
    (hX : X.toSet ⊆ inp.W_slot.toSet) (hY : Y.toSet ⊆ inp.W_slot.toSet)
    (heq : inp.mval V inp.r_ref X.toSet = inp.mval V inp.r_ref Y.toSet)
    (hgap : 2 * OracleDensePrelim.δt k ≤ |inp.mval V w X.toSet / inp.mval V w inp.W_slot.toSet -
      inp.mval V w Y.toSet / inp.mval V w inp.W_slot.toSet|) :
    (signedPick inp X Y w (inp.mval V w X.toSet / inp.mval V w inp.W_slot.toSet)
      (inp.mval V w Y.toSet / inp.mval V w inp.W_slot.toSet)
      (inp.mval V inp.r_ref X.toSet / inp.mval V inp.r_ref inp.W_slot.toSet)
      (inp.mval V inp.r_ref Y.toSet / inp.mval V inp.r_ref inp.W_slot.toSet)).Sem C_w V inp := by
  set xw := inp.mval V w X.toSet / inp.mval V w inp.W_slot.toSet
  set yw := inp.mval V w Y.toSet / inp.mval V w inp.W_slot.toSet
  set xr := inp.mval V inp.r_ref X.toSet / inp.mval V inp.r_ref inp.W_slot.toSet
  set yr := inp.mval V inp.r_ref Y.toSet / inp.mval V inp.r_ref inp.W_slot.toSet
  have hxy : xr = yr := by simp only [xr, yr, heq]
  have htri : |xw - yw| ≤ |xw - xr| + |yw - yr| := by
    rw [hxy]
    have := abs_sub_le xw yr yw
    rw [abs_sub_comm yr yw] at this
    exact this
  unfold signedPick
  split_ifs with hle
  · refine ⟨hY, ?_⟩
    rw [disc_thr_eq]
    linarith
  · refine ⟨hX, ?_⟩
    rw [disc_thr_eq]
    push Not at hle
    linarith

/-- Every signed pick is a discrepancy. -/
lemma signedPick_disc (inp : EnclosedLevelInput n K k) (X Y : CakeSlot) (w : Fin k)
    (xw yw xr yr : ℝ) : ∃ D i₁ i₂, signedPick inp X Y w xw yw xr yr = .discrepancy D i₁ i₂ := by
  unfold signedPick
  split_ifs
  · exact ⟨_, _, _, rfl⟩
  · exact ⟨_, _, _, rfl⟩

/-- **A signed pair of the low window is funded at a calibrated exit.** At the exit that pays from
the reserve, the recorded discrepancy `D_w ≥ |v_w(X) - v_w(Y)|` of row `w` is at most `2 t c_w`.
A pair of the low window differs by at least `ε c_w / 8`, so this exit is out of reach once
`16 t < ε`. -/
theorem signed_unfunded_absurd {x y c ε t D : ℝ} (hc : 0 < c) (hgap : ε * c / 8 ≤ x - y)
    (hD : |x - y| ≤ D) (hcal : D ≤ 2 * t * c) (ht : 16 * t < ε) : False := by
  have h1 : x - y ≤ |x - y| := le_abs_self _
  have h2 : 16 * t * c < ε * c := mul_lt_mul_of_pos_right ht hc
  linarith

end LowWindow

/-! ## Part 11: The root dichotomy on the ready hand-off

We now put the pieces together on the hand-off of the preliminary stage. The reference buyer has
`12 d_j` candidate heads, each with at least `d_j / 2` nonpendant readers
(`BipOpenGraph.exists_candHeads`, `exists_rootHeads`). On the recorded arm readings, fewer than
`m / 4` pairs with a neutral back give either the angles of a large matching, which pack into at
least `c_ord d_j` cycles (`root_angles_cycles`), or the one-piece regime, whose `10 d_j` heads fit
the allowance of the exit (`onePiece_J_le`). In the cycle regime the calibrated exit of
`OracleDenseFinePrelim` pays as soon as some orientation's table loses every nominated edge and the
plans are certified, and then it returns a verified outcome with the guarantee of the audit
(`cycleExit_done`). -/

section RootDichotomy

open LeanCubic.UpperBound.OracleDenseProp334
open LeanCubic.UpperBound.OracleDenseF1Complete (AuditPost)

variable {n K k : ℕ} {C_w : ℝ} {j₀ : ℕ} {V : Fin n → CakeValuation}
  {inp : EnclosedLevelInput n K k} {r : FinePrelimReady n K k}

/-- **The candidate heads of the reference buyer** (Section E.2): if she has at least
`12 d + 2 K / d` heavy neighbors, then `12 d` of them have at least `d / 2` nonpendant readers
each. -/
theorem exists_rootHeads (hinp : inp.Valid j₀ V)
    (hdeg : 12 * GlobalComplexity.cutoffD K inp.j + 2 * K / GlobalComplexity.cutoffD K inp.j ≤
      inp.G.heavyBuyerDeg (GlobalComplexity.cutoffD K inp.j) inp.r_ref) :
    ∃ cand : Finset (Fin k), cand.card = 12 * GlobalComplexity.cutoffD K inp.j ∧
      cand ⊆ inp.G.heavyNbrs (GlobalComplexity.cutoffD K inp.j) inp.r_ref ∧
      ∀ h ∈ cand, GlobalComplexity.cutoffD K inp.j ≤
        2 * (inp.G.nonpendantReaders (GlobalComplexity.cutoffD K inp.j) h).card := by
  have hB : Fintype.card (Fin k) ≤ K := by rw [Fintype.card_fin]; exact hinp.k_le
  obtain ⟨cand, hcard, hsub, -, hall⟩ := inp.G.exists_candHeads hB inp.r_ref hdeg
  exact ⟨cand, hcard, hsub, fun h hh => (hall h hh).2.2.2.2.1⟩

/-- **The fine nonneutral dichotomy on the ready hand-off** (Section E.3). In fine stock, with
`12 d_j` candidate heads of the reference buyer and fewer than `m / 4` pairs with a neutral back
among them, the recorded arm differences give the angles of a large matching or the one-piece
regime. -/
theorem root_nonneutral_dichotomy (hinp : inp.Valid j₀ V) (hr : r.Valid j₀ V inp)
    (hfine : r.v2.lay.S.kind = .fine) {cand : Finset (Fin k)}
    (hcard : cand.card = 12 * GlobalComplexity.cutoffD K inp.j)
    (hheads : cand ⊆ inp.G.heavyNbrs (GlobalComplexity.cutoffD K inp.j) inp.r_ref)
    (hnonp : ∀ h ∈ cand, GlobalComplexity.cutoffD K inp.j ≤
      2 * (inp.G.nonpendantReaders (GlobalComplexity.cutoffD K inp.j) h).card)
    {e_in e_out : ℝ} (he_in : 0 ≤ e_in)
    (hfew : 4 * (inp.G.neutralBackPairs (pairD r) (resC r) e_out cand Finset.univ).card <
      r.v2.lay.S.numForeground) :
    (∃ q pairOf head wit, AngleRegime inp.G (GlobalComplexity.cutoffD K inp.j) inp.r_ref cand
        (pairD r) (resC r) e_in q pairOf head wit) ∨
      ∃ s₀ J, OnePieceRegime inp.G (GlobalComplexity.cutoffD K inp.j) cand (pairD r) (resC r)
        e_in e_out s₀ J :=
  nonneutral_regimes inp.G inp.r_ref cand (pairD r) (resC r) (cutoffD_le_nf hr hfine)
    (Fintype.card_fin _) hcard hheads hnonp (resC_nonneg hinp hr) he_in (pairD_ref hinp hr) hfew

/-- **The cycles of the angle regime** at a root entrance: at least `c_ord d_j` edge-disjoint
cycles in the heavy component of the reference buyer, each through its own designated angle. -/
theorem root_angles_cycles (hinp : inp.Valid j₀ V)
    (hscale : ScaleConditions TK.C_star_trial K (GlobalComplexity.cutoffD K inp.j))
    {cand : Finset (Fin k)} {e_in : ℝ} {q : ℕ} {pairOf : Fin q → Fin r.v2.lay.S.numForeground}
    {head wit : Fin q → Fin k}
    (hA : AngleRegime inp.G (GlobalComplexity.cutoffD K inp.j) inp.r_ref cand (pairD r) (resC r)
      e_in q pairOf head wit) :
    ∃ (c' : ℕ) (cyc : Fin c' →
        AltCycle (inp.G.compSubgraph (GlobalComplexity.cutoffD K inp.j) inp.r_ref))
      (which : Fin c' ↪ Fin q),
      TK.c_ord_trial * (GlobalComplexity.cutoffD K inp.j : ℝ) ≤ (c' : ℝ) ∧
      (∀ x : Fin c', ∃ h2 : 2 ≤ (cyc x).len,
        (cyc x).buyer ⟨0, by omega⟩ = inp.r_ref ∧
        (cyc x).title ⟨0, by omega⟩ = head (which x) ∧
        (cyc x).buyer ((cyc x).next ⟨0, by omega⟩) = wit (which x)) ∧
      Pairwise (fun x₁ x₂ : Fin c' => Disjoint (cyc x₁).edgeSet (cyc x₂).edgeSet) :=
  angles_cycles inp.G hscale hinp.k_le hA

/-- The heads of the one-piece regime fit the allowance of the exit: `|J| = 10 d_j ≤ 10 m_j`. -/
lemma onePiece_J_le {cand : Finset (Fin k)} {σ : Type*} {Δ : σ → Fin k → ℝ} {c : Fin k → ℝ}
    {e_in e_out : ℝ} {s₀ : σ} {J : Finset (Fin k)}
    (hreg : OnePieceRegime inp.G (GlobalComplexity.cutoffD K inp.j) cand Δ c e_in e_out s₀ J) :
    J.card ≤ 10 * GlobalComplexity.stockM K inp.j := by
  rw [hreg.card]
  exact Nat.mul_le_mul_left 10 (OracleEncBotFull.cutoffD_le_stockM K inp.j)

variable {β : Type*} [DecidableEq β] {blk : Fin k → β}

/-- **The calibrated exit of the cycle regime returns a verified outcome** with the guarantee of
the audit, within `(5/64) levelWorkBudget C_w K j` queries. It pays the orientation that
`OracleDenseFinePrelim.runCalibratedExit` selects. Here some orientation's table loses every
nominated edge of `c' ≥ c_ord d_j` edge-disjoint cycles, which is progress of the root entrance
(`modelOK_of_nominations`), and every orientation that predicts progress has a certified plan. -/
theorem cycleExit_done (hCw : C_w_fine_prelim ≤ C_w) (hinp : inp.Valid j₀ V)
    (hdense : inp.j ≤ GlobalComplexity.levelsH K)
    (hroot : (inp.G.numEdges : ℝ) ≤ 500 * GlobalComplexity.budgetA K (inp.j - 1))
    (hB : (Finset.univ.image blk).card ≤ Bmax K) (hc : ContigBlk (blk ∘ (stockOrder k).symm))
    (hr : r.Valid j₀ V inp) {X : CalExitIn n K k} (hX : X.Valid C_w j₀ V inp blk r)
    {d : ℕ} {rb : Fin k} {c' : ℕ} (cyc : Fin c' → AltCycle (inp.G.compSubgraph d rb))
    (hdisj : Pairwise (fun x₁ x₂ : Fin c' => Disjoint (cyc x₁).edgeSet (cyc x₂).edgeSet))
    (nom : Fin c' → Fin k × Fin k) (hnom : ∀ x, nom x ∈ (cyc x).edgeSet)
    (hcount : TK.c_ord_trial * (GlobalComplexity.cutoffD K inp.j : ℝ) ≤ (c' : ℝ))
    (hk : 0 < k)
    (hsel : ∃ e, ∀ x, nom x ∉ (keptGraph inp (OracleDensePrelim.perfectMatchings_nonempty hinp)
      (gTable V inp ((calPlacement inp r X hk).hold e)) X.thr).edges)
    (hplan : ∀ e, ModelOK inp (OracleDensePrelim.perfectMatchings_nonempty hinp)
        (gTable V inp ((calPlacement inp r X hk).hold e)) X.thr →
      ∃ pl : LPlan k, LCert inp ((calPlacement inp r X hk).bankTrue V inp) pl ∧
        pl.sc = gTable V inp ((calPlacement inp r X hk).hold e)) :
    SpecDep V (fun o q => (q : ℝ) ≤ (5 / 64 : ℝ) * levelWorkBudget C_w K inp.j ∧
        ∃ out, o = .done out ∧ AuditPost C_w V inp blk out)
      (runCalibratedExit inp r X) := by
  have hM := OracleDensePrelim.perfectMatchings_nonempty hinp
  have hP := calPlacement_valid hr hX hk
  obtain ⟨e, he⟩ := hsel
  have hpays := calPays_of hr hk hP hM
    ⟨e, modelOK_of_nominations hinp hdense hroot hM cyc hdisj nom hnom hcount he⟩ hplan
  refine (runCalibratedExit_spec hCw hinp hdense hB hc hr hX).mono
    fun o q ⟨hq, hpost, hdone⟩ => ?_
  obtain ⟨out, hout⟩ := hdone hk hM hpays
  exact ⟨hq, out, hout, hpost out hout⟩

end RootDichotomy

end LeanCubic.UpperBound.OracleDenseFineRootNonNeutral
