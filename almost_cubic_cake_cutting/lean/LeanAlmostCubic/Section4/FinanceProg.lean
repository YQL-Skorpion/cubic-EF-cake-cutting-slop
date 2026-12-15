import LeanAlmostCubic.ProgM
import LeanAlmostCubic.ProgLinearAlgebra
import LeanAlmostCubic.Section1.MatchingProg
import LeanAlmostCubic.Section1.ChartsProg
import LeanAlmostCubic.Section3.PlacementProg
import LeanAlmostCubic.Section4.FinanceExchangeMath
import LeanAlmostCubic.Section4.SplitsAndPayProg
import LeanAlmostCubic.Section4.CommonStockProg
import LeanAlmostCubic.Section4.CurrencyProg

/-!
# Section 4.4 as a register program: financing a single exchange

This file runs Section 4.4 of `good_docs/near_cubic.tex` (lines 639–711, PDF pp. 11–12) inside
`ProgM n`, and proves with `ProgSpec` what it returns and what it costs. The numerical facts come
from `FinanceExchangeMath.lean` (namespace `Section4.Finance`).

## The physical state

We want to move whole parents between labels, cut prefixes off them and withdraw these prefixes
into the bank, and still know the value of every label exactly. So we record the state in pieces.
The parents that the step may touch are the payment and backup parents, the template and the spare,
and the parents of the withdrawal layer and the two filler layers (`PId`). Every parent is kept in
three parts, `pre`, `sub` and `post`, and the `sub` part is the piece that may leave its parent: a
payment or backup prefix, the anchor or a companion, or a witness piece (`Phys`). A layout (`Lay`)
says which label holds the `pre` and `post` parts of every parent and which label, or the bank,
holds its `sub` part. Every label then holds its static part and its share of the parts, and its
value is the sum of their values (`Phys.val_bundle'`). Each move of the step is a layout:
* `swLay`: the payments realized, with one payment switched to its backup;
* `relocWd`: the withdrawal parents permuted, and some crops withdrawn (one crop, two crops, all
  crops);
* `swapP`: two whole parents exchanged (the spare and a filler, when the spare shares the label of
  the first witness parent);
* `trialLay`: a trial of Proposition 1, which moves the movable parents by two swaps and exchanges
  the witness pieces (`cLay`).
For each we prove how the labels change (`val_swLay`, `val_relocWd`, `val_swapP`, `val_trialLay`).

The stage that follows the financing step reads the labels as charts. Every part, the static ones
included, is a chart for the group, so every label of a layout is a chart, namely its static part
followed by the parts it holds (`Phys.bundleChart`). The parts only move between the labels and the
bank, so in every layout the bank and the labels have exactly the segments of the physical state
(`Phys.length_layout`) and cover exactly its cake (`Phys.cover_layout`).

## The program

`financeSingleExchangeM` runs two stages.
* **Preparation** (`finHeadM`, lines 648–661). Every row with `t v_i(B) < D_i u_i` marks
  `K D_i u_i` in the anchor parent with one cut, and the latest mark is kept by comparisons
  (`anchorMarksM`). The anchor is split off with at most `|B| ≤ k` reads, and every other parent of
  the withdrawal layer gives a companion of the same value to the last marker `i₀` (`cropsM`). We
  select a witness of row `i₀` attaining `D_{i₀}`, classify its first piece as a template interval or
  a payment or backup prefix (`classify`), switch that payment alone to its backup if needed
  (`switchedTableM`, via `backupSwitchM`), and isolate the template and spare pieces inside their
  parents with two splits each (`isolateM`). The result is a `FinCtx`, whose facts are `CtxOK`.
* **Tests** (`finTailM`, lines 666–711). The one-crop test on `x_i = v_i(A)/v_i(B ∪ A)` gives a
  measured split on `(A, B)` or a separation of the null buyers (`oneCropPlanM`). Otherwise the
  two-crop test of every companion gives a measured split on `(R, B ∪ A)` or a separation of the null
  buyers (`twoCropPlanM`). Otherwise all crops are withdrawn, and the null buyers are separated
  (`allNullM`), or every buyer is positive and we run the exchange (`exchangeM`): the trial tables in
  full bank units (`exRegsM`), the search of Proposition 1 in the swap model
  (`Section3.findOnePairPhysicalM`), the physical layout of the winning trial (`cStC`), and
  `payTheSlacksChartM` at `h = u = (t/2)/(128 k³)`.
Every returned state is the state of a layout of the refined physical state (`layState`), with the
labels as charts.

## Main results

* `financeSingleExchangeM_spec`: under `FinHyps`, the step uses at most `C_fin_q k² = 6 k²` queries
  and `C_fin_a (k + m + 1)^d_fin` operations (`m` bounds the input charts and witness lists), and its
  outcome satisfies `FinPost`: a valid plan of Section 2 with `β ≥ N^{-5100}`, or `PayChartPost`
  after the exchange. Every returned state, before and after paying the slacks, is a chart state
  compared with the entry state `P₀` (`ChartStOK`): valid label charts that are pairwise disjoint and
  disjoint from the bank, each starting with its static part, which together with the bank cover
  exactly the cake of `P₀`. The bounds on the segments are additive: the charts of a state have at
  most `P₀.totalSegs + 3 k + 10` segments, and the cells of every plan at most
  `P₀.partSegs + 3 k + 10`, where `P₀.partSegs` counts every part except the static ones. When we
  separate the null buyers, every buyer null on the new bank holds an open favorite in raw values
  (`CtxOK.null_fav`): it values `B` and every withdrawn crop at `0`, so `D_i = 0` by the anchor,
  and its comparisons lose nothing. When we pay the slacks, the matching of the state whose slacks
  we pay is open in `G`.
* The branch specs `oneCropPlanM_spec`, `twoCropPlanM_spec`, `allNullM_spec`, `exchangeM_spec`,
  and the stage specs `finHeadM_spec` (with `RefLink`: the refined state has the cake of `P₀` and
  at most `k + 4` more segments) and `finTailM_spec` (`TailPost`, on the refined state). The step
  from `TailPost` to `FinPost` is `TailPost.toFinPost`.
* `CtxOK.table_eq`: the labels of a trial layout are the tables of Proposition 1 in the swap model,
  and `CtxOK.trial_cmp`: every trial loses at most `N^{-500} + 12 N^{-20} + 2/K + 10 e` on the tested
  matching, which bounds the credits by `1/4` (`trialCredits_le`, `Finance.credits_bound_lt`).

## Deviations from the text

* `CurrencyProg` records the witnesses of each row with that row's values only. The step needs
  more about the witness it selects, as the text has it: the pieces have the shapes of Section 4.3
  (`WShape`), and every recorded pair differs by at most `D_i` in every row `i`, since the chosen
  pairs are read for everyone. Both are hypotheses of `FinHyps`.
* The first filler layer gives every label a movable parent, and the second one is used for a
  single swap when the spare shares the label of the first witness parent (`spareLab`).
* The label `a₀` of the anchor parent is an input, and a run that meets the hypotheses never
  returns `FinResult.fail`.
-/

set_option maxRecDepth 100000

namespace LeanAlmostCubic.Section4.FinanceProg

open Section1 Section1.ChartPos

variable {n k : ℕ} {V : Fin n → CakeValuation}

/-! ## Conventions

The sibling files state the same parameters in their own namespaces. -/

theorem tau_eq_fin (k : ℕ) : Section4.tau k = Finance.tau k := rfl

theorem nInvPow_eq_fin (k e : ℕ) : Section4.nInvPow k e = Finance.NinvPow k e := by
  rw [Section4.nInvPow_def, Finance.NinvPow_def]
  rfl

theorem K_eq_fin (k : ℕ) : Currency.K_scale k = Finance.K_scale k := by
  rw [Finance.K_scale_def]
  rfl

/-! ## Parents and layouts

At the time of financing, every label holds a static part and some whole parents. A parent is
recorded in three parts, `pre`, `sub` and `post`. The `sub` part is the piece that may leave the
parent: a payment or backup prefix, the anchor or a companion, or a witness piece. -/

/-- The parents that the financing step may touch: the payment and backup parents of every label,
the template and the spare, and the parents of the withdrawal layer and the two filler layers. -/
inductive PId (k : ℕ) where
  | pc (j : Fin k)
  | bc (j : Fin k)
  | ct
  | cs
  | wd (ℓ : Fin k)
  | fa (ℓ : Fin k)
  | fb (ℓ : Fin k)
  deriving DecidableEq, Fintype

/-- All parents, in a fixed order. -/
def allP (k : ℕ) : List (PId k) :=
  (List.finRange k).map PId.pc ++ (List.finRange k).map PId.bc ++ [PId.ct, PId.cs] ++
    (List.finRange k).map PId.wd ++ (List.finRange k).map PId.fa ++ (List.finRange k).map PId.fb

theorem mem_allP (p : PId k) : p ∈ allP k := by
  cases p <;> simp [allP]

theorem nodup_allP (k : ℕ) : (allP k).Nodup := by
  have hinj : ∀ {f : Fin k → PId k}, Function.Injective f → ((List.finRange k).map f).Nodup :=
    fun hf => (List.nodup_finRange k).map hf
  unfold allP
  refine List.Nodup.append (List.Nodup.append (List.Nodup.append (List.Nodup.append
    (List.Nodup.append (hinj fun _ _ h => PId.pc.inj h) (hinj fun _ _ h => PId.bc.inj h) ?_)
    (by simp) ?_) (hinj fun _ _ h => PId.wd.inj h) ?_) (hinj fun _ _ h => PId.fa.inj h) ?_)
    (hinj fun _ _ h => PId.fb.inj h) ?_
  · intro a ha hb
    simp only [List.mem_map, List.mem_finRange, true_and] at ha hb
    rcases ha with ⟨x, rfl⟩
    rcases hb with ⟨y, hy⟩
    cases hy
  · intro a ha hb
    simp only [List.mem_append, List.mem_map, List.mem_finRange, true_and, List.mem_cons,
      List.not_mem_nil, or_false] at ha hb
    rcases ha with ⟨x, rfl⟩ | ⟨x, rfl⟩ <;> rcases hb with h | h <;> cases h
  all_goals
    intro a ha hb
    simp only [List.mem_append, List.mem_map, List.mem_finRange, true_and, List.mem_cons,
      List.not_mem_nil, or_false] at ha hb
    rcases hb with ⟨y, rfl⟩
    simp at ha

theorem sum_filter_allP {M : Type*} [AddCommMonoid M] (q : PId k → Prop) [DecidablePred q]
    (f : PId k → M) : (((allP k).filter fun p => decide (q p)).map f).sum =
      ∑ p, if q p then f p else 0 := by
  rw [← Finset.sum_filter]
  have hnd : ((allP k).filter fun p => decide (q p)).Nodup := (nodup_allP k).filter _
  rw [← List.sum_toFinset _ hnd]
  congr 1
  ext p
  simp [mem_allP]

/-- The physical state: the bank, the static part of every label, and the three parts of every
parent, all as charts. -/
structure Phys (n k : ℕ) where
  bank : Chart n
  stat : Fin k → Chart n
  pre : PId k → Chart n
  sub : PId k → Chart n
  post : PId k → Chart n

/-- A layout: the label holding the `pre` and `post` parts of every parent, and the label (or the
bank, `none`) holding its `sub` part. -/
structure Lay (k : ℕ) where
  ph : PId k → Fin k
  sh : PId k → Option (Fin k)

/-- The atoms of the physical state. -/
inductive Atom (k : ℕ) where
  | st (ℓ : Fin k)
  | pr (p : PId k)
  | sb (p : PId k)
  | po (p : PId k)
  deriving DecidableEq

namespace Lay

/-- The atoms of label `ℓ` in the layout `L`. -/
def atoms (L : Lay k) (ℓ : Fin k) : List (Atom k) :=
  Atom.st ℓ :: (((allP k).filter fun p => decide (L.ph p = ℓ)).flatMap fun p => [Atom.pr p, Atom.po p])
    ++ ((allP k).filter fun p => decide (L.sh p = some ℓ)).map Atom.sb

/-- The parents whose `sub` part is in the bank. -/
def banked (L : Lay k) : List (PId k) := (allP k).filter fun p => decide (L.sh p = none)

theorem nodup_atoms (L : Lay k) (ℓ : Fin k) : (L.atoms ℓ).Nodup := by
  have h1 : (((allP k).filter fun p => decide (L.ph p = ℓ)).flatMap
      fun p => [Atom.pr p, Atom.po p]).Nodup := by
    refine List.nodup_flatMap.mpr ⟨fun p _ => by simp, ?_⟩
    refine ((nodup_allP k).filter _).imp fun {p q} hpq => ?_
    simp [List.Disjoint, hpq, Ne.symm hpq]
  have h2 : (((allP k).filter fun p => decide (L.sh p = some ℓ)).map Atom.sb).Nodup :=
    ((nodup_allP k).filter _).map fun _ _ h => Atom.sb.inj h
  refine List.nodup_cons.mpr ⟨?_, h1.append h2 ?_⟩
  · simp
  · simp only [List.Disjoint, List.mem_flatMap, List.mem_filter, List.mem_map, decide_eq_true_eq,
      List.mem_cons, List.not_mem_nil, or_false]
    rintro a ⟨x, -, hx⟩ ⟨y, -, hy⟩
    rcases hx with rfl | rfl <;> cases hy

theorem mem_banked {L : Lay k} {p : PId k} : p ∈ L.banked ↔ L.sh p = none := by
  simp [banked, mem_allP]

theorem mem_atoms {L : Lay k} {x : Fin k} {a : Atom k} :
    a ∈ L.atoms x ↔ a = .st x ∨ (∃ p, L.ph p = x ∧ (a = .pr p ∨ a = .po p)) ∨
      ∃ p, L.sh p = some x ∧ a = .sb p := by
  simp only [atoms, List.mem_cons, List.mem_append, List.mem_flatMap, List.mem_filter,
    List.mem_map, decide_eq_true_eq, List.not_mem_nil, or_false]
  constructor
  · rintro ((h | ⟨p, ⟨-, hp⟩, h⟩) | ⟨p, ⟨-, hp⟩, rfl⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨p, hp, h⟩)
    · exact Or.inr (Or.inr ⟨p, hp, rfl⟩)
  · rintro (h | ⟨p, hp, h⟩ | ⟨p, hp, rfl⟩)
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr ⟨p, ⟨mem_allP p, hp⟩, h⟩)
    · exact Or.inr ⟨p, ⟨mem_allP p, hp⟩, rfl⟩

end Lay

namespace Phys

variable (P : Phys n k)

/-- The intervals of an atom. -/
def atomSegs : Atom k → List RegInterval
  | .st ℓ => chartSegs (P.stat ℓ)
  | .pr p => chartSegs (P.pre p)
  | .sb p => chartSegs (P.sub p)
  | .po p => chartSegs (P.post p)

/-- The cake of an atom. -/
def atomSet (regs : List ℝ) (a : Atom k) : Set ℝ := evalBundle regs (P.atomSegs a)

/-- The bundle of label `ℓ` in the layout `L`. -/
def bundle (L : Lay k) (ℓ : Fin k) : List RegInterval := (L.atoms ℓ).flatMap P.atomSegs

/-- The bank in the layout `L`: the old bank and every `sub` part withdrawn into it. -/
def bankChart (L : Lay k) : Chart n := P.bank ++ L.banked.flatMap P.sub

/-- The cake of a whole parent. -/
def parSet (regs : List ℝ) (p : PId k) : Set ℝ :=
  chartSet regs (P.pre p) ∪ chartSet regs (P.sub p) ∪ chartSet regs (P.post p)

end Phys

/-- A valid physical state for the group `B`: all charts, the static parts included, are valid, and
the atoms and the bank are pairwise disjoint. -/
structure PhysValid (regs : List ℝ) (V : Fin n → CakeValuation) (B : Finset (Fin n))
    (P : Phys n k) : Prop where
  bank_valid : ChartValid regs V B P.bank
  pre_valid : ∀ p, ChartValid regs V B (P.pre p)
  sub_valid : ∀ p, ChartValid regs V B (P.sub p)
  post_valid : ∀ p, ChartValid regs V B (P.post p)
  stat_valid : ∀ ℓ, ChartValid regs V B (P.stat ℓ)
  atom_disj : ∀ a b : Atom k, a ≠ b → Disjoint (P.atomSet regs a) (P.atomSet regs b)
  bank_disj : ∀ a : Atom k, Disjoint (chartSet regs P.bank) (P.atomSet regs a)

/-! ### Sets of bundles -/

theorem evalBundle_append' (regs : List ℝ) (L₁ L₂ : List RegInterval) :
    evalBundle regs (L₁ ++ L₂) = evalBundle regs L₁ ∪ evalBundle regs L₂ :=
  biUnion_list_append _ _ _

theorem evalBundle_flatMap {α : Type*} (regs : List ℝ) (L : List α) (f : α → List RegInterval) :
    evalBundle regs (L.flatMap f) = ⋃ x ∈ L, evalBundle regs (f x) := by
  ext y
  simp only [evalBundle, Set.mem_iUnion, List.mem_flatMap, exists_prop]
  constructor
  · rintro ⟨I, ⟨x, hx, hI⟩, hy⟩
    exact ⟨x, hx, I, hI, hy⟩
  · rintro ⟨x, hx, I, hI, hy⟩
    exact ⟨I, ⟨x, hx, hI⟩, hy⟩

theorem chartSet_flatMap {α : Type*} (regs : List ℝ) (L : List α) (f : α → Chart n) :
    chartSet regs (L.flatMap f) = ⋃ x ∈ L, chartSet regs (f x) := by
  ext y
  simp only [chartSet, Set.mem_iUnion, List.mem_flatMap, exists_prop]
  constructor
  · rintro ⟨s, ⟨x, hx, hs⟩, hy⟩
    exact ⟨x, hx, s, hs, hy⟩
  · rintro ⟨x, hx, s, hs, hy⟩
    exact ⟨s, ⟨x, hx, hs⟩, hy⟩

theorem measurableSet_evalBundle (regs : List ℝ) (L : List RegInterval) :
    MeasurableSet (evalBundle regs L) :=
  measurableSet_biUnion_list fun _ _ => IntervalKind.measurableSet_toSet _ _ _

namespace Phys

variable {P : Phys n k} {regs : List ℝ} {B : Finset (Fin n)}

theorem atomSet_st (ℓ : Fin k) : P.atomSet regs (.st ℓ) = chartSet regs (P.stat ℓ) :=
  evalBundle_chartSegs _ _
theorem atomSet_pr (p : PId k) : P.atomSet regs (.pr p) = chartSet regs (P.pre p) :=
  evalBundle_chartSegs _ _
theorem atomSet_sb (p : PId k) : P.atomSet regs (.sb p) = chartSet regs (P.sub p) :=
  evalBundle_chartSegs _ _
theorem atomSet_po (p : PId k) : P.atomSet regs (.po p) = chartSet regs (P.post p) :=
  evalBundle_chartSegs _ _

theorem measurableSet_atomSet (a : Atom k) : MeasurableSet (P.atomSet regs a) :=
  measurableSet_evalBundle _ _

theorem evalBundle_bundle (L : Lay k) (ℓ : Fin k) :
    evalBundle regs (P.bundle L ℓ) = ⋃ a ∈ L.atoms ℓ, P.atomSet regs a :=
  evalBundle_flatMap _ _ _

theorem val_list_atoms (h : PhysValid regs V B P) (v : CakeValuation) {L : List (Atom k)}
    (hL : L.Nodup) : v.val (⋃ a ∈ L, P.atomSet regs a) = (L.map fun a => v.val (P.atomSet regs a)).sum :=
  val_biUnion_list v (fun a _ => measurableSet_atomSet a)
    (hL.imp fun {a b} hab => h.atom_disj a b hab)

/-- **The value of a label.** Its static part, the `pre` and `post` parts of the parents it holds,
and the `sub` parts it holds. -/
theorem val_bundle (h : PhysValid regs V B P) (v : CakeValuation) (L : Lay k) (ℓ : Fin k) :
    v.val (evalBundle regs (P.bundle L ℓ)) = v.val (chartSet regs (P.stat ℓ)) +
      (∑ p, if L.ph p = ℓ then v.val (chartSet regs (P.pre p)) + v.val (chartSet regs (P.post p))
        else 0) +
      ∑ p, if L.sh p = some ℓ then v.val (chartSet regs (P.sub p)) else 0 := by
  rw [evalBundle_bundle, val_list_atoms h v (L.nodup_atoms ℓ), Lay.atoms, List.map_append,
    List.sum_append, List.map_cons, List.sum_cons, List.map_flatMap, List.flatMap_def,
    List.sum_flatten, List.map_map, List.map_map, atomSet_st]
  congr 1
  congr 1
  · rw [← sum_filter_allP (fun p => L.ph p = ℓ)]
    congr 1
    refine List.map_congr_left fun p _ => ?_
    simp [atomSet_pr, atomSet_po]
  · rw [← sum_filter_allP (fun p => L.sh p = some ℓ)]
    congr 1
    refine List.map_congr_left fun p _ => ?_
    simp [atomSet_sb]

theorem chartSet_bankChart (L : Lay k) :
    chartSet regs (P.bankChart L) = chartSet regs P.bank ∪ ⋃ p ∈ L.banked, chartSet regs (P.sub p) := by
  rw [bankChart, chartSet_append, chartSet_flatMap]

theorem val_bankChart (h : PhysValid regs V B P) (v : CakeValuation) (L : Lay k) :
    v.val (chartSet regs (P.bankChart L)) = v.val (chartSet regs P.bank) +
      ∑ p, if L.sh p = none then v.val (chartSet regs (P.sub p)) else 0 := by
  rw [chartSet_bankChart, v.val_union_disjoint]
  · congr 1
    have hnd : (L.banked.map Atom.sb).Nodup :=
      ((nodup_allP k).filter _).map fun _ _ h => Atom.sb.inj h
    have e : (⋃ p ∈ L.banked, chartSet regs (P.sub p)) =
        ⋃ a ∈ L.banked.map Atom.sb, P.atomSet regs a := by
      ext y
      simp [atomSet_sb]
    rw [e, val_list_atoms h v hnd, List.map_map, Lay.banked,
      ← sum_filter_allP (fun p => L.sh p = none)]
    congr 1
    refine List.map_congr_left fun p _ => ?_
    simp [atomSet_sb]
  · refine Set.disjoint_iUnion₂_right.mpr fun p _ => ?_
    have := h.bank_disj (.sb p)
    rwa [atomSet_sb] at this
  · exact measurableSet_biUnion_list fun p _ => by
      have := measurableSet_atomSet (P := P) (regs := regs) (.sb p)
      rwa [atomSet_sb] at this

end Phys

/-! ### Contributions of the parents -/

theorem sum_PId {M : Type*} [AddCommMonoid M] (f : PId k → M) :
    ∑ p, f p = (∑ j, f (.pc j)) + (∑ j, f (.bc j)) + f .ct + f .cs + (∑ ℓ, f (.wd ℓ)) +
      (∑ ℓ, f (.fa ℓ)) + (∑ ℓ, f (.fb ℓ)) := by
  have h : ∑ p, f p = ((allP k).map f).sum := by
    rw [← List.sum_toFinset _ (nodup_allP k)]
    congr 1
    ext p
    simp [mem_allP]
  rw [h, allP]
  simp only [List.map_append, List.sum_append, List.map_map, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, add_zero, Function.comp_def, ← Fin.sum_univ_def]
  abel

namespace Phys

variable (P : Phys n k)

/-- The value of a whole parent. -/
noncomputable def pv (regs : List ℝ) (v : CakeValuation) (p : PId k) : ℝ :=
  v.val (chartSet regs (P.pre p)) + v.val (chartSet regs (P.sub p)) +
    v.val (chartSet regs (P.post p))

/-- The value of a `sub` part. -/
noncomputable def sv (regs : List ℝ) (v : CakeValuation) (p : PId k) : ℝ :=
  v.val (chartSet regs (P.sub p))

/-- What parent `p` contributes to label `x` in the layout `L`. -/
noncomputable def contrib (regs : List ℝ) (v : CakeValuation) (L : Lay k) (p : PId k)
    (x : Fin k) : ℝ :=
  (if L.ph p = x then v.val (chartSet regs (P.pre p)) + v.val (chartSet regs (P.post p)) else 0) +
    if L.sh p = some x then P.sv regs v p else 0

variable {P} {regs : List ℝ} {B : Finset (Fin n)}

theorem val_bundle' (h : PhysValid regs V B P) (v : CakeValuation) (L : Lay k) (x : Fin k) :
    v.val (evalBundle regs (P.bundle L x)) =
      v.val (chartSet regs (P.stat x)) + ∑ p, P.contrib regs v L p x := by
  rw [val_bundle h v L x, add_assoc, ← Finset.sum_add_distrib]
  rfl

/-- Two layouts differ by the differences of the contributions. -/
theorem val_bundle_sub (h : PhysValid regs V B P) (v : CakeValuation) (L L' : Lay k)
    (x : Fin k) :
    v.val (evalBundle regs (P.bundle L' x)) = v.val (evalBundle regs (P.bundle L x)) +
      ∑ p, (P.contrib regs v L' p x - P.contrib regs v L p x) := by
  rw [val_bundle' h, val_bundle' h, Finset.sum_sub_distrib]
  ring

theorem contrib_sub_of_ph {L L' : Lay k} {p : PId k} (hph : L'.ph p = L.ph p) (v : CakeValuation)
    (x : Fin k) : P.contrib regs v L' p x - P.contrib regs v L p x =
      (if L'.sh p = some x then P.sv regs v p else 0) -
        (if L.sh p = some x then P.sv regs v p else 0) := by
  unfold contrib
  rw [hph]
  ring

/-- A parent held whole by label `y` contributes its whole value to `y` only. -/
theorem contrib_whole {L : Lay k} {p : PId k} {y : Fin k} (hph : L.ph p = y)
    (hsh : L.sh p = some y) (v : CakeValuation) (x : Fin k) :
    P.contrib regs v L p x = if y = x then P.pv regs v p else 0 := by
  unfold contrib pv sv
  rw [hph, hsh]
  by_cases hyx : y = x
  · subst hyx; simp; ring
  · simp [hyx]

/-- A parent whose `sub` part is in the bank contributes its `pre` and `post` parts. -/
theorem contrib_banked {L : Lay k} {p : PId k} {y : Fin k} (hph : L.ph p = y)
    (hsh : L.sh p = none) (v : CakeValuation) (x : Fin k) :
    P.contrib regs v L p x = if y = x then P.pv regs v p - P.sv regs v p else 0 := by
  unfold contrib pv sv
  rw [hph, hsh]
  by_cases hyx : y = x
  · subst hyx; simp; ring
  · simp [hyx]

theorem sum_ite_perm (π : Equiv.Perm (Fin k)) (f : Fin k → ℝ) (x : Fin k) :
    (∑ ℓ, if π ℓ = x then f ℓ else 0) = f (π.symm x) := by
  rw [Finset.sum_eq_single (π.symm x)]
  · simp
  · intro b _ hb
    refine ite_eq_right_iff.mpr fun h => absurd ?_ hb
    rw [← h, Equiv.symm_apply_apply]
  · simp

end Phys

/-! ### Layouts of the financing step -/

/-- The home label of a parent: its own label for the layers, and `labT`, `labS` for the template
and the spare. -/
def home (labT labS : Fin k) : PId k → Fin k
  | .pc j => j
  | .bc j => j
  | .ct => labT
  | .cs => labS
  | .wd ℓ => ℓ
  | .fa ℓ => ℓ
  | .fb ℓ => ℓ

/-- The base layout: every parent whole at home. -/
def baseLay (labT labS : Fin k) : Lay k := ⟨home labT labS, fun p => some (home labT labS p)⟩

/-- Where the `sub` part of a parent lies after the payments are realized: payment prefix `j`
goes to the next label, except when payment `j` is switched to its backup (`sw = some j`), whose
prefix goes to the next label instead. -/
def swSub (labT labS : Fin k) (sw : Option (Fin k)) : PId k → Option (Fin k)
  | .pc j => some (if sw = some j then j else Currency.nextL j)
  | .bc j => some (if sw = some j then Currency.nextL j else j)
  | .ct => some labT
  | .cs => some labS
  | .wd ℓ => some ℓ
  | .fa ℓ => some ℓ
  | .fb ℓ => some ℓ

/-- The layout with the payments realized and payment `j` switched to its backup if
`sw = some j`. -/
def swLay (labT labS : Fin k) (sw : Option (Fin k)) : Lay k := ⟨home labT labS, swSub labT labS sw⟩

/-- Relocate the withdrawal parents by `π` (parent `wd ℓ` to label `π ℓ`), and withdraw the `sub`
parts of the parents `wd ℓ` with `S ℓ` into the bank. -/
def relocWd (L : Lay k) (π : Equiv.Perm (Fin k)) (S : Fin k → Bool) : Lay k where
  ph := fun p => match p with
    | .wd ℓ => π ℓ
    | p => L.ph p
  sh := fun p => match p with
    | .wd ℓ => if S ℓ then none else some (π ℓ)
    | p => L.sh p

/-- Exchange two whole parents `p` and `q` between their labels. -/
def swapP (L : Lay k) (p q : PId k) : Lay k where
  ph := fun x => if x = p then L.ph q else if x = q then L.ph p else L.ph x
  sh := fun x => if x = p then L.sh q else if x = q then L.sh p else L.sh x

section LayoutValues

variable {P : Phys n k} {regs : List ℝ} {B : Finset (Fin n)}

theorem swLay_wd (labT labS : Fin k) (sw : Option (Fin k)) (ℓ : Fin k) :
    (swLay labT labS sw).ph (.wd ℓ) = ℓ ∧ (swLay labT labS sw).sh (.wd ℓ) = some ℓ :=
  ⟨rfl, rfl⟩

/-- **The value of a label after relocating and withdrawing.** If the withdrawal parents are whole
at home, relocating them by `π` and withdrawing the `sub` parts on `S` changes label `x` by the
difference of two whole withdrawal parents, minus the withdrawn part. -/
theorem val_relocWd (h : PhysValid regs V B P) (v : CakeValuation) {L : Lay k}
    (hL : ∀ ℓ, L.ph (.wd ℓ) = ℓ ∧ L.sh (.wd ℓ) = some ℓ) (π : Equiv.Perm (Fin k))
    (S : Fin k → Bool) (x : Fin k) :
    v.val (evalBundle regs (P.bundle (relocWd L π S) x)) =
      v.val (evalBundle regs (P.bundle L x)) + (P.pv regs v (.wd (π.symm x)) -
        P.pv regs v (.wd x)) - (if S (π.symm x) then P.sv regs v (.wd (π.symm x)) else 0) := by
  rw [Phys.val_bundle_sub h v L (relocWd L π S) x, sum_PId]
  have hw : ∀ ℓ, P.contrib regs v (relocWd L π S) (.wd ℓ) x - P.contrib regs v L (.wd ℓ) x =
      (if π ℓ = x then P.pv regs v (.wd ℓ) - (if S ℓ then P.sv regs v (.wd ℓ) else 0) else 0) -
        (if ℓ = x then P.pv regs v (.wd ℓ) else 0) := by
    intro ℓ
    rw [Phys.contrib_whole (hL ℓ).1 (hL ℓ).2]
    congr 1
    unfold Phys.contrib Phys.pv Phys.sv
    simp only [relocWd]
    by_cases hx : π ℓ = x <;> by_cases hS : S ℓ <;> simp [hx, hS] <;> ring
  have e0 : ∀ p : PId k, (match p with | .wd ℓ => π ℓ | p => L.ph p) = (relocWd L π S).ph p :=
    fun _ => rfl
  have hpc : ∀ j, P.contrib regs v (relocWd L π S) (.pc j) x - P.contrib regs v L (.pc j) x = 0 :=
    fun _ => sub_self _
  have hbc : ∀ j, P.contrib regs v (relocWd L π S) (.bc j) x - P.contrib regs v L (.bc j) x = 0 :=
    fun _ => sub_self _
  have hfa : ∀ j, P.contrib regs v (relocWd L π S) (.fa j) x - P.contrib regs v L (.fa j) x = 0 :=
    fun _ => sub_self _
  have hfb : ∀ j, P.contrib regs v (relocWd L π S) (.fb j) x - P.contrib regs v L (.fb j) x = 0 :=
    fun _ => sub_self _
  have hct : P.contrib regs v (relocWd L π S) .ct x - P.contrib regs v L .ct x = 0 := sub_self _
  have hcs : P.contrib regs v (relocWd L π S) .cs x - P.contrib regs v L .cs x = 0 := sub_self _
  simp only [hpc, hbc, hfa, hfb, hct, hcs, hw, Finset.sum_const_zero, zero_add, add_zero]
  rw [Finset.sum_sub_distrib, Phys.sum_ite_perm π (fun ℓ => P.pv regs v (.wd ℓ) -
    (if S ℓ then P.sv regs v (.wd ℓ) else 0)), Finset.sum_ite_eq']
  simp only [Finset.mem_univ, ite_true]
  by_cases hS : S (π.symm x)
  · simp only [hS, ite_true]; ring
  · simp only [hS]; simp

/-- **The value of a label after exchanging two whole parents.** -/
theorem val_swapP (h : PhysValid regs V B P) (v : CakeValuation) {L : Lay k} {p q : PId k}
    (hpq : p ≠ q) {yp yq : Fin k} (hp : L.ph p = yp ∧ L.sh p = some yp)
    (hq : L.ph q = yq ∧ L.sh q = some yq) (x : Fin k) :
    v.val (evalBundle regs (P.bundle (swapP L p q) x)) =
      v.val (evalBundle regs (P.bundle L x)) +
        (if yp = x then P.pv regs v q - P.pv regs v p else 0) +
        (if yq = x then P.pv regs v p - P.pv regs v q else 0) := by
  rw [Phys.val_bundle_sub h v L (swapP L p q) x]
  have hd : ∀ r, P.contrib regs v (swapP L p q) r x - P.contrib regs v L r x =
      (if r = p then ((if yq = x then P.pv regs v p else 0) - (if yp = x then P.pv regs v p else 0))
        else 0) +
      (if r = q then ((if yp = x then P.pv regs v q else 0) - (if yq = x then P.pv regs v q else 0))
        else 0) := by
    intro r
    by_cases hrp : r = p
    · subst hrp
      have e1 : (swapP L r q).ph r = yq := by simp [swapP, hq.1]
      have e2 : (swapP L r q).sh r = some yq := by simp [swapP, hq.2]
      rw [Phys.contrib_whole e1 e2, Phys.contrib_whole hp.1 hp.2]
      simp [hpq]
    by_cases hrq : r = q
    · subst hrq
      have e1 : (swapP L p r).ph r = yp := by simp [swapP, hp.1, Ne.symm hpq]
      have e2 : (swapP L p r).sh r = some yp := by simp [swapP, hp.2, Ne.symm hpq]
      rw [Phys.contrib_whole e1 e2, Phys.contrib_whole hq.1 hq.2]
      simp [Ne.symm hpq]
    · have : P.contrib regs v (swapP L p q) r x = P.contrib regs v L r x := by
        simp [Phys.contrib, swapP, hrp, hrq]
      rw [this, sub_self]
      simp [hrp, hrq]
  simp only [hd, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  by_cases h1 : yp = x <;> by_cases h2 : yq = x <;> simp [h1, h2] <;> ring

/-- The value that payment `j` sends to the next label: its primary prefix, or its backup prefix
when it is switched. -/
noncomputable def payVal (P : Phys n k) (regs : List ℝ) (v : CakeValuation) (sw : Option (Fin k))
    (j : Fin k) : ℝ :=
  if sw = some j then P.sv regs v (.bc j) else P.sv regs v (.pc j)

theorem sum_ite_nextL (f : Fin k → ℝ) (x : Fin k) :
    (∑ j, if Currency.nextL j = x then f j else 0) = f (Currency.prevL x) := by
  have : ∀ j, (Currency.nextL j = x ↔ j = Currency.prevL x) := fun j => by
    rw [eq_comm, ← Currency.prevL_eq_iff, eq_comm]
  simp only [this, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- **The value of a label after the payments**, with payment `j` switched to its backup when
`sw = some j`: the base value plus the payment received from the previous label minus the payment
sent to the next one. -/
theorem val_swLay (h : PhysValid regs V B P) (v : CakeValuation) (labT labS : Fin k)
    (sw : Option (Fin k)) (x : Fin k) :
    v.val (evalBundle regs (P.bundle (swLay labT labS sw) x)) =
      v.val (evalBundle regs (P.bundle (baseLay labT labS) x)) +
        payVal P regs v sw (Currency.prevL x) - payVal P regs v sw x := by
  rw [Phys.val_bundle_sub h v (baseLay labT labS) (swLay labT labS sw) x, sum_PId]
  have hpc : ∀ j, P.contrib regs v (swLay labT labS sw) (.pc j) x -
      P.contrib regs v (baseLay labT labS) (.pc j) x =
      (if Currency.nextL j = x then (if sw = some j then 0 else P.sv regs v (.pc j)) else 0) -
        (if j = x then (if sw = some j then 0 else P.sv regs v (.pc j)) else 0) := by
    intro j
    rw [Phys.contrib_sub_of_ph (L := baseLay labT labS) (L' := swLay labT labS sw) rfl]
    simp only [swLay, baseLay, home, swSub]
    by_cases hs : sw = some j <;> simp [hs]
  have hbc : ∀ j, P.contrib regs v (swLay labT labS sw) (.bc j) x -
      P.contrib regs v (baseLay labT labS) (.bc j) x =
      (if Currency.nextL j = x then (if sw = some j then P.sv regs v (.bc j) else 0) else 0) -
        (if j = x then (if sw = some j then P.sv regs v (.bc j) else 0) else 0) := by
    intro j
    rw [Phys.contrib_sub_of_ph (L := baseLay labT labS) (L' := swLay labT labS sw) rfl]
    simp only [swLay, baseLay, home, swSub]
    by_cases hs : sw = some j <;> simp [hs]
  have hz : ∀ (p : PId k), (swLay labT labS sw).ph p = (baseLay labT labS).ph p := fun _ => rfl
  have hwd : ∀ ℓ, P.contrib regs v (swLay labT labS sw) (.wd ℓ) x -
      P.contrib regs v (baseLay labT labS) (.wd ℓ) x = 0 := fun _ => sub_self _
  have hfa : ∀ ℓ, P.contrib regs v (swLay labT labS sw) (.fa ℓ) x -
      P.contrib regs v (baseLay labT labS) (.fa ℓ) x = 0 := fun _ => sub_self _
  have hfb : ∀ ℓ, P.contrib regs v (swLay labT labS sw) (.fb ℓ) x -
      P.contrib regs v (baseLay labT labS) (.fb ℓ) x = 0 := fun _ => sub_self _
  have hct : P.contrib regs v (swLay labT labS sw) .ct x -
      P.contrib regs v (baseLay labT labS) .ct x = 0 := sub_self _
  have hcs : P.contrib regs v (swLay labT labS sw) .cs x -
      P.contrib regs v (baseLay labT labS) .cs x = 0 := sub_self _
  simp only [hpc, hbc, hwd, hfa, hfb, hct, hcs, Finset.sum_const_zero, add_zero,
    Finset.sum_sub_distrib, sum_ite_nextL, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  clear hpc hbc hz hwd hfa hfb hct hcs
  unfold payVal
  by_cases h3 : Currency.prevL x = x
  · simp only [h3]
    split_ifs <;> ring
  · have h3' : x ≠ Currency.prevL x := fun e => h3 e.symm
    by_cases h1 : sw = some (Currency.prevL x) <;> by_cases h2 : sw = some x <;>
      simp [h1, h2, h3, h3'] <;> ring

/-! ### Validity of the layouts -/

namespace PhysValid

variable {P : Phys n k} {regs regs' : List ℝ} {B : Finset (Fin n)}

theorem atomSet_of_isPrefix (h : PhysValid regs V B P) (hp : regs <+: regs') (a : Atom k) :
    P.atomSet regs' a = P.atomSet regs a := by
  cases a with
  | st ℓ => rw [Phys.atomSet_st, Phys.atomSet_st, (h.stat_valid ℓ).chartSet_of_isPrefix hp]
  | pr p => rw [Phys.atomSet_pr, Phys.atomSet_pr, (h.pre_valid p).chartSet_of_isPrefix hp]
  | sb p => rw [Phys.atomSet_sb, Phys.atomSet_sb, (h.sub_valid p).chartSet_of_isPrefix hp]
  | po p => rw [Phys.atomSet_po, Phys.atomSet_po, (h.post_valid p).chartSet_of_isPrefix hp]

/-- Prefix stability of a valid physical state. -/
theorem of_isPrefix (h : PhysValid regs V B P) (hp : regs <+: regs') : PhysValid regs' V B P where
  bank_valid := h.bank_valid.of_isPrefix hp
  pre_valid p := (h.pre_valid p).of_isPrefix hp
  sub_valid p := (h.sub_valid p).of_isPrefix hp
  post_valid p := (h.post_valid p).of_isPrefix hp
  stat_valid ℓ := (h.stat_valid ℓ).of_isPrefix hp
  atom_disj a b hab := by
    rw [h.atomSet_of_isPrefix hp, h.atomSet_of_isPrefix hp]; exact h.atom_disj a b hab
  bank_disj a := by
    rw [h.atomSet_of_isPrefix hp, h.bank_valid.chartSet_of_isPrefix hp]; exact h.bank_disj a

theorem bundle_valid (h : PhysValid regs V B P) (L : Lay k) (x : Fin k) :
    ∀ I ∈ P.bundle L x, ValidRegInterval regs I := by
  intro I hI
  obtain ⟨a, -, hIa⟩ := List.mem_flatMap.mp hI
  have hchart : ∀ {C : Chart n}, ChartValid regs V B C → I ∈ chartSegs C →
      ValidRegInterval regs I := fun hC hIC => by
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hIC
    exact (hC.seg_valid s hs).valid
  cases a with
  | st ℓ => exact hchart (h.stat_valid ℓ) hIa
  | pr p => exact hchart (h.pre_valid p) hIa
  | sb p => exact hchart (h.sub_valid p) hIa
  | po p => exact hchart (h.post_valid p) hIa

theorem chartValid_flatMap {α : Type*} {L : List α} {f : α → Chart n}
    (hv : ∀ x ∈ L, ChartValid regs V B (f x))
    (hd : L.Pairwise fun x y => Disjoint (chartSet regs (f x)) (chartSet regs (f y))) :
    ChartValid regs V B (L.flatMap f) := by
  induction L with
  | nil => exact ChartValid.nil
  | cons a L ih =>
    rw [List.flatMap_cons]
    rw [List.pairwise_cons] at hd
    refine ChartValid.append (hv a List.mem_cons_self)
      (ih (fun x hx => hv x (List.mem_cons_of_mem a hx)) hd.2) ?_
    rw [chartSet_flatMap]
    exact Set.disjoint_iUnion₂_right.mpr fun x hx => hd.1 x hx

theorem sub_disj (h : PhysValid regs V B P) {p q : PId k} (hpq : p ≠ q) :
    Disjoint (chartSet regs (P.sub p)) (chartSet regs (P.sub q)) := by
  have := h.atom_disj (.sb p) (.sb q) (fun e => hpq (Atom.sb.inj e))
  rwa [Phys.atomSet_sb, Phys.atomSet_sb] at this

theorem bankChart_valid (h : PhysValid regs V B P) (L : Lay k) :
    ChartValid regs V B (P.bankChart L) := by
  refine ChartValid.append h.bank_valid
    (chartValid_flatMap (fun p _ => h.sub_valid p)
      (((nodup_allP k).filter _).imp fun hpq => h.sub_disj hpq)) ?_
  rw [chartSet_flatMap]
  refine Set.disjoint_iUnion₂_right.mpr fun p _ => ?_
  have := h.bank_disj (.sb p)
  rwa [Phys.atomSet_sb] at this

theorem disjoint_bundle_bankChart (h : PhysValid regs V B P) (L : Lay k) (x : Fin k) :
    Disjoint (evalBundle regs (P.bundle L x)) (chartSet regs (P.bankChart L)) := by
  rw [Phys.evalBundle_bundle, Phys.chartSet_bankChart]
  refine Set.disjoint_iUnion₂_left.mpr fun a ha => Disjoint.union_right ?_ ?_
  · exact (h.bank_disj a).symm
  · refine Set.disjoint_iUnion₂_right.mpr fun p hp => ?_
    have hne : a ≠ .sb p := by
      rintro rfl
      rw [Lay.mem_banked] at hp
      rcases Lay.mem_atoms.mp ha with h1 | ⟨q, _, h1 | h1⟩ | ⟨q, hq, h1⟩
      · cases h1
      · cases h1
      · cases h1
      · cases h1
        rw [hp] at hq
        cases hq
    have := h.atom_disj a (.sb p) hne
    rwa [Phys.atomSet_sb] at this

theorem disjoint_bundles (h : PhysValid regs V B P) (L : Lay k) {x y : Fin k} (hxy : x ≠ y) :
    Disjoint (evalBundle regs (P.bundle L x)) (evalBundle regs (P.bundle L y)) := by
  rw [Phys.evalBundle_bundle, Phys.evalBundle_bundle]
  refine Set.disjoint_iUnion₂_left.mpr fun a ha => Set.disjoint_iUnion₂_right.mpr fun b hb => ?_
  refine h.atom_disj a b fun e => ?_
  subst e
  rcases Lay.mem_atoms.mp ha with h1 | ⟨q, hq, h1 | h1⟩ | ⟨q, hq, h1⟩ <;>
    rcases Lay.mem_atoms.mp hb with h2 | ⟨q', hq', h2 | h2⟩ | ⟨q', hq', h2⟩ <;>
    subst h1 <;> cases h2
  · exact hxy rfl
  · exact hxy (hq.symm.trans hq')
  · exact hxy (hq.symm.trans hq')
  · rw [hq] at hq'
    exact hxy (Option.some.inj hq')

end PhysValid

/-! ### Refining the parents -/

namespace PhysValid

variable {P : Phys n k} {regs regs' : List ℝ} {B : Finset (Fin n)}

theorem atomSet_subset_parSet (p : PId k) :
    P.atomSet regs (.pr p) ⊆ P.parSet regs p ∧ P.atomSet regs (.sb p) ⊆ P.parSet regs p ∧
      P.atomSet regs (.po p) ⊆ P.parSet regs p := by
  rw [Phys.atomSet_pr, Phys.atomSet_sb, Phys.atomSet_po]
  unfold Phys.parSet
  exact ⟨fun x hx => Or.inl (Or.inl hx), fun x hx => Or.inl (Or.inr hx), fun x hx => Or.inr hx⟩

theorem parSet_disj (h : PhysValid regs V B P) {p q : PId k} (hpq : p ≠ q) :
    Disjoint (P.parSet regs p) (P.parSet regs q) := by
  have hd : ∀ a b : Atom k, (a = .pr p ∨ a = .sb p ∨ a = .po p) →
      (b = .pr q ∨ b = .sb q ∨ b = .po q) → Disjoint (P.atomSet regs a) (P.atomSet regs b) := by
    rintro a b ha hb
    refine h.atom_disj a b ?_
    rintro rfl
    rcases ha with rfl | rfl | rfl <;> rcases hb with h' | h' | h' <;> cases h' <;> exact hpq rfl
  have e : ∀ r : PId k, P.parSet regs r =
      P.atomSet regs (.pr r) ∪ P.atomSet regs (.sb r) ∪ P.atomSet regs (.po r) := by
    intro r
    rw [Phys.atomSet_pr, Phys.atomSet_sb, Phys.atomSet_po]
    rfl
  rw [e, e]
  refine Disjoint.union_left (Disjoint.union_left ?_ ?_) ?_ <;>
    refine Disjoint.union_right (Disjoint.union_right ?_ ?_) ?_ <;>
    exact hd _ _ (by simp) (by simp)

theorem stat_parSet (h : PhysValid regs V B P) (x : Fin k) (p : PId k) :
    Disjoint (chartSet regs (P.stat x)) (P.parSet regs p) := by
  have hd : ∀ b : Atom k, (b = .pr p ∨ b = .sb p ∨ b = .po p) →
      Disjoint (P.atomSet regs (.st x)) (P.atomSet regs b) := fun b hb =>
    h.atom_disj _ b (by rcases hb with rfl | rfl | rfl <;> simp)
  have e : P.parSet regs p =
      P.atomSet regs (.pr p) ∪ P.atomSet regs (.sb p) ∪ P.atomSet regs (.po p) := by
    rw [Phys.atomSet_pr, Phys.atomSet_sb, Phys.atomSet_po]
    rfl
  rw [e, ← Phys.atomSet_st]
  exact Disjoint.union_right (Disjoint.union_right (hd _ (by simp)) (hd _ (by simp)))
    (hd _ (by simp))

theorem bank_parSet (h : PhysValid regs V B P) (p : PId k) :
    Disjoint (chartSet regs P.bank) (P.parSet regs p) := by
  have e : P.parSet regs p =
      P.atomSet regs (.pr p) ∪ P.atomSet regs (.sb p) ∪ P.atomSet regs (.po p) := by
    rw [Phys.atomSet_pr, Phys.atomSet_sb, Phys.atomSet_po]
    rfl
  rw [e]
  exact Disjoint.union_right (Disjoint.union_right (h.bank_disj _) (h.bank_disj _))
    (h.bank_disj _)

/-- **Refining the parents keeps the state valid.** Replace the three parts of every parent by
new valid charts on a longer register file, with the same cake per parent and pairwise disjoint
parts. -/
theorem refine (h : PhysValid regs V B P) (hp : regs <+: regs') {P' : Phys n k}
    (hbank : P'.bank = P.bank) (hstat : P'.stat = P.stat)
    (hpre : ∀ p, ChartValid regs' V B (P'.pre p)) (hsub : ∀ p, ChartValid regs' V B (P'.sub p))
    (hpost : ∀ p, ChartValid regs' V B (P'.post p))
    (hpar : ∀ p, P'.parSet regs' p = P.parSet regs p)
    (hd : ∀ p, Disjoint (chartSet regs' (P'.pre p)) (chartSet regs' (P'.sub p)) ∧
      Disjoint (chartSet regs' (P'.pre p)) (chartSet regs' (P'.post p)) ∧
      Disjoint (chartSet regs' (P'.sub p)) (chartSet regs' (P'.post p))) :
    PhysValid regs' V B P' := by
  have h' := h.of_isPrefix hp
  have hst : ∀ x, P'.atomSet regs' (.st x) = P.atomSet regs (.st x) := fun x => by
    rw [← h.atomSet_of_isPrefix hp]
    simp only [Phys.atomSet, Phys.atomSegs, hstat]
  have hbk : chartSet regs' P'.bank = chartSet regs P.bank := by
    rw [hbank, h.bank_valid.chartSet_of_isPrefix hp]
  have hsubset : ∀ p, ∀ a : Atom k, (a = .pr p ∨ a = .sb p ∨ a = .po p) →
      P'.atomSet regs' a ⊆ P.parSet regs p := by
    intro p a ha
    rw [← hpar p]
    rcases ha with rfl | rfl | rfl
    · exact (atomSet_subset_parSet p).1
    · exact (atomSet_subset_parSet p).2.1
    · exact (atomSet_subset_parSet p).2.2
  refine ⟨hbank ▸ h'.bank_valid, hpre, hsub, hpost, fun x => ?_, ?_, ?_⟩
  · rw [hstat]
    exact h'.stat_valid x
  · intro a b hab
    cases a with
    | st x =>
      cases b with
      | st y => rw [hst, hst]; exact h.atom_disj _ _ hab
      | pr q => rw [hst, Phys.atomSet_st]; exact (h.stat_parSet x q).mono_right (hsubset q _ (by simp))
      | sb q => rw [hst, Phys.atomSet_st]; exact (h.stat_parSet x q).mono_right (hsubset q _ (by simp))
      | po q => rw [hst, Phys.atomSet_st]; exact (h.stat_parSet x q).mono_right (hsubset q _ (by simp))
    | pr p =>
      cases b with
      | st y => rw [hst, Phys.atomSet_st]; exact ((h.stat_parSet y p).mono_right (hsubset p _ (by simp))).symm
      | pr q =>
        have hpq : p ≠ q := fun e => hab (by rw [e])
        exact (h.parSet_disj hpq).mono (hsubset p _ (by simp)) (hsubset q _ (by simp))
      | sb q =>
        by_cases hpq : p = q
        · subst hpq; rw [Phys.atomSet_pr, Phys.atomSet_sb]; exact (hd p).1
        · exact (h.parSet_disj hpq).mono (hsubset p _ (by simp)) (hsubset q _ (by simp))
      | po q =>
        by_cases hpq : p = q
        · subst hpq; rw [Phys.atomSet_pr, Phys.atomSet_po]; exact (hd p).2.1
        · exact (h.parSet_disj hpq).mono (hsubset p _ (by simp)) (hsubset q _ (by simp))
    | sb p =>
      cases b with
      | st y => rw [hst, Phys.atomSet_st]; exact ((h.stat_parSet y p).mono_right (hsubset p _ (by simp))).symm
      | pr q =>
        by_cases hpq : p = q
        · subst hpq; rw [Phys.atomSet_pr, Phys.atomSet_sb]; exact (hd p).1.symm
        · exact (h.parSet_disj hpq).mono (hsubset p _ (by simp)) (hsubset q _ (by simp))
      | sb q =>
        have hpq : p ≠ q := fun e => hab (by rw [e])
        exact (h.parSet_disj hpq).mono (hsubset p _ (by simp)) (hsubset q _ (by simp))
      | po q =>
        by_cases hpq : p = q
        · subst hpq; rw [Phys.atomSet_sb, Phys.atomSet_po]; exact (hd p).2.2
        · exact (h.parSet_disj hpq).mono (hsubset p _ (by simp)) (hsubset q _ (by simp))
    | po p =>
      cases b with
      | st y => rw [hst, Phys.atomSet_st]; exact ((h.stat_parSet y p).mono_right (hsubset p _ (by simp))).symm
      | pr q =>
        by_cases hpq : p = q
        · subst hpq; rw [Phys.atomSet_pr, Phys.atomSet_po]; exact (hd p).2.1.symm
        · exact (h.parSet_disj hpq).mono (hsubset p _ (by simp)) (hsubset q _ (by simp))
      | sb q =>
        by_cases hpq : p = q
        · subst hpq; rw [Phys.atomSet_sb, Phys.atomSet_po]; exact (hd p).2.2.symm
        · exact (h.parSet_disj hpq).mono (hsubset p _ (by simp)) (hsubset q _ (by simp))
      | po q =>
        have hpq : p ≠ q := fun e => hab (by rw [e])
        exact (h.parSet_disj hpq).mono (hsubset p _ (by simp)) (hsubset q _ (by simp))
  · intro a
    rw [hbk]
    cases a with
    | st x => rw [hst]; exact h.bank_disj _
    | pr q => exact (h.bank_parSet q).mono_right (hsubset q _ (by simp))
    | sb q => exact (h.bank_parSet q).mono_right (hsubset q _ (by simp))
    | po q => exact (h.bank_parSet q).mono_right (hsubset q _ (by simp))

/-- The value of a whole parent is the value of its cake. -/
theorem pv_eq (h : PhysValid regs V B P) (v : CakeValuation) (p : PId k) :
    P.pv regs v p = v.val (P.parSet regs p) := by
  have h1 := h.atom_disj (.pr p) (.sb p) (by simp)
  have h2 := h.atom_disj (.pr p) (.po p) (by simp)
  have h3 := h.atom_disj (.sb p) (.po p) (by simp)
  simp only [Phys.atomSet_pr, Phys.atomSet_sb, Phys.atomSet_po] at h1 h2 h3
  unfold Phys.pv Phys.parSet
  rw [v.val_union_disjoint (Disjoint.union_left h2 h3) (h.post_valid p).measurableSet,
    v.val_union_disjoint h1 (h.sub_valid p).measurableSet]

theorem pv_refine {P' : Phys n k} (h : PhysValid regs V B P) (h' : PhysValid regs' V B P')
    (hpar : ∀ p, P'.parSet regs' p = P.parSet regs p) (v : CakeValuation) (p : PId k) :
    P'.pv regs' v p = P.pv regs v p := by
  rw [h.pv_eq, h'.pv_eq, hpar]

theorem pv_nonneg (P : Phys n k) (regs : List ℝ) (v : CakeValuation) (p : PId k) :
    0 ≤ P.pv regs v p := by
  unfold Phys.pv
  have := v.val_nonneg (chartSet regs (P.pre p))
  have := v.val_nonneg (chartSet regs (P.sub p))
  have := v.val_nonneg (chartSet regs (P.post p))
  linarith

theorem sv_le_pv (P : Phys n k) (regs : List ℝ) (v : CakeValuation) (p : PId k) :
    P.sv regs v p ≤ P.pv regs v p := by
  unfold Phys.pv Phys.sv
  have := v.val_nonneg (chartSet regs (P.pre p))
  have := v.val_nonneg (chartSet regs (P.post p))
  linarith

end PhysValid

theorem length_bankChart (P : Phys n k) (L : Lay k) :
    (P.bankChart L).length = P.bank.length + (L.banked.map fun p => (P.sub p).length).sum := by
  rw [Phys.bankChart, List.length_append, List.length_flatMap]

/-! ### The labels as charts

Every part of the physical state is a chart for the group. So, every label is a chart as well,
namely its static part followed by the parts it holds (`Phys.bundleChart`), and the bank of a
layout is a chart (`Phys.bankChart`). The stage that follows the financing step reads these
charts, and it needs to know how many segments they have. Since the parts only move between the
labels and the bank, the bank and the labels of every layout together have exactly the segments of
the physical state (`Phys.length_layout`) and cover exactly its cake (`Phys.cover_layout`). -/

namespace Phys

variable (P : Phys n k)

/-- The chart of an atom. -/
def atomChart : Atom k → Chart n
  | .st ℓ => P.stat ℓ
  | .pr p => P.pre p
  | .sb p => P.sub p
  | .po p => P.post p

/-- The chart of label `x` in the layout `L`: its static part, then the parts it holds. -/
def bundleChart (L : Lay k) (x : Fin k) : Chart n := (L.atoms x).flatMap P.atomChart

/-- The segments of the three parts of a parent. -/
def parLen (p : PId k) : ℕ := (P.pre p).length + (P.sub p).length + (P.post p).length

/-- The segments of the bank and of the parents, i.e., of every part except the static ones. -/
def partSegs : ℕ := P.bank.length + ∑ p, P.parLen p

/-- The segments of the whole physical state. -/
def totalSegs : ℕ := P.bank.length + (∑ x, (P.stat x).length) +
  ∑ p, ((P.pre p).length + (P.sub p).length + (P.post p).length)

/-- The cake of the whole physical state. -/
def cake (regs : List ℝ) : Set ℝ :=
  (⋃ x, chartSet regs (P.stat x)) ∪ chartSet regs P.bank ∪ ⋃ p, P.parSet regs p

theorem partSegs_eq : P.partSegs =
    P.bank.length + ∑ p, ((P.pre p).length + (P.sub p).length + (P.post p).length) := rfl

theorem totalSegs_eq : P.totalSegs = (∑ x, (P.stat x).length) + P.partSegs := by
  unfold totalSegs partSegs parLen
  ring

variable {P} {regs : List ℝ} {B : Finset (Fin n)}

theorem chartSegs_bundleChart (L : Lay k) (x : Fin k) :
    chartSegs (P.bundleChart L x) = P.bundle L x := by
  unfold chartSegs bundleChart bundle
  rw [List.map_flatMap]
  congr 1
  funext a
  cases a <;> rfl

theorem chartSet_bundleChart (L : Lay k) (x : Fin k) :
    chartSet regs (P.bundleChart L x) = evalBundle regs (P.bundle L x) := by
  rw [← chartSegs_bundleChart, evalBundle_chartSegs]

theorem chartSet_atomChart (a : Atom k) : chartSet regs (P.atomChart a) = P.atomSet regs a := by
  cases a
  · exact (atomSet_st _).symm
  · exact (atomSet_pr _).symm
  · exact (atomSet_sb _).symm
  · exact (atomSet_po _).symm

/-- The static part of a label comes first in its chart. -/
theorem stat_prefix_bundleChart (L : Lay k) (x : Fin k) : P.stat x <+: P.bundleChart L x := by
  unfold bundleChart Lay.atoms
  rw [List.cons_append, List.flatMap_cons]
  exact List.prefix_append _ _

/-- The segments of a label: its static part, the `pre` and `post` parts of the parents it holds,
and the `sub` parts it holds. -/
theorem length_bundleChart (L : Lay k) (x : Fin k) :
    (P.bundleChart L x).length = (P.stat x).length +
      (∑ p, if L.ph p = x then (P.pre p).length + (P.post p).length else 0) +
      ∑ p, if L.sh p = some x then (P.sub p).length else 0 := by
  rw [bundleChart, List.length_flatMap, Lay.atoms, List.map_append, List.sum_append, List.map_cons,
    List.sum_cons, List.map_flatMap, List.flatMap_def, List.sum_flatten, List.map_map,
    List.map_map]
  congr 1
  congr 1
  · rw [← sum_filter_allP (fun p => L.ph p = x)]
    congr 1
  · rw [← sum_filter_allP (fun p => L.sh p = some x)]
    congr 1

/-- The segments of the bank of a layout: the old bank and the `sub` parts withdrawn into it. -/
theorem length_bankChart' (L : Lay k) :
    (P.bankChart L).length = P.bank.length + ∑ p, if L.sh p = none then (P.sub p).length else 0 := by
  rw [length_bankChart, Lay.banked, sum_filter_allP (fun p => L.sh p = none)]

theorem ite_none_add_sum (o : Option (Fin k)) (b : ℕ) :
    ((if o = none then b else 0) + ∑ x, if o = some x then b else 0) = b := by
  cases o with
  | none => simp
  | some y => simp

/-- **The segments of a layout.** The bank and the labels of every layout together have the
segments of the whole physical state. -/
theorem length_layout (L : Lay k) :
    (P.bankChart L).length + ∑ x, (P.bundleChart L x).length = P.totalSegs := by
  have h1 : ∀ x, (P.bundleChart L x).length = (P.stat x).length +
      ∑ p, ((if L.ph p = x then (P.pre p).length + (P.post p).length else 0) +
        if L.sh p = some x then (P.sub p).length else 0) := fun x => by
    rw [length_bundleChart, Finset.sum_add_distrib, add_assoc]
  have h2 : ∀ p, (if L.sh p = none then (P.sub p).length else 0) +
      ∑ x, ((if L.ph p = x then (P.pre p).length + (P.post p).length else 0) +
        if L.sh p = some x then (P.sub p).length else 0) =
      (P.pre p).length + (P.sub p).length + (P.post p).length := fun p => by
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq]
    have := ite_none_add_sum (L.sh p) (P.sub p).length
    simp only [Finset.mem_univ, ite_true]
    omega
  have h3 := Finset.sum_congr rfl fun p (_ : p ∈ Finset.univ) => h2 p
  rw [Finset.sum_add_distrib, Finset.sum_comm] at h3
  rw [length_bankChart', Finset.sum_congr rfl fun x _ => h1 x, Finset.sum_add_distrib]
  unfold totalSegs
  omega

/-- A label and the bank of a layout together have at most the segments of the label's static part
and of all the other parts. -/
theorem length_bundleChart_add_bankChart (L : Lay k) (x : Fin k) :
    (P.bundleChart L x).length + (P.bankChart L).length ≤ (P.stat x).length + P.partSegs := by
  have key : ∀ p, ((if L.ph p = x then (P.pre p).length + (P.post p).length else 0) +
      (if L.sh p = some x then (P.sub p).length else 0)) +
      (if L.sh p = none then (P.sub p).length else 0) ≤ P.parLen p := by
    intro p
    unfold parLen
    split_ifs with h1 h2 h3 <;> first | omega | simp_all
  have hs := Finset.sum_le_sum fun p (_ : p ∈ Finset.univ) => key p
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hs
  rw [length_bundleChart, length_bankChart']
  unfold partSegs
  omega

theorem length_bankChart_le_partSegs (L : Lay k) : (P.bankChart L).length ≤ P.partSegs := by
  have hs := Finset.sum_le_sum fun p (_ : p ∈ Finset.univ) =>
    (show (if L.sh p = none then (P.sub p).length else 0) ≤ P.parLen p by
      unfold parLen; split_ifs <;> omega)
  rw [length_bankChart']
  unfold partSegs
  omega

theorem sub_add_bank_le (p : PId k) : (P.sub p).length + P.bank.length ≤ P.partSegs := by
  have := Finset.single_le_sum (f := P.parLen) (fun q _ => Nat.zero_le _) (Finset.mem_univ p)
  have h1 : (P.sub p).length ≤ P.parLen p := by unfold parLen; omega
  unfold partSegs
  omega

theorem sub_add_bank_add_sub_le {p q : PId k} (hpq : p ≠ q) :
    (P.sub p).length + (P.bank.length + (P.sub q).length) ≤ P.partSegs := by
  have h := Finset.sum_le_sum_of_subset (f := P.parLen) (Finset.subset_univ {p, q})
  rw [Finset.sum_pair hpq] at h
  have h1 : (P.sub p).length ≤ P.parLen p := by unfold parLen; omega
  have h2 : (P.sub q).length ≤ P.parLen q := by unfold parLen; omega
  unfold partSegs
  omega

/-- **The cake of a layout.** The bank and the labels of every layout together cover the cake of
the whole physical state. -/
theorem cover_layout (L : Lay k) :
    (⋃ x, chartSet regs (P.bundleChart L x)) ∪ chartSet regs (P.bankChart L) = P.cake regs := by
  ext y
  simp only [cake, parSet, Set.mem_union, Set.mem_iUnion, chartSet_bundleChart, evalBundle_bundle,
    chartSet_bankChart, exists_prop]
  constructor
  · rintro (⟨x, a, ha, hy⟩ | hy | ⟨p, -, hy⟩)
    · rcases Lay.mem_atoms.mp ha with rfl | ⟨q, -, rfl | rfl⟩ | ⟨q, -, rfl⟩
      · rw [atomSet_st] at hy; exact Or.inl (Or.inl ⟨x, hy⟩)
      · rw [atomSet_pr] at hy; exact Or.inr ⟨q, Or.inl (Or.inl hy)⟩
      · rw [atomSet_po] at hy; exact Or.inr ⟨q, Or.inr hy⟩
      · rw [atomSet_sb] at hy; exact Or.inr ⟨q, Or.inl (Or.inr hy)⟩
    · exact Or.inl (Or.inr hy)
    · exact Or.inr ⟨p, Or.inl (Or.inr hy)⟩
  · rintro ((⟨x, hy⟩ | hy) | ⟨p, (hy | hy) | hy⟩)
    · exact Or.inl ⟨x, .st x, Lay.mem_atoms.mpr (Or.inl rfl), by rwa [atomSet_st]⟩
    · exact Or.inr (Or.inl hy)
    · exact Or.inl ⟨L.ph p, .pr p, Lay.mem_atoms.mpr (Or.inr (Or.inl ⟨p, rfl, Or.inl rfl⟩)),
        by rwa [atomSet_pr]⟩
    · rcases hsh : L.sh p with _ | x
      · exact Or.inr (Or.inr ⟨p, Lay.mem_banked.mpr hsh, hy⟩)
      · exact Or.inl ⟨x, .sb p, Lay.mem_atoms.mpr (Or.inr (Or.inr ⟨p, hsh, rfl⟩)),
          by rwa [atomSet_sb]⟩
    · exact Or.inl ⟨L.ph p, .po p, Lay.mem_atoms.mpr (Or.inr (Or.inl ⟨p, rfl, Or.inr rfl⟩)),
        by rwa [atomSet_po]⟩

end Phys

namespace PhysValid

variable {P : Phys n k} {regs : List ℝ} {B : Finset (Fin n)}

theorem atomChart_valid (h : PhysValid regs V B P) (a : Atom k) :
    ChartValid regs V B (P.atomChart a) := by
  cases a
  exacts [h.stat_valid _, h.pre_valid _, h.sub_valid _, h.post_valid _]

/-- The label charts of a layout are valid charts. -/
theorem bundleChart_valid (h : PhysValid regs V B P) (L : Lay k) (x : Fin k) :
    ChartValid regs V B (P.bundleChart L x) :=
  chartValid_flatMap (fun a _ => h.atomChart_valid a)
    ((L.nodup_atoms x).imp fun {a b} hab => by
      rw [Phys.chartSet_atomChart, Phys.chartSet_atomChart]
      exact h.atom_disj a b hab)

theorem disjoint_bundleCharts (h : PhysValid regs V B P) (L : Lay k) {x y : Fin k} (hxy : x ≠ y) :
    Disjoint (chartSet regs (P.bundleChart L x)) (chartSet regs (P.bundleChart L y)) := by
  rw [Phys.chartSet_bundleChart, Phys.chartSet_bundleChart]
  exact h.disjoint_bundles L hxy

theorem disjoint_bundleChart_bankChart (h : PhysValid regs V B P) (L : Lay k) (x : Fin k) :
    Disjoint (chartSet regs (P.bundleChart L x)) (chartSet regs (P.bankChart L)) := by
  rw [Phys.chartSet_bundleChart]
  exact h.disjoint_bundle_bankChart L x

end PhysValid

/-- The state of a layout `L`, with the open graph `G` and the matching `M`. -/
def layState (P : Phys n k) (L : Lay k) (G : Finset (Fin k × Fin k)) (M : Equiv.Perm (Fin k)) :
    ChartStageState n k :=
  ⟨P.bankChart L, P.bundleChart L, G, M⟩

theorem layState_toStageState (P : Phys n k) (L : Lay k) (G : Finset (Fin k × Fin k))
    (M : Equiv.Perm (Fin k)) : (layState P L G M).toStageState = ⟨P.bankChart L, P.bundle L, G, M⟩ := by
  simp only [layState, ChartStageState.toStageState, Phys.chartSegs_bundleChart]

/-- How the refined physical state `P` in `regs'` comes from the entry state `P₀` in `regs`: the
same bank and static parts, every parent with the same cake, and at most `k + 4` more segments in
the other parts. -/
structure RefLink (regs regs' : List ℝ) (P₀ P : Phys n k) : Prop where
  bank_eq : P.bank = P₀.bank
  stat_eq : P.stat = P₀.stat
  par_eq : ∀ p, P.parSet regs' p = P₀.parSet regs p
  part_le : P.partSegs ≤ P₀.partSegs + k + 4

/-- **A state after the financing step, as charts.** Compared with the entry state `P₀` in `regs`,
the state `st` in `regs'` has valid charts for the group `B`, its labels are pairwise disjoint and
disjoint from the bank, every label starts with its static part, and the labels and the bank cover
exactly the cake of `P₀`. Its charts have at most `Δ` more segments than `P₀` in total, and every
label has, together with the bank, at most `Δ` more segments than its static part and the other
parts of `P₀`. -/
structure ChartStOK (regs regs' : List ℝ) (V : Fin n → CakeValuation) (B : Finset (Fin n))
    (P₀ : Phys n k) (Δ : ℕ) (st : ChartStageState n k) : Prop where
  bank_valid : ChartValid regs' V B st.bank
  lab_valid : ∀ x, ChartValid regs' V B (st.labCh x)
  lab_disj : ∀ x x', x ≠ x' →
    Disjoint (chartSet regs' (st.labCh x)) (chartSet regs' (st.labCh x'))
  lab_bank : ∀ x, Disjoint (chartSet regs' (st.labCh x)) (chartSet regs' st.bank)
  stat_prefix : ∀ x, P₀.stat x <+: st.labCh x
  stat_sub : ∀ x, chartSet regs (P₀.stat x) ⊆ chartSet regs' (st.labCh x)
  cover : (⋃ x, chartSet regs' (st.labCh x)) ∪ chartSet regs' st.bank = P₀.cake regs
  len_sum : st.bank.length + ∑ x, (st.labCh x).length ≤ P₀.totalSegs + Δ
  lab_len : ∀ x, (st.labCh x).length + st.bank.length ≤ (P₀.stat x).length + P₀.partSegs + Δ
  bank_len : st.bank.length ≤ P₀.partSegs + Δ

section ChartStates

variable {regs regsT regs₁ regs' : List ℝ} {B : Finset (Fin n)} {P₀ P : Phys n k} {Δ : ℕ}
  {st : ChartStageState n k}

/-- **The states of the layouts of the refined state.** -/
theorem layState_ok (hP₀ : PhysValid regs V B P₀) (hP : PhysValid regsT V B P)
    (hl : RefLink regs regsT P₀ P) (hpT : regs <+: regsT) (hp : regsT <+: regs') (L : Lay k)
    (G : Finset (Fin k × Fin k)) (M : Equiv.Perm (Fin k)) :
    ChartStOK regs regs' V B P₀ (k + 4) (layState P L G M) := by
  have hb := hP.bankChart_valid L
  have hlv := fun x => hP.bundleChart_valid L x
  have eb : chartSet regs' (P.bankChart L) = chartSet regsT (P.bankChart L) :=
    hb.chartSet_of_isPrefix hp
  have el : ∀ x, chartSet regs' (P.bundleChart L x) = chartSet regsT (P.bundleChart L x) :=
    fun x => (hlv x).chartSet_of_isPrefix hp
  have hsum := Phys.length_layout (P := P) L
  have htot : P.totalSegs ≤ P₀.totalSegs + (k + 4) := by
    rw [Phys.totalSegs_eq, Phys.totalSegs_eq, hl.stat_eq]
    have := hl.part_le
    omega
  refine ⟨hb.of_isPrefix hp, fun x => (hlv x).of_isPrefix hp, fun x x' hxx => ?_, fun x => ?_,
    fun x => ?_, fun x => ?_, ?_, ?_, fun x => ?_, ?_⟩
  · show Disjoint (chartSet regs' (P.bundleChart L x)) (chartSet regs' (P.bundleChart L x'))
    rw [el, el]
    exact hP.disjoint_bundleCharts L hxx
  · show Disjoint (chartSet regs' (P.bundleChart L x)) (chartSet regs' (P.bankChart L))
    rw [el, eb]
    exact hP.disjoint_bundleChart_bankChart L x
  · show P₀.stat x <+: P.bundleChart L x
    rw [← hl.stat_eq]
    exact Phys.stat_prefix_bundleChart L x
  · show chartSet regs (P₀.stat x) ⊆ chartSet regs' (P.bundleChart L x)
    rw [← (hP₀.stat_valid x).chartSet_of_isPrefix (hpT.trans hp), ← hl.stat_eq]
    exact chartSet_mono (Phys.stat_prefix_bundleChart L x).sublist
  · show (⋃ x, chartSet regs' (P.bundleChart L x)) ∪ chartSet regs' (P.bankChart L) = _
    simp only [el, eb]
    rw [Phys.cover_layout]
    unfold Phys.cake
    rw [hl.stat_eq, hl.bank_eq, hP₀.bank_valid.chartSet_of_isPrefix hpT]
    simp only [hl.par_eq, fun x => (hP₀.stat_valid x).chartSet_of_isPrefix hpT]
  · show (P.bankChart L).length + ∑ x, (P.bundleChart L x).length ≤ P₀.totalSegs + (k + 4)
    omega
  · show (P.bundleChart L x).length + (P.bankChart L).length ≤
      (P₀.stat x).length + P₀.partSegs + (k + 4)
    have := Phys.length_bundleChart_add_bankChart (P := P) L x
    rw [hl.stat_eq] at this
    have := hl.part_le
    omega
  · show (P.bankChart L).length ≤ P₀.partSegs + (k + 4)
    have := Phys.length_bankChart_le_partSegs (P := P) L
    have := hl.part_le
    omega

namespace ChartStOK

theorem weaken (h : ChartStOK regs regs₁ V B P₀ Δ st) {Δ' : ℕ} (hΔ : Δ ≤ Δ') :
    ChartStOK regs regs₁ V B P₀ Δ' st :=
  ⟨h.bank_valid, h.lab_valid, h.lab_disj, h.lab_bank, h.stat_prefix, h.stat_sub, h.cover,
    by have := h.len_sum; omega, fun x => by have := h.lab_len x; omega,
    by have := h.bank_len; omega⟩

/-- Prefix stability. -/
theorem mono (h : ChartStOK regs regs₁ V B P₀ Δ st) (hp : regs₁ <+: regs') :
    ChartStOK regs regs' V B P₀ Δ st := by
  have eb := h.bank_valid.chartSet_of_isPrefix hp
  have el := fun x => (h.lab_valid x).chartSet_of_isPrefix hp
  refine ⟨h.bank_valid.of_isPrefix hp, fun x => (h.lab_valid x).of_isPrefix hp,
    fun x x' hx => ?_, fun x => ?_, h.stat_prefix, fun x => ?_, ?_, h.len_sum, h.lab_len,
    h.bank_len⟩
  · rw [el, el]; exact h.lab_disj x x' hx
  · rw [el, eb]; exact h.lab_bank x
  · rw [el]; exact h.stat_sub x
  · simp only [el, eb]; exact h.cover

/-- **Paying the slacks keeps the state a chart state.** If the slacks are paid from the bank of
`st`, the new state `st'` has at most `2 k` more segments. -/
theorem retire {buyer : Fin k → Fin n} {st' : ChartStageState n k}
    (h : ChartStOK regs regs₁ V (grpSet buyer) P₀ Δ st)
    (hR : ChartRetired regs₁ regs' V buyer st st')
    (hbv : ChartValid regs' V (grpSet buyer) st'.bank)
    (hbsub : chartSet regs' st'.bank ⊆ chartSet regs₁ st.bank) :
    ChartStOK regs regs' V (grpSet buyer) P₀ (Δ + 2 * k) st' := by
  have hlen : ∀ x, (st'.labCh x).length + st'.bank.length ≤
      (st.labCh x).length + st.bank.length + 2 * k := by
    intro x
    have h1 := hR.len_sum
    have h2 : ∑ y ∈ Finset.univ.erase x, (st.labCh y).length ≤
        ∑ y ∈ Finset.univ.erase x, (st'.labCh y).length :=
      Finset.sum_le_sum fun y _ => (hR.lab_prefix y).length_le
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ x)] at h1
    omega
  refine ⟨hbv, hR.lab_valid, hR.lab_disj, hR.lab_bank,
    fun x => (h.stat_prefix x).trans (hR.lab_prefix x),
    fun x => (h.stat_sub x).trans (hR.lab_ge x), ?_, ?_, fun x => ?_, ?_⟩
  · rw [← h.cover]
    apply Set.Subset.antisymm
    · refine Set.union_subset (Set.iUnion_subset fun x => (hR.lab_le x).trans ?_)
        (hbsub.trans Set.subset_union_right)
      exact Set.union_subset_union (Set.subset_iUnion (fun x => chartSet regs₁ (st.labCh x)) x)
        le_rfl
    · refine Set.union_subset (Set.iUnion_subset fun x => ?_) hR.cover
      exact (hR.lab_ge x).trans (Set.subset_union_of_subset_left
        (Set.subset_iUnion (fun x => chartSet regs' (st'.labCh x)) x) _)
  · have := hR.len_sum
    have := h.len_sum
    omega
  · have := hlen x
    have := h.lab_len x
    omega
  · have := hR.bank_len
    have := h.bank_len
    omega

/-- Every label lies in its static part, the bank and the parents of the entry state. -/
theorem lab_le (h : ChartStOK regs regs' V B P₀ Δ st) (x : Fin k) :
    chartSet regs' (st.labCh x) ⊆
      chartSet regs (P₀.stat x) ∪ (chartSet regs P₀.bank ∪ ⋃ p, P₀.parSet regs p) := by
  intro y hy
  have hc : y ∈ P₀.cake regs := h.cover ▸ Or.inl (Set.mem_iUnion.mpr ⟨x, hy⟩)
  rcases hc with (hc | hc) | hc
  · obtain ⟨z, hz⟩ := Set.mem_iUnion.mp hc
    by_cases hzx : z = x
    · subst hzx; exact Or.inl hz
    · exact absurd (h.stat_sub z hz)
        (Set.disjoint_left.mp (h.lab_disj x z (Ne.symm hzx)) hy)
  · exact Or.inr (Or.inl hc)
  · exact Or.inr (Or.inr hc)

/-- The bank lies in the bank and the parents of the entry state. -/
theorem bank_le (h : ChartStOK regs regs' V B P₀ Δ st) :
    chartSet regs' st.bank ⊆ chartSet regs P₀.bank ∪ ⋃ p, P₀.parSet regs p := by
  intro y hy
  have hc : y ∈ P₀.cake regs := h.cover ▸ Or.inr hy
  rcases hc with (hc | hc) | hc
  · obtain ⟨z, hz⟩ := Set.mem_iUnion.mp hc
    exact absurd hy (Set.disjoint_left.mp (h.lab_bank z) (h.stat_sub z hz))
  · exact Or.inl hc
  · exact Or.inr hc

end ChartStOK

end ChartStates

/-! ### The layouts of the trials of Proposition 1

Every label `m` has one movable parent `mov m`, held whole at `m` in the starting layout. A trial
puts the `pre` and `post` parts of `mov (ρ x)` and the `sub` part of `mov (τ x)` on label `x`. -/

/-- The trial layout. -/
def trialLay (L : Lay k) (mov : Fin k → PId k) (ρ τ : Equiv.Perm (Fin k)) : Lay k where
  ph := fun p => match (List.finRange k).find? (fun m => decide (mov m = p)) with
    | some m => ρ.symm m
    | none => L.ph p
  sh := fun p => match (List.finRange k).find? (fun m => decide (mov m = p)) with
    | some m => some (τ.symm m)
    | none => L.sh p

theorem find_mov {mov : Fin k → PId k} (hinj : Function.Injective mov) (m : Fin k) :
    (List.finRange k).find? (fun m' => decide (mov m' = mov m)) = some m := by
  rw [List.find?_eq_some_iff_getElem]
  refine ⟨by simp, m.val, by simp, by simp, fun j hj => ?_⟩
  simp only [List.getElem_finRange, Bool.not_eq_true', decide_eq_false_iff_not]
  intro e
  have := congrArg Fin.val (hinj e)
  simp at this
  omega

theorem find_mov_none {mov : Fin k → PId k} {p : PId k} (hp : ∀ m, mov m ≠ p) :
    (List.finRange k).find? (fun m' => decide (mov m' = p)) = none := by
  rw [List.find?_eq_none]
  intro m _
  simpa using hp m

section TrialValues

variable {P : Phys n k} {regs : List ℝ} {B : Finset (Fin n)}

/-- **The value of a label in a trial.** -/
theorem val_trialLay (h : PhysValid regs V B P) (v : CakeValuation) {L : Lay k}
    {mov : Fin k → PId k} (hinj : Function.Injective mov)
    (hL : ∀ m, L.ph (mov m) = m ∧ L.sh (mov m) = some m) (ρ τ : Equiv.Perm (Fin k)) (x : Fin k) :
    v.val (evalBundle regs (P.bundle (trialLay L mov ρ τ) x)) =
      v.val (evalBundle regs (P.bundle L x)) - P.pv regs v (mov x) +
        (P.pv regs v (mov (ρ x)) - P.sv regs v (mov (ρ x))) + P.sv regs v (mov (τ x)) := by
  rw [Phys.val_bundle_sub h v L (trialLay L mov ρ τ) x]
  have hsum := Fintype.sum_of_injective mov hinj
    (fun m => (if ρ.symm m = x then P.pv regs v (mov m) - P.sv regs v (mov m) else 0) +
      (if τ.symm m = x then P.sv regs v (mov m) else 0) -
      (if m = x then P.pv regs v (mov m) else 0))
    (fun p => P.contrib regs v (trialLay L mov ρ τ) p x - P.contrib regs v L p x)
    (fun p hp => by
      have hp' : ∀ m, mov m ≠ p := fun m e => hp ⟨m, e⟩
      have e1 : (trialLay L mov ρ τ).ph p = L.ph p := by
        simp only [trialLay, find_mov_none hp']
      have e2 : (trialLay L mov ρ τ).sh p = L.sh p := by
        simp only [trialLay, find_mov_none hp']
      simp [Phys.contrib, e1, e2])
    (fun m => by
      have e1 : (trialLay L mov ρ τ).ph (mov m) = ρ.symm m := by
        simp only [trialLay, find_mov hinj]
      have e2 : (trialLay L mov ρ τ).sh (mov m) = some (τ.symm m) := by
        simp only [trialLay, find_mov hinj]
      rw [Phys.contrib_whole (hL m).1 (hL m).2]
      simp only [Phys.contrib, e1, e2, Option.some.injEq, Phys.pv, Phys.sv]
      split_ifs <;> ring)
  rw [← hsum, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq',
    Phys.sum_ite_perm ρ.symm, Phys.sum_ite_perm τ.symm]
  simp only [Finset.mem_univ, ite_true, Equiv.symm_symm]
  ring

end TrialValues

end LayoutValues

/-! ## The anchor (lines 648–650)

Row `i` marks when `D_i > t b_i`. In raw values this reads `t v_i(B) < D_i u_i`, where
`u_i = v_i(U)`. Each marking row marks `K D_i u_i` in the anchor parent with one cut, and we keep
the latest mark in chart order with one comparison. -/

/-- One step of the anchor marks. -/
def anchorStep (Cw : Chart n) (buyer : Fin k → Fin n) (tR KR : Reg) (bR uR DR : Fin k → Reg)
    (acc : Option (ChartPos × Fin k)) (i : Fin k) : ProgM n (Option (ChartPos × Fin k)) := do
  let lhs ← emitMul tR (bR i)
  let du ← emitMul (DR i) (uR i)
  let mk ← emitLt lhs du
  if mk then do
    let tgt ← emitMul KR du
    let pos ← markChartAtTargetM Cw (buyer i) tgt
    match acc with
    | none => pure (some (pos, i))
    | some (bp, bi) => do
      let le ← cmpChartPosM bp pos
      if le then pure (some (pos, i)) else pure (some (bp, bi))
  else pure acc

/-- **The anchor marks**: the latest mark of `K D_i u_i` in the anchor parent among the marking
rows, and its last marker. -/
def anchorMarksM (Cw : Chart n) (buyer : Fin k → Fin n) (tR KR : Reg) (bR uR DR : Fin k → Reg) :
    ProgM n (Option (ChartPos × Fin k)) :=
  (List.finRange k).foldlM (anchorStep Cw buyer tR KR bR uR DR) none

section Anchor

variable {regs : List ℝ} {B : Finset (Fin n)} {Cw : Chart n} {buyer : Fin k → Fin n}
  {tR KR : Reg} {bR uR DR : Fin k → Reg} {tv Kv : ℝ} {bv uv Dv : Fin k → ℝ}

/-- What the anchor marks establish after the first `m` rows. -/
def AnchorInv (V : Fin n → CakeValuation) (Cw : Chart n) (buyer : Fin k → Fin n) (tv Kv : ℝ)
    (bv uv Dv : Fin k → ℝ) (m : ℕ) (regs' : List ℝ) : Option (ChartPos × Fin k) → Prop
  | none => ∀ i : Fin k, i.val < m → ¬ tv * bv i < Dv i * uv i
  | some (bp, bi) => bi.val < m ∧ tv * bv bi < Dv bi * uv bi ∧ bp.Valid regs' Cw ∧
      (V (buyer bi)).val (prefixSet regs' Cw bp) = Kv * (Dv bi * uv bi) ∧
      ∀ i : Fin k, i.val < m → tv * bv i < Dv i * uv i →
        Kv * (Dv i * uv i) ≤ (V (buyer i)).val (prefixSet regs' Cw bp)

theorem AnchorInv.mono (hC : ChartValid regs V B Cw) {m : ℕ} {regs₁ regs₂ : List ℝ}
    (h₀ : regs <+: regs₁) (hp : regs₁ <+: regs₂) {acc : Option (ChartPos × Fin k)}
    (h : AnchorInv V Cw buyer tv Kv bv uv Dv m regs₁ acc) :
    AnchorInv V Cw buyer tv Kv bv uv Dv m regs₂ acc := by
  match acc, h with
  | none, h => exact h
  | some (bp, bi), ⟨h1, h2, h3, h4, h5⟩ =>
    have hC₁ := hC.of_isPrefix h₀
    have e := hC₁.prefixSet_of_isPrefix h3 hp
    exact ⟨h1, h2, h3.of_isPrefix hC₁ hp, by rw [e]; exact h4, fun i hi hm => by
      rw [e]; exact h5 i hi hm⟩

theorem anchorStep_spec (hC : ChartValid regs V B Cw) (hne : Cw ≠ [])
    (hbuy : ∀ i, buyer i ∈ B) (htR : RegHolds regs tR tv) (hKR : RegHolds regs KR Kv)
    (hb : ∀ i, RegHolds regs (bR i) (bv i)) (hu : ∀ i, RegHolds regs (uR i) (uv i))
    (hD : ∀ i, RegHolds regs (DR i) (Dv i))
    (hfit : ∀ i, tv * bv i < Dv i * uv i →
      0 ≤ Kv * (Dv i * uv i) ∧ Kv * (Dv i * uv i) ≤ (V (buyer i)).val (chartSet regs Cw))
    (i : Fin k) {acc : Option (ChartPos × Fin k)} {regsC : List ℝ} (hpC : regs <+: regsC)
    (hinv : AnchorInv V Cw buyer tv Kv bv uv Dv i.val regsC acc) :
    ProgSpec (anchorStep Cw buyer tR KR bR uR DR acc i) V regsC 1 (6 * Cw.length + 15)
      fun acc' regs' => regs <+: regs' ∧
        AnchorInv V Cw buyer tv Kv bv uv Dv (i.val + 1) regs' acc' := by
  have hold : ∀ {r : Reg} {a : ℝ}, RegHolds regs r a → ∀ {regs'}, regs <+: regs' →
      RegHolds regs' r a := fun h _ hp => h.mono hp
  unfold anchorStep
  refine ProgSpec.bind_sub (emitMul_spec (hold htR hpC).1 (hold (hb i) hpC).1) (Nat.zero_le _)
    (by omega) fun lhs r₁ hp₁ ⟨hl, hlv⟩ => ?_
  have hp₁' := hpC.trans hp₁
  refine ProgSpec.bind_sub (emitMul_spec (hold (hD i) hp₁').1 (hold (hu i) hp₁').1)
    (Nat.zero_le _) (by omega) fun du r₂ hp₂ ⟨hdu, hduv⟩ => ?_
  have hp₂' := hp₁'.trans hp₂
  refine ProgSpec.bind_sub (emitLt_spec (lt_length_of_isPrefix hp₂ hl) hdu) (Nat.zero_le _)
    (by omega) fun mk r₃ _ ⟨hr₃, hmk, hmk'⟩ => ?_
  subst hr₃
  have hlv' : evalReg r₃ lhs = tv * bv i := by
    rw [evalReg_of_isPrefix hp₂ hl, hlv, (hold htR hpC).2, (hold (hb i) hpC).2]
  have hduv' : evalReg r₃ du = Dv i * uv i := by
    rw [hduv, (hold (hD i) hp₁').2, (hold (hu i) hp₁').2]
  have hinv₃ := hinv.mono hC hpC (hp₁.trans hp₂)
  refine ProgSpec.ite' (fun hm => ?_) (fun hm => ProgSpec.pure_le ⟨hp₂', ?_⟩)
  · have hmark : tv * bv i < Dv i * uv i := by rw [← hlv', ← hduv']; exact hmk.mp hm
    obtain ⟨hf0, hf1⟩ := hfit i hmark
    refine ProgSpec.bind_sub (emitMul_spec (hold hKR hp₂').1 hdu) (Nat.zero_le _) (by omega)
      fun tgt r₄ hp₄ ⟨ht, htv⟩ => ?_
    have htv' : evalReg r₄ tgt = Kv * (Dv i * uv i) := by
      rw [htv, (hold hKR hp₂').2, hduv']
    have hp₄' := hp₂'.trans hp₄
    have hC₄ := hC.of_isPrefix hp₄'
    refine ProgSpec.bind_sub (markChartAtTargetM_spec hC₄ hne (hbuy i) ht
        (by rw [htv']; exact hf0) (by rw [htv', hC.chartSet_of_isPrefix hp₄']; exact hf1))
      le_rfl (by omega) fun pos r₅ hp₅ hmp => ?_
    rw [htv'] at hmp
    have hp₅' := hp₄'.trans hp₅
    have hinv₅ := hinv₃.mono hC hp₂' (hp₄.trans hp₅)
    match acc, hinv₅ with
    | none, hinv₅ =>
      refine ProgSpec.pure_le ⟨hp₅', by simp, hmark, hmp.valid, hmp.val_eq, fun i' hi' hm' => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi' with hlt | heq
      · exact absurd hm' (hinv₅ i' hlt)
      · rw [Fin.ext heq, hmp.val_eq]
    | some (bp, bi), ⟨h1, h2, h3, h4, h5⟩ =>
      have hC₅ := hC.of_isPrefix hp₅'
      refine ProgSpec.bind_sub (cmpChartPosM_spec_prefixSet hC₅ h3 hmp.valid) (Nat.zero_le _)
        (by omega) fun le r₆ _ ⟨hr₆, hle, hge⟩ => ?_
      subst hr₆
      refine ProgSpec.ite' (fun hl => ProgSpec.pure_le ⟨hp₅', by simp, hmark, hmp.valid,
        hmp.val_eq, fun i' hi' hm' => ?_⟩) (fun hl => ProgSpec.pure_le ⟨hp₅', by omega, h2, h3, h4,
          fun i' hi' hm' => ?_⟩)
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hi' with hlt | heq
        · exact (h5 i' hlt hm').trans ((hle (by simpa using hl)).2 (buyer i'))
        · rw [Fin.ext heq, hmp.val_eq]
      · have hl' : le = false := by simpa using hl
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi' with hlt | heq
        · exact h5 i' hlt hm'
        · rw [Fin.ext heq, ← hmp.val_eq]
          exact (hge hl').2 (buyer i)
  · have hnm : ¬ tv * bv i < Dv i * uv i := by
      rw [← hlv', ← hduv']; exact fun h => hm (hmk.mpr h)
    match acc, hinv₃ with
    | none, hinv₃ =>
      intro i' hi'
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi' with hlt | heq
      · exact hinv₃ i' hlt
      · rw [Fin.ext heq]; exact hnm
    | some (bp, bi), ⟨h1, h2, h3, h4, h5⟩ =>
      refine ⟨by omega, h2, h3, h4, fun i' hi' hm' => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi' with hlt | heq
      · exact h5 i' hlt hm'
      · exact absurd (by rw [← Fin.ext heq]; exact hm') hnm

/-- **The anchor marks** use at most `k` cuts. -/
theorem anchorMarksM_spec (hC : ChartValid regs V B Cw) (hne : Cw ≠ [])
    (hbuy : ∀ i, buyer i ∈ B) (htR : RegHolds regs tR tv) (hKR : RegHolds regs KR Kv)
    (hb : ∀ i, RegHolds regs (bR i) (bv i)) (hu : ∀ i, RegHolds regs (uR i) (uv i))
    (hD : ∀ i, RegHolds regs (DR i) (Dv i))
    (hfit : ∀ i, tv * bv i < Dv i * uv i →
      0 ≤ Kv * (Dv i * uv i) ∧ Kv * (Dv i * uv i) ≤ (V (buyer i)).val (chartSet regs Cw)) :
    ProgSpec (anchorMarksM Cw buyer tR KR bR uR DR) V regs k (k * (6 * Cw.length + 15))
      fun acc regs' => AnchorInv V Cw buyer tv Kv bv uv Dv k regs' acc := by
  have h := ProgSpec.foldlM (l := List.finRange k) (f := anchorStep Cw buyer tR KR bR uR DR)
    (init := none) (V := V) (regs := regs)
    (fun m acc regs' => regs <+: regs' ∧ AnchorInv V Cw buyer tv Kv bv uv Dv m regs' acc) 1
    (6 * Cw.length + 15) ⟨List.prefix_refl _, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
    fun m hm acc regsC _ ⟨hpC, hinv⟩ => by
      have hget : (List.finRange k)[m] = ⟨m, by simpa using hm⟩ := Fin.ext (by simp)
      rw [hget]
      exact anchorStep_spec hC hne hbuy htR hKR hb hu hD hfit ⟨m, by simpa using hm⟩ hpC hinv
  rw [List.length_finRange, Nat.mul_one] at h
  exact h.weaken fun _ _ _ h' => h'.2

end Anchor

/-! ## The companions (lines 650–652)

In every other parent of the withdrawal layer we cut off a prefix worth `v_{i₀}(A)` to the last
marker, with one cut and `|B| ≤ k` reads. The crop of the anchor parent is the anchor itself. -/

/-- Two charts that partition a chart `C`, the first one worth `tv` to buyer `b`. -/
structure CropOK (regs : List ℝ) (V : Fin n → CakeValuation) (B : Finset (Fin n)) (C : Chart n)
    (b : Fin n) (tv : ℝ) (out : Chart n × Chart n) (regs' : List ℝ) : Prop where
  left_valid : ChartValid regs' V B out.1
  right_valid : ChartValid regs' V B out.2
  disjoint : Disjoint (chartSet regs' out.1) (chartSet regs' out.2)
  union_eq : chartSet regs' out.1 ∪ chartSet regs' out.2 = chartSet regs C
  length_le : out.1.length + out.2.length ≤ C.length + 1
  val_left : (V b).val (chartSet regs' out.1) = tv

theorem CropOK.mono {regs regs' regs'' : List ℝ} {B : Finset (Fin n)} {C : Chart n} {b : Fin n}
    {tv : ℝ} {out : Chart n × Chart n} (h : CropOK regs V B C b tv out regs')
    (hp : regs' <+: regs'') : CropOK regs V B C b tv out regs'' := by
  have e1 := h.left_valid.chartSet_of_isPrefix hp
  have e2 := h.right_valid.chartSet_of_isPrefix hp
  exact ⟨h.left_valid.of_isPrefix hp, h.right_valid.of_isPrefix hp, by rw [e1, e2]; exact h.disjoint,
    by rw [e1, e2]; exact h.union_eq, h.length_le, by rw [e1]; exact h.val_left⟩

/-- The crops of the withdrawal layer: the anchor split `sA` on the anchor label `a₀`, and a cut
companion on every other label. -/
def cropsM (Cw : Fin k → Chart n) (B : Finset (Fin n)) (a₀ : Fin k) (b : Fin n) (tA : Reg)
    (sA : Chart n × Chart n) : ProgM n (Fin k → Chart n × Chart n) :=
  tabulateM k fun ℓ => if ℓ = a₀ then pure sA else cutAndSplitChartM (Cw ℓ) B b tA

theorem cropsM_spec {regs : List ℝ} {B : Finset (Fin n)} {Cw : Fin k → Chart n}
    (hC : ∀ ℓ, ChartValid regs V B (Cw ℓ)) (hne : ∀ ℓ, Cw ℓ ≠ []) {a₀ : Fin k} {b : Fin n}
    (hb : b ∈ B) {tA : Reg} {tv : ℝ} (htA : RegHolds regs tA tv) (ht0 : 0 ≤ tv)
    (hfit : ∀ ℓ, tv ≤ (V b).val (chartSet regs (Cw ℓ))) {sA : Chart n × Chart n}
    (hsA : CropOK regs V B (Cw a₀) b tv sA regs) {m : ℕ} (hm : ∀ ℓ, (Cw ℓ).length ≤ m) :
    ProgSpec (cropsM Cw B a₀ b tA sA) V regs (k * (1 + B.card))
      (k * (6 * m + 2 * B.card + 20)) fun cuts regs' =>
        ∀ ℓ, CropOK regs V B (Cw ℓ) b tv (cuts ℓ) regs' ∧ (ℓ = a₀ → cuts ℓ = sA) := by
  refine (CurrencyProg.tabulateM_specQ (q := 1 + B.card) (op := 6 * m + 2 * B.card + 20)
    (fun ℓ out regs' => CropOK regs V B (Cw ℓ) b tv out regs' ∧ (ℓ = a₀ → out = sA))
    (fun _ _ _ _ hp h => ⟨h.1.mono hp, h.2⟩) fun ℓ regsC hpC => ?_)
  refine ProgSpec.ite' (fun hl => ProgSpec.pure_le ⟨by subst hl; exact hsA.mono hpC,
    fun _ => rfl⟩) (fun hl => ?_)
  have hC' := (hC ℓ).of_isPrefix hpC
  have e := (hC ℓ).chartSet_of_isPrefix hpC
  refine ((cutAndSplitChartM_spec hC' (hne ℓ) hb (htA.mono hpC).1
      (by rw [(htA.mono hpC).2]; exact ht0) (by rw [(htA.mono hpC).2, e]; exact hfit ℓ)).mono
    le_rfl (by have := hm ℓ; omega) fun out regs' hp' hc => ?_)
  rw [(htA.mono hpC).2] at hc
  exact ⟨⟨hc.left_valid, hc.right_valid, hc.disjoint, hc.union_eq.trans e, hc.length_le,
    hc.val_left⟩, fun h' => absurd h' hl⟩

/-! ## Isolating a witness piece (lines 659–661)

A template or spare piece is the cake of a parent between two positions `lo` and `hi`. We split
the parent at `hi` and then the left part at `lo`, which keeps the surrounding prefix and suffix
in the parent and uses at most `2 |B|` reads. -/

/-- Split a chart into the parts before `lo`, between `lo` and `hi`, and after `hi`. -/
def isolateM (C : Chart n) (B : Finset (Fin n)) (lo hi : ChartPos) :
    ProgM n (Chart n × Chart n × Chart n) := do
  let s₁ ← splitChartAtPosM C B hi
  let le ← cmpChartPosM hi lo
  if le then pure (s₁.1, [], s₁.2)
  else do
    let s₂ ← splitChartAtPosM s₁.1 B lo
    pure (s₂.1, s₂.2, s₁.2)

/-- Three charts that partition a chart `C`, the middle one being the cake between `lo` and
`hi`. -/
structure IsoOK (regs : List ℝ) (V : Fin n → CakeValuation) (B : Finset (Fin n)) (C : Chart n)
    (lo hi : ChartPos) (out : Chart n × Chart n × Chart n) (regs' : List ℝ) : Prop where
  pre_valid : ChartValid regs' V B out.1
  sub_valid : ChartValid regs' V B out.2.1
  post_valid : ChartValid regs' V B out.2.2
  pre_sub : Disjoint (chartSet regs' out.1) (chartSet regs' out.2.1)
  pre_post : Disjoint (chartSet regs' out.1) (chartSet regs' out.2.2)
  sub_post : Disjoint (chartSet regs' out.2.1) (chartSet regs' out.2.2)
  union_eq : chartSet regs' out.1 ∪ chartSet regs' out.2.1 ∪ chartSet regs' out.2.2 =
    chartSet regs C
  sub_eq : chartSet regs' out.2.1 = intervalSet regs C lo hi
  length_le : out.1.length + out.2.1.length + out.2.2.length ≤ C.length + 2

theorem IsoOK.mono {regs regs' regs'' : List ℝ} {B : Finset (Fin n)} {C : Chart n}
    {lo hi : ChartPos} {out : Chart n × Chart n × Chart n} (h : IsoOK regs V B C lo hi out regs')
    (hp : regs' <+: regs'') : IsoOK regs V B C lo hi out regs'' := by
  have e1 := h.pre_valid.chartSet_of_isPrefix hp
  have e2 := h.sub_valid.chartSet_of_isPrefix hp
  have e3 := h.post_valid.chartSet_of_isPrefix hp
  exact ⟨h.pre_valid.of_isPrefix hp, h.sub_valid.of_isPrefix hp, h.post_valid.of_isPrefix hp,
    by rw [e1, e2]; exact h.pre_sub, by rw [e1, e3]; exact h.pre_post,
    by rw [e2, e3]; exact h.sub_post, by rw [e1, e2, e3]; exact h.union_eq,
    by rw [e2]; exact h.sub_eq, h.length_le⟩

theorem isolateM_spec {regs : List ℝ} {B : Finset (Fin n)} {C : Chart n} (hC : ChartValid regs V B C)
    {lo hi : ChartPos} (hI : IntervalValid regs C lo hi) :
    ProgSpec (isolateM C B lo hi) V regs (2 * B.card) (4 * B.card + 21) fun out regs' =>
      IsoOK regs V B C lo hi out regs' := by
  obtain ⟨hlo, hhi, hord⟩ := hI
  unfold isolateM
  refine ProgSpec.bind_sub (splitChartAtPosM_spec hC hhi) (by omega) (by omega)
    fun s₁ r₁ hp₁ hs₁ => ?_
  have hlo₁ := hlo.of_isPrefix hC hp₁
  have hhi₁ := hhi.of_isPrefix hC hp₁
  have hC₁ := hC.of_isPrefix hp₁
  refine ProgSpec.bind_sub (cmpChartPosM_spec (V := V) hhi₁.2.1 hlo₁.2.1) (Nat.zero_le _)
    (by omega) fun le r₂ _ ⟨hr₂, hle, hlt⟩ => ?_
  subst hr₂
  refine ProgSpec.ite' (fun hl => ProgSpec.pure_le ?_) (fun hl => ?_)
  · -- `hi` is at or before `lo`: the piece is empty
    have hab : AtOrBefore r₂ hi lo := hle.mp hl
    have hsub : prefixSet regs C hi ⊆ prefixSet regs C lo := by
      rw [← hC.prefixSet_of_isPrefix hhi hp₁, ← hC.prefixSet_of_isPrefix hlo hp₁]
      exact hC₁.prefixSet_mono hhi₁ hab
    have hemp : intervalSet regs C lo hi = ∅ := Set.sdiff_eq_empty.mpr hsub
    refine ⟨hs₁.left_valid, ChartValid.nil, hs₁.right_valid, by simp [chartSet_nil],
      hs₁.disjoint, by simp [chartSet_nil], ?_, by rw [chartSet_nil, hemp], ?_⟩
    · simp only [chartSet_nil, Set.union_empty]
      exact hs₁.union_eq
    · have := hs₁.length_le
      simp only [List.length_nil]
      omega
  · -- `lo` is strictly before `hi`: split the left part at `lo`
    have hsb : StrictBefore r₂ lo hi := hlt.mp (by simpa using hl)
    have hsb₀ : StrictBefore regs lo hi := (strictBefore_of_isPrefix hp₁ hlo.2.1 hhi.2.1).mp hsb
    obtain ⟨hloL, hpre⟩ := hs₁.agree lo hlo hsb₀
    refine ProgSpec.bind_sub (splitChartAtPosM_spec hs₁.left_valid hloL) (by omega) (by omega)
      fun s₂ r₃ hp₃ hs₂ => ProgSpec.pure_le ?_
    have e1 := hs₁.right_valid.chartSet_of_isPrefix hp₃
    have hL : chartSet r₃ s₂.1 = prefixSet regs C lo := by rw [hs₂.left_eq, hpre]
    have hU : chartSet r₃ s₂.1 ∪ chartSet r₃ s₂.2 = prefixSet regs C hi := by
      rw [hs₂.union_eq, hs₁.left_eq]
    have hR : chartSet r₃ s₂.2 = intervalSet regs C lo hi := by
      rw [intervalSet, ← hU, ← hL]
      ext y
      constructor
      · intro hy
        exact ⟨Or.inr hy, fun h => Set.disjoint_left.mp hs₂.disjoint h hy⟩
      · rintro ⟨h1 | h1, h2⟩
        · exact absurd h1 h2
        · exact h1
    have hdL : Disjoint (chartSet r₃ s₂.1 ∪ chartSet r₃ s₂.2) (chartSet r₃ s₁.2) := by
      rw [hs₂.union_eq, e1]; exact hs₁.disjoint
    refine ⟨hs₂.left_valid, hs₂.right_valid, hs₁.right_valid.of_isPrefix hp₃, hs₂.disjoint,
      hdL.mono_left Set.subset_union_left, hdL.mono_left Set.subset_union_right, ?_, hR, ?_⟩
    · rw [hs₂.union_eq, e1]; exact hs₁.union_eq
    · have := hs₁.length_le
      have := hs₂.length_le
      show s₂.1.length + s₂.2.length + s₁.2.length ≤ C.length + 2
      omega

/-! ## Extremes over a set of rows -/

/-- One step of the scan for an argmin and an argmax of `x` over the rows with `mask`. -/
def extStep (mask : Fin k → Bool) (xR : Fin k → Reg) (acc : Option (Fin k × Fin k)) (i : Fin k) :
    ProgM n (Option (Fin k × Fin k)) :=
  if mask i then
    match acc with
    | none => pure (some (i, i))
    | some (lo, hi) => do
      let a ← emitLt (xR i) (xR lo)
      let b ← emitLt (xR hi) (xR i)
      pure (some (if a then i else lo, if b then i else hi))
  else pure acc

/-- An argmin and an argmax of `x` over the rows with `mask`, with two comparisons per row. -/
def extremesM (mask : Fin k → Bool) (xR : Fin k → Reg) : ProgM n (Option (Fin k × Fin k)) :=
  (List.finRange k).foldlM (extStep mask xR) none

/-- What the scan knows after the first `m` rows. -/
def ExtInv (mask : Fin k → Bool) (x : Fin k → ℝ) (m : ℕ) : Option (Fin k × Fin k) → Prop
  | none => ∀ i : Fin k, i.val < m → mask i = false
  | some (lo, hi) => mask lo = true ∧ mask hi = true ∧
      ∀ i : Fin k, i.val < m → mask i = true → x lo ≤ x i ∧ x i ≤ x hi

theorem extremesM_spec {regs : List ℝ} (mask : Fin k → Bool) {xR : Fin k → Reg}
    (hx : ∀ i, xR i < regs.length) :
    ProgSpec (extremesM mask xR) V regs 0 (k * 2) fun res regs' => regs' = regs ∧
      ExtInv mask (fun i => evalReg regs (xR i)) k res := by
  have h := ProgSpec.foldlM (l := List.finRange k) (f := extStep mask xR) (init := none) (V := V)
    (regs := regs) (fun m acc regs' => regs' = regs ∧
      ExtInv mask (fun i => evalReg regs (xR i)) m acc) 0 2
    ⟨rfl, fun i hi => absurd hi (Nat.not_lt_zero _)⟩ fun m hm acc regsC _ ⟨hrC, hinv⟩ => by
      subst hrC
      have hget : (List.finRange k)[m] = ⟨m, by simpa using hm⟩ := Fin.ext (by simp)
      rw [hget]
      set i : Fin k := ⟨m, by simpa using hm⟩ with hi
      unfold extStep
      refine ProgSpec.ite' (fun hmi => ?_) (fun hmi => ProgSpec.pure_le ⟨rfl, ?_⟩)
      · match acc, hinv with
        | none, hinv =>
          refine ProgSpec.pure_le ⟨rfl, hmi, hmi, fun i' hi' hm' => ?_⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hi' with hlt | heq
          · rw [hinv i' hlt] at hm'; cases hm'
          · have : i' = i := Fin.ext heq
            subst this; exact ⟨le_rfl, le_rfl⟩
        | some (lo, hi'), ⟨h1, h2, h3⟩ =>
          refine ProgSpec.bind_sub (emitLt_spec (hx i) (hx lo)) (Nat.zero_le _) (by omega)
            fun a r₁ _ ⟨hr₁, ha, ha'⟩ => ?_
          subst hr₁
          refine ProgSpec.bind_sub (emitLt_spec (hx hi') (hx i)) (Nat.zero_le _) (by omega)
            fun b r₂ _ ⟨hr₂, hb, hb'⟩ => ?_
          subst hr₂
          refine ProgSpec.pure_le ⟨rfl, ?_, ?_, fun i' hi'' hm' => ?_⟩
          · cases a <;> simp [hmi, h1]
          · cases b <;> simp [hmi, h2]
          · have hloi : evalReg r₂ (xR (if a then i else lo)) ≤ evalReg r₂ (xR i) ∧
                evalReg r₂ (xR (if a then i else lo)) ≤ evalReg r₂ (xR lo) := by
              cases a
              · exact ⟨by simpa using ha'.mp rfl, le_rfl⟩
              · exact ⟨le_rfl, (ha.mp rfl).le⟩
            have hhii : evalReg r₂ (xR i) ≤ evalReg r₂ (xR (if b then i else hi')) ∧
                evalReg r₂ (xR hi') ≤ evalReg r₂ (xR (if b then i else hi')) := by
              cases b
              · exact ⟨by simpa using hb'.mp rfl, le_rfl⟩
              · exact ⟨le_rfl, (hb.mp rfl).le⟩
            rcases Nat.lt_succ_iff_lt_or_eq.mp hi'' with hlt | heq
            · obtain ⟨l1, l2⟩ := h3 i' hlt hm'
              exact ⟨hloi.2.trans l1, l2.trans hhii.2⟩
            · have : i' = i := Fin.ext heq
              subst this
              exact ⟨hloi.1, hhii.1⟩
      · have hmi' : mask i = false := by simpa using hmi
        match acc, hinv with
        | none, hinv =>
          intro i' hi'
          rcases Nat.lt_succ_iff_lt_or_eq.mp hi' with hlt | heq
          · exact hinv i' hlt
          · rw [show i' = i from Fin.ext heq]; exact hmi'
        | some (lo, hi'), ⟨h1, h2, h3⟩ =>
          refine ⟨h1, h2, fun i' hi'' hm' => ?_⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hi'' with hlt | heq
          · exact h3 i' hlt hm'
          · rw [show i' = i from Fin.ext heq, hmi'] at hm'; cases hm'
  rw [List.length_finRange, Nat.mul_zero] at h
  exact h.weaken fun _ _ _ h' => h'

/-! ## The data of the financing step -/

/-- The first parent of a selected witness: the template with the positions of the piece, or the
parent of payment `j` or of backup `j`, whose `sub` part is the piece. -/
inductive WLoc (k : ℕ) where
  | tmpl (lo hi : ChartPos)
  | pay (j : Fin k)
  | bk (j : Fin k)

/-- The parent that holds the first piece. -/
def WLoc.pid : WLoc k → PId k
  | .tmpl _ _ => .ct
  | .pay j => .pc j
  | .bk j => .bc j

/-- The backup switch that keeps the first parent whole: payment `j` when the piece is the
primary payment prefix `P_j`. -/
def WLoc.sw : WLoc k → Option (Fin k)
  | .pay j => some j
  | _ => none

/-- The label holding the first parent. -/
def WLoc.lab (labT : Fin k) : WLoc k → Fin k
  | .tmpl _ _ => labT
  | .pay j => j
  | .bk j => j

theorem WLoc.whole (labT labS : Fin k) (w : WLoc k) :
    (swLay labT labS w.sw).ph w.pid = w.lab labT ∧
      (swLay labT labS w.sw).sh w.pid = some (w.lab labT) := by
  cases w <;> simp [swLay, swSub, home, WLoc.pid, WLoc.sw, WLoc.lab]

theorem WLoc.pid_ne_cs (w : WLoc k) : w.pid ≠ .cs := by cases w <;> simp [WLoc.pid]

/-- The input of the financing step. The physical state `P₀` has every withdrawal, filler,
template and spare parent in its `pre` part, and every payment and backup parent split into its
prefix (`sub`) and the rest (`post`). -/
structure FinIn (n k : ℕ) where
  P₀ : Phys n k
  labT : Fin k
  labS : Fin k
  a₀ : Fin k
  r : Fin k
  G : Finset (Fin k × Fin k)
  M : Equiv.Perm (Fin k)
  tIds : Fin k → ℕ
  tR : Reg
  uR : Fin k → Reg
  TBaseR : Fin k → Fin k → Reg
  paidR : Fin k → Fin k → Reg
  payN : Fin k → Fin k → Reg
  W : Fin k → List (WitRec n)

/-- The outcome: a measured split or a separation of the null buyers on the new bank, or the
result of paying the slacks after an exchange, each with the new stage state, whose labels are
charts. `fail` never happens on a run that meets the hypotheses. -/
inductive FinResult (n k : ℕ) where
  | split2 (plan : DivPlanInput n k 2) (st : ChartStageState n k)
  | split1 (plan : DivPlanInput n k 1) (st : ChartStageState n k)
  | paid (res : PayChartResult n k) (st : ChartStageState n k)
  | fail

/-- A stage state whose bank chart and bundles are valid and pairwise disjoint. -/
structure StageOK (regs : List ℝ) (V : Fin n → CakeValuation) (B : Finset (Fin n))
    (st : StageState n k) : Prop where
  bank_valid : ChartValid regs V B st.bank
  bundles_valid : ∀ j, ∀ I ∈ st.bundles j, ValidRegInterval regs I
  bundles_bank : ∀ j, Disjoint (evalBundle regs (st.bundles j)) (chartSet regs st.bank)
  bundles_disj : ∀ j j', j ≠ j' →
    Disjoint (evalBundle regs (st.bundles j)) (evalBundle regs (st.bundles j'))

theorem StageOK.mono {regs regs' : List ℝ} {B : Finset (Fin n)} {st : StageState n k}
    (h : StageOK regs V B st) (hp : regs <+: regs') : StageOK regs' V B st := by
  have e : ∀ j, evalBundle regs' (st.bundles j) = evalBundle regs (st.bundles j) := fun j =>
    Set.iUnion₂_congr fun I hI => RegInterval.toSet_of_isPrefix hp (h.bundles_valid j I hI)
  refine ⟨h.bank_valid.of_isPrefix hp, fun j I hI => (h.bundles_valid j I hI).of_isPrefix hp,
    fun j => ?_, fun j j' hj => ?_⟩
  · rw [e, h.bank_valid.chartSet_of_isPrefix hp]; exact h.bundles_bank j
  · rw [e, e]; exact h.bundles_disj j j' hj

theorem PhysValid.stageOK {regs : List ℝ} {B : Finset (Fin n)} {P : Phys n k}
    (h : PhysValid regs V B P) (L : Lay k) (G : Finset (Fin k × Fin k))
    (M : Equiv.Perm (Fin k)) : StageOK regs V B ⟨P.bankChart L, P.bundle L, G, M⟩ :=
  ⟨h.bankChart_valid L, h.bundle_valid L, h.disjoint_bundle_bankChart L,
    fun _ _ hj => h.disjoint_bundles L hj⟩

theorem ChartStOK.stageOK {regs regs' : List ℝ} {B : Finset (Fin n)} {P₀ : Phys n k} {Δ : ℕ}
    {st : ChartStageState n k} (h : ChartStOK regs regs' V B P₀ Δ st) :
    StageOK regs' V B st.toStageState := by
  have hseg : ∀ j, ∀ I ∈ st.toStageState.bundles j, ValidRegInterval regs' I := fun j I hI => by
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hI
    exact ((h.lab_valid j).seg_valid s hs).valid
  refine ⟨h.bank_valid, hseg, fun j => ?_, fun j j' hj => ?_⟩
  · rw [ChartStageState.evalBundle_toStageState]; exact h.lab_bank j
  · rw [ChartStageState.evalBundle_toStageState, ChartStageState.evalBundle_toStageState]
    exact h.lab_disj j j' hj

/-- **What the tests return**, on the refined state `P` whose registers start at `regsT`. Every
returned state is the state of a layout of `P`. A split of the new bank is a valid plan of
Section 2 with `β ≥ N^{-5100}` whose cells have at most `P.partSegs` segments, and paying the
slacks is described by `PayChartPost`. When we separate the null buyers, every buyer null on the
new bank also holds an open favorite in raw values. The plan cannot record this, since its table
divides by the value of the bank, which is `0` for such a buyer. When we pay the slacks, the
matching of the state is open in `inp.G`. -/
def TailPost (regsT regs' : List ℝ) (V : Fin n → CakeValuation) (buyer : Fin k → Fin n)
    (inp : FinIn n k) (P : Phys n k) : FinResult n k → Prop
  | .split2 plan st => (∃ L, st = layState P L inp.G inp.M) ∧
      ∑ a, (plan.cells a).length ≤ P.partSegs ∧ plan.M = inp.M ∧ plan.pos = Finset.univ ∧
      ∃ S β : ℝ, Finance.NinvPow k 5100 ≤ β ∧
        plan.Valid regs' V buyer (chartSet regs' st.bank) (fun i j => (i, j) ∈ inp.G)
          (bankTable regs' V buyer st.toStageState) S β
  | .split1 plan st => (∃ L, st = layState P L inp.G inp.M) ∧
      ∑ a, (plan.cells a).length ≤ P.partSegs ∧ plan.M = inp.M ∧
      plan.pos = Finset.univ.filter (fun i => 0 < (V (buyer i)).val (chartSet regs' st.bank)) ∧
      0 < plan.pos.card ∧ plan.pos.card < k ∧
      (∀ a ∉ plan.pos, ∀ b, (a, b) ∈ inp.G →
        (V (buyer a)).val (chartSet regs' (st.labCh b)) ≤
          (V (buyer a)).val (chartSet regs' (st.labCh (plan.M a)))) ∧
      ∃ S β : ℝ, Finance.NinvPow k 5100 ≤ β ∧
        plan.Valid regs' V buyer (chartSet regs' st.bank) (fun i j => (i, j) ∈ inp.G)
          (bankTable regs' V buyer st.toStageState) S β
  | .paid res st => ∃ (regs₁ : List ℝ) (marks : Finset (Fin k × Fin k)) (pR : Fin k → Reg)
      (L : Lay k) (M : Equiv.Perm (Fin k)), regsT <+: regs₁ ∧ regs₁ <+: regs' ∧
      st = layState P L inp.G M ∧ (∀ i, (i, st.M i) ∈ inp.G) ∧ marks ⊆ inp.G ∧
      marks.Nonempty ∧ PayChartPost regs₁ regs' V buyer st marks pR n inp.tIds res
  | .fail => False

theorem TailPost.mono_left {regsT regsT' regs' : List ℝ} {buyer : Fin k → Fin n}
    {inp : FinIn n k} {P : Phys n k} {res : FinResult n k} (hp : regsT <+: regsT')
    (h : TailPost regsT' regs' V buyer inp P res) : TailPost regsT regs' V buyer inp P res := by
  cases res with
  | paid r st =>
    obtain ⟨regs₁, marks, pR, L, M, h1, h2⟩ := h
    exact ⟨regs₁, marks, pR, L, M, hp.trans h1, h2⟩
  | _ => exact h

/-- The registers and charts that the crop tests use: the refined physical state, the last marker
`i₀`, the first parent of the selected witness, a zero register, the registers of `v_i(B)`, of
`v_i(crop ℓ)` (indexed `(ℓ, i)`), and of the paid table after the backup switch in `U` units. -/
structure FinCtx (n k : ℕ) where
  P : Phys n k
  i₀ : Fin k
  loc : WLoc k
  zeroR : Reg
  bR : Fin k → Reg
  cR : Fin k → Fin k → Reg
  TR : Fin k → Fin k → Reg

section Ctx

variable (regs : List ℝ) (V : Fin n → CakeValuation) (buyer : Fin k → Fin n) (inp : FinIn n k)
  (ctx : FinCtx n k)

/-- `v_i(B)`. -/
noncomputable def FinCtx.bv (i : Fin k) : ℝ := (V (buyer i)).val (chartSet regs ctx.P.bank)

/-- `v_i(crop ℓ)`. -/
noncomputable def FinCtx.cv (ℓ i : Fin k) : ℝ := ctx.P.sv regs (V (buyer i)) (.wd ℓ)

/-- The switched layout. -/
def FinCtx.swL : Lay k := swLay inp.labT inp.labS ctx.loc.sw

/-- What the crop tests need: the refined state is valid, the registers hold their values, the
anchor and the companions are as marked, the hypotheses of Section 4.4 hold in `U` units, every
parent is near stock, and the selected witness has the discrepancies of Section 4.3. Here `u`,
`D`, `t`, `e`, `σ` are the values of `u_i`, `D_i` and the parameters. -/
structure CtxOK (u D : Fin k → ℝ) (t e sigma : ℝ) (m : ℕ) : Prop where
  two_le : 2 ≤ k
  phys : PhysValid regs V (grpSet buyer) ctx.P
  wd_pre : ∀ ℓ, ctx.P.pre (.wd ℓ) = []
  lengths : ctx.P.bank.length ≤ m ∧ ∀ p, (ctx.P.pre p).length ≤ m ∧ (ctx.P.sub p).length ≤ m ∧
    (ctx.P.post p).length ≤ m
  zero : RegHolds regs ctx.zeroR 0
  t_reg : RegHolds regs inp.tR t
  u_reg : ∀ i, RegHolds regs (inp.uR i) (u i)
  u_pos : ∀ i, 0 < u i
  b_reg : ∀ i, RegHolds regs (ctx.bR i) (ctx.bv regs V buyer i)
  c_reg : ∀ ℓ i, RegHolds regs (ctx.cR ℓ i) (ctx.cv regs V buyer ℓ i)
  T_reg : ∀ i x, ctx.TR i x < regs.length ∧ u i * evalReg regs (ctx.TR i x) =
    (V (buyer i)).val (evalBundle regs (ctx.P.bundle (ctx.swL inp) x))
  hyp : Finance.FinHyp k t e sigma (fun i => ctx.bv regs V buyer i / u i) D
    (fun i => 16 * (Finance.N_slots k : ℝ) * D i + sigma * (ctx.bv regs V buyer i / u i))
  anchor : Finance.AnchorSpec k t (fun i => ctx.bv regs V buyer i / u i) D
    (fun i => ctx.cv regs V buyer inp.a₀ i / u i) ctx.i₀
  comp : ∀ ℓ, ctx.cv regs V buyer ℓ ctx.i₀ = ctx.cv regs V buyer inp.a₀ ctx.i₀
  short : ∀ i j, (i, j) ∈ inp.G →
    evalReg regs (ctx.TR i j) - evalReg regs (ctx.TR i (inp.M i)) ≤
      16 * (Finance.N_slots k : ℝ) * D i + sigma * (ctx.bv regs V buyer i / u i) + 4 * D i
  matched : ∀ i, (i, inp.M i) ∈ inp.G
  diam : ∀ i p q, |ctx.P.pv regs (V (buyer i)) p - ctx.P.pv regs (V (buyer i)) q| ≤
    e * ctx.bv regs V buyer i
  wit_all : ∀ i, |ctx.P.sv regs (V (buyer i)) ctx.loc.pid - ctx.P.sv regs (V (buyer i)) .cs| ≤
    D i * u i
  wit_ref : ctx.P.sv regs (V (buyer inp.r)) ctx.loc.pid = ctx.P.sv regs (V (buyer inp.r)) .cs
  wit_last : |ctx.P.sv regs (V (buyer ctx.i₀)) ctx.loc.pid -
    ctx.P.sv regs (V (buyer ctx.i₀)) .cs| = D ctx.i₀ * u ctx.i₀

end Ctx

/-! ## Layouts after the crops -/

section CropLayouts

variable {regs : List ℝ} {B : Finset (Fin n)} {P : Phys n k}

theorem relocWd_sh_none (L : Lay k) (hL : ∀ p, (∀ ℓ, p ≠ .wd ℓ) → L.sh p ≠ none)
    (π : Equiv.Perm (Fin k)) (S : Fin k → Bool) (p : PId k) :
    (relocWd L π S).sh p = none ↔ ∃ ℓ, p = .wd ℓ ∧ S ℓ = true := by
  cases p
  case wd ℓ => by_cases hS : S ℓ <;> simp [relocWd, hS]
  all_goals exact ⟨fun e => absurd e (hL _ fun _ e' => by cases e'), fun ⟨_, e, _⟩ => by cases e⟩

theorem swLay_sh_ne_none (labT labS : Fin k) (sw : Option (Fin k)) (p : PId k) :
    (swLay labT labS sw).sh p ≠ none := by
  cases p <;> simp [swLay, swSub]

/-- The value of a bank that holds exactly the `sub` parts of the withdrawal parents in `S`. -/
theorem val_bankChart_wd (h : PhysValid regs V B P) (v : CakeValuation) {L : Lay k}
    {S : Fin k → Bool} (hL : ∀ p, L.sh p = none ↔ ∃ ℓ, p = .wd ℓ ∧ S ℓ = true) :
    v.val (chartSet regs (P.bankChart L)) = v.val (chartSet regs P.bank) +
      ∑ ℓ, if S ℓ then P.sv regs v (.wd ℓ) else 0 := by
  rw [Phys.val_bankChart h v L, sum_PId]
  have hn : ∀ p : PId k, (∀ ℓ, p ≠ .wd ℓ) → L.sh p ≠ none := fun p hp e => by
    obtain ⟨ℓ, rfl, _⟩ := (hL p).mp e
    exact hp ℓ rfl
  have hw : ∀ ℓ, L.sh (.wd ℓ) = none ↔ S ℓ = true := fun ℓ => by
    rw [hL]; constructor
    · rintro ⟨ℓ', e, hS⟩; cases e; exact hS
    · intro hS; exact ⟨ℓ, rfl, hS⟩
  have hpc : ∀ j, L.sh (.pc j) ≠ none := fun j => hn _ fun _ e => by cases e
  have hbc : ∀ j, L.sh (.bc j) ≠ none := fun j => hn _ fun _ e => by cases e
  have hfa : ∀ j, L.sh (.fa j) ≠ none := fun j => hn _ fun _ e => by cases e
  have hfb : ∀ j, L.sh (.fb j) ≠ none := fun j => hn _ fun _ e => by cases e
  have hct : L.sh .ct ≠ none := hn _ fun _ e => by cases e
  have hcs : L.sh .cs ≠ none := hn _ fun _ e => by cases e
  simp only [hpc, hbc, hfa, hfb, hct, hcs, ite_false, Finset.sum_const_zero, add_zero, zero_add]
  congr 1
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  by_cases hS : S ℓ = true
  · rw [ite_eq_left ((hw ℓ).mpr hS), ite_eq_left hS]; rfl
  · rw [ite_eq_right fun e => hS ((hw ℓ).mp e), ite_eq_right hS]

/-- The cake of such a bank. -/
theorem chartSet_bankChart_wd {L : Lay k} {S : Fin k → Bool}
    (hL : ∀ p, L.sh p = none ↔ ∃ ℓ, p = .wd ℓ ∧ S ℓ = true) :
    chartSet regs (P.bankChart L) =
      chartSet regs P.bank ∪ ⋃ ℓ ∈ (Finset.univ.filter fun ℓ => S ℓ = true),
        chartSet regs (P.sub (.wd ℓ)) := by
  rw [Phys.chartSet_bankChart]
  congr 1
  ext y
  simp only [Set.mem_iUnion, Lay.mem_banked, hL, exists_prop, Finset.mem_filter,
    Finset.mem_univ, true_and]
  constructor
  · rintro ⟨p, ⟨ℓ, rfl, hS⟩, hy⟩; exact ⟨ℓ, hS, hy⟩
  · rintro ⟨ℓ, hS, hy⟩; exact ⟨.wd ℓ, ⟨ℓ, rfl, hS⟩, hy⟩

/-- The length of such a bank. -/
theorem length_bankChart_wd {L : Lay k} {S : Fin k → Bool}
    (hL : ∀ p, L.sh p = none ↔ ∃ ℓ, p = .wd ℓ ∧ S ℓ = true) {m : ℕ}
    (hb : P.bank.length ≤ m) (hs : ∀ ℓ, (P.sub (.wd ℓ)).length ≤ m) :
    (P.bankChart L).length ≤ (k + 1) * (m + 1) := by
  rw [length_bankChart, Lay.banked, sum_filter_allP (fun p => L.sh p = none), sum_PId]
  have hn : ∀ p : PId k, (∀ ℓ, p ≠ .wd ℓ) → ¬ L.sh p = none := fun p hp e => by
    obtain ⟨ℓ, rfl, _⟩ := (hL p).mp e
    exact hp ℓ rfl
  have hpc : ∀ j, ¬ L.sh (.pc j) = none := fun j => hn _ fun _ e => by cases e
  have hbc : ∀ j, ¬ L.sh (.bc j) = none := fun j => hn _ fun _ e => by cases e
  have hfa : ∀ j, ¬ L.sh (.fa j) = none := fun j => hn _ fun _ e => by cases e
  have hfb : ∀ j, ¬ L.sh (.fb j) = none := fun j => hn _ fun _ e => by cases e
  have hct : ¬ L.sh .ct = none := hn _ fun _ e => by cases e
  have hcs : ¬ L.sh .cs = none := hn _ fun _ e => by cases e
  simp only [hpc, hbc, hfa, hfb, hct, hcs, ite_false, Finset.sum_const_zero, add_zero, zero_add]
  have : ∑ ℓ, (if L.sh (.wd ℓ) = none then (P.sub (.wd ℓ)).length else 0) ≤ ∑ _ℓ : Fin k, m :=
    Finset.sum_le_sum fun ℓ _ => by split_ifs <;> simp [hs ℓ]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at this
  nlinarith

end CropLayouts

/-! ## Arithmetic of the shortfalls -/

/-- A comparison bounded by `u s + 2 e v_i(B)` in raw values is at most `(s + 10 e b_i)/(W/u)` in
units of a bank of raw value `W`, where `b_i = v_i(B)/u`. -/
theorem unit_shortfall {u W bv S1 e X : ℝ} (hu : 0 < u) (hW : 0 < W) (he : 0 ≤ e) (hbv : 0 ≤ bv)
    (hX : X ≤ u * S1 + 2 * e * bv) : X / W ≤ (S1 + 10 * e * (bv / u)) / (W / u) := by
  rw [div_div_eq_mul_div, div_le_div_iff_of_pos_right hW]
  have : (S1 + 10 * e * (bv / u)) * u = u * S1 + 10 * e * bv := by field_simp
  rw [this]
  nlinarith

/-! ## Comparisons after relocating the withdrawal parents -/

/-- The stage state of a layout. -/
def cropSt (inp : FinIn n k) (P : Phys n k) (L : Lay k) : StageState n k :=
  ⟨P.bankChart L, P.bundle L, inp.G, inp.M⟩

/-- The stage state of a layout, with the labels as charts. -/
def cropStC (inp : FinIn n k) (P : Phys n k) (L : Lay k) : ChartStageState n k :=
  layState P L inp.G inp.M

theorem cropStC_toStageState (inp : FinIn n k) (P : Phys n k) (L : Lay k) :
    (cropStC inp P L).toStageState = cropSt inp P L :=
  layState_toStageState P L inp.G inp.M

theorem cropStC_bank (inp : FinIn n k) (P : Phys n k) (L : Lay k) :
    (cropStC inp P L).bank = (cropSt inp P L).bank := rfl

section CropCmp

variable {regs : List ℝ} {buyer : Fin k → Fin n} {inp : FinIn n k} {ctx : FinCtx n k}
  {u D : Fin k → ℝ} {t e sigma : ℝ} {m : ℕ}

/-- The shortfall bound `s₁ = 16 N D + σ b + 4 D` after the backup switch, in `U` units. -/
noncomputable def sOne (regs : List ℝ) (V : Fin n → CakeValuation) (buyer : Fin k → Fin n)
    (ctx : FinCtx n k) (u D : Fin k → ℝ) (sigma : ℝ) (i : Fin k) : ℝ :=
  16 * (Finance.N_slots k : ℝ) * D i + sigma * (ctx.bv regs V buyer i / u i) + 4 * D i

theorem CtxOK.bv_nonneg (_h : CtxOK regs V buyer inp ctx u D t e sigma m) (i : Fin k) :
    0 ≤ ctx.bv regs V buyer i := (V _).val_nonneg _

theorem CtxOK.cv_nonneg (_h : CtxOK regs V buyer inp ctx u D t e sigma m) (ℓ i : Fin k) :
    0 ≤ ctx.cv regs V buyer ℓ i := (V _).val_nonneg _

theorem CtxOK.swL_wd (_h : CtxOK regs V buyer inp ctx u D t e sigma m) (ℓ : Fin k) :
    (ctx.swL inp).ph (.wd ℓ) = ℓ ∧ (ctx.swL inp).sh (.wd ℓ) = some ℓ := swLay_wd _ _ _ ℓ

/-- **The comparisons after relocating the withdrawal layer.** Putting the withdrawn parts back,
every open comparison of row `i` is at most `u_i s₁ + 2 e v_i(B)`. -/
theorem CtxOK.reloc_cmp (h : CtxOK regs V buyer inp ctx u D t e sigma m) (π : Equiv.Perm (Fin k))
    (S : Fin k → Bool) {i j : Fin k} (hij : (i, j) ∈ inp.G) :
    ((V (buyer i)).val (evalBundle regs (ctx.P.bundle (relocWd (ctx.swL inp) π S) j)) +
        (if S (π.symm j) then ctx.cv regs V buyer (π.symm j) i else 0)) -
      ((V (buyer i)).val (evalBundle regs (ctx.P.bundle (relocWd (ctx.swL inp) π S) (inp.M i))) +
        (if S (π.symm (inp.M i)) then ctx.cv regs V buyer (π.symm (inp.M i)) i else 0)) ≤
      u i * sOne regs V buyer ctx u D sigma i + 2 * e * ctx.bv regs V buyer i := by
  rw [val_relocWd h.phys _ h.swL_wd, val_relocWd h.phys _ h.swL_wd, ← (h.T_reg i j).2,
    ← (h.T_reg i (inp.M i)).2]
  have h1 := h.short i j hij
  have h2 := abs_le.mp (h.diam i (.wd (π.symm j)) (.wd j))
  have h3 := abs_le.mp (h.diam i (.wd (π.symm (inp.M i))) (.wd (inp.M i)))
  have hu := h.u_pos i
  have h4 := mul_le_mul_of_nonneg_left h1 hu.le
  unfold sOne
  simp only [FinCtx.cv] at *
  split_ifs <;> nlinarith

/-- `reloc_cmp` with the withdrawn parts named. -/
theorem CtxOK.reloc_cmp' (h : CtxOK regs V buyer inp ctx u D t e sigma m) (π : Equiv.Perm (Fin k))
    (S : Fin k → Bool) {i j : Fin k} (c : Fin k → ℝ)
    (hcS : ∀ y, (if S (π.symm y) then ctx.cv regs V buyer (π.symm y) i else 0) = c y)
    (hij : (i, j) ∈ inp.G) :
    ((V (buyer i)).val (evalBundle regs (ctx.P.bundle (relocWd (ctx.swL inp) π S) j)) + c j) -
      ((V (buyer i)).val (evalBundle regs (ctx.P.bundle (relocWd (ctx.swL inp) π S) (inp.M i))) +
        c (inp.M i)) ≤
      u i * sOne regs V buyer ctx u D sigma i + 2 * e * ctx.bv regs V buyer i := by
  rw [← hcS, ← hcS]
  exact h.reloc_cmp π S hij

/-- **The null rows keep their favorites.** We want a row that is null on the new bank to hold an
open favorite in raw values. Such a row values `B`, the anchor and every withdrawn crop at `0`.
Since `D_i ≤ v_i(B ∪ A)/(K u_i)` (`Finance.D_le_bank`), we get `D_i = 0`, so the bound `s₁` of
the row vanishes, and after relocating and withdrawing, no open label is worth more to the row
than its matched label. -/
theorem CtxOK.null_fav (h : CtxOK regs V buyer inp ctx u D t e sigma m) (π : Equiv.Perm (Fin k))
    (S : Fin k → Bool) {i : Fin k} (hb : ctx.bv regs V buyer i = 0)
    (hA : ctx.cv regs V buyer inp.a₀ i = 0) (hS : ∀ ℓ, S ℓ = true → ctx.cv regs V buyer ℓ i = 0)
    {j : Fin k} (hij : (i, j) ∈ inp.G) :
    (V (buyer i)).val (evalBundle regs (ctx.P.bundle (relocWd (ctx.swL inp) π S) j)) ≤
      (V (buyer i)).val (evalBundle regs (ctx.P.bundle (relocWd (ctx.swL inp) π S) (inp.M i))) := by
  have hD : D i = 0 := by
    have h1 := Finance.D_le_bank h.hyp h.anchor i
    simp only [hb, hA, zero_div, add_zero] at h1
    exact le_antisymm h1 (h.hyp.D_nonneg i)
  have hc : ∀ y, (if S (π.symm y) then ctx.cv regs V buyer (π.symm y) i else 0) = 0 := fun y => by
    split_ifs with hy
    · exact hS _ hy
    · rfl
  have key := h.reloc_cmp' π S (fun _ => 0) hc hij
  simp only [sOne, hD, hb, add_zero, mul_zero, zero_div] at key
  linarith

/-- `null_fav` on the charts of the returned state, in later registers. -/
theorem CtxOK.null_fav_st (h : CtxOK regs V buyer inp ctx u D t e sigma m) {regs' : List ℝ}
    (hp : regs <+: regs') (π : Equiv.Perm (Fin k)) (S : Fin k → Bool) {i : Fin k}
    (hb : ctx.bv regs V buyer i = 0) (hA : ctx.cv regs V buyer inp.a₀ i = 0)
    (hS : ∀ ℓ, S ℓ = true → ctx.cv regs V buyer ℓ i = 0) {j : Fin k} (hij : (i, j) ∈ inp.G) :
    (V (buyer i)).val (chartSet regs' ((cropStC inp ctx.P (relocWd (ctx.swL inp) π S)).labCh j)) ≤
      (V (buyer i)).val (chartSet regs'
        ((cropStC inp ctx.P (relocWd (ctx.swL inp) π S)).labCh (inp.M i))) := by
  show (V (buyer i)).val (chartSet regs' (ctx.P.bundleChart _ j)) ≤
    (V (buyer i)).val (chartSet regs' (ctx.P.bundleChart _ (inp.M i)))
  have e : ∀ x, evalBundle regs' (ctx.P.bundle (relocWd (ctx.swL inp) π S) x) =
      evalBundle regs (ctx.P.bundle (relocWd (ctx.swL inp) π S) x) := fun x =>
    Set.iUnion₂_congr fun I hI => RegInterval.toSet_of_isPrefix hp (h.phys.bundle_valid _ x I hI)
  rw [Phys.chartSet_bundleChart, Phys.chartSet_bundleChart, e, e]
  exact h.null_fav π S hb hA hS hij

end CropCmp

/-! ## One crop (lines 666–673) -/

/-- The credit `x_min` on the label `M imin`, and zero elsewhere. -/
def oneCropCreditR (M : Equiv.Perm (Fin k)) (imin : Fin k) (xminR zeroR : Reg) : Fin k → Reg :=
  fun j => if j = M imin then xminR else zeroR

/-- The anchor parent moves to the label `M imin`, and the anchor is withdrawn. -/
def oneCropLay (inp : FinIn n k) (ctx : FinCtx n k) (imin : Fin k) : Lay k :=
  relocWd (ctx.swL inp) (Equiv.swap inp.a₀ (inp.M imin)) fun ℓ => decide (ℓ = inp.a₀)

/-- **One crop**: a measured split on `(A, B)`, or a separation of the null buyers on `B ∪ A`. -/
def oneCropPlanM (buyer : Fin k → Fin n) (inp : FinIn n k) (ctx : FinCtx n k)
    (mask : Fin k → Bool) (xR : Fin k → Reg) (imin : Fin k) : ProgM n (FinResult n k) :=
  if (List.finRange k).all mask then do
    let plan ← buildMeasuredSplitPlanM buyer (ctx.P.sub (.wd inp.a₀)) ctx.P.bank inp.M
      (oneCropCreditR inp.M imin (xR imin) ctx.zeroR)
    pure (.split2 plan (cropStC inp ctx.P (oneCropLay inp ctx imin)))
  else do
    let plan ← buildNullSeparationPlanM (cropSt inp ctx.P (oneCropLay inp ctx imin)).bank
      (Finset.univ.filter fun i => mask i = true) inp.M
      (oneCropCreditR inp.M imin (xR imin) ctx.zeroR)
    pure (.split1 plan (cropStC inp ctx.P (oneCropLay inp ctx imin)))

/-- The operations of the plans of the crop tests on charts of length at most `m`. -/
def planOps (k m : ℕ) : ℕ := splitPlanOps k (2 * m) (2 * m) + k + 3

theorem bankTable_of_isPrefix {regs regs' : List ℝ} {B : Finset (Fin n)} {st : StageState n k}
    (hst : StageOK regs V B st) (hp : regs <+: regs') (buyer : Fin k → Fin n) :
    bankTable regs' V buyer st = bankTable regs V buyer st := by
  have e : ∀ j, evalBundle regs' (st.bundles j) = evalBundle regs (st.bundles j) := fun j =>
    Set.iUnion₂_congr fun I hI => RegInterval.toSet_of_isPrefix hp (hst.bundles_valid j I hI)
  funext i j
  simp only [bankTable, unitVal, e, hst.bank_valid.chartSet_of_isPrefix hp]

theorem credit_sum_ite {M : Equiv.Perm (Fin k)} {imin : Fin k} {regs : List ℝ}
    {xminR zeroR : Reg} {xmin : ℝ} (hx : RegHolds regs xminR xmin) (hz : RegHolds regs zeroR 0) :
    (∀ j, evalReg regs (oneCropCreditR M imin xminR zeroR j) = if j = M imin then xmin else 0) ∧
      ∑ j, evalReg regs (oneCropCreditR M imin xminR zeroR j) = xmin := by
  have e : ∀ j, evalReg regs (oneCropCreditR M imin xminR zeroR j) =
      if j = M imin then xmin else 0 := fun j => by
    unfold oneCropCreditR; split_ifs <;> simp [hx.2, hz.2]
  exact ⟨e, by simp only [e, Finset.sum_ite_eq', Finset.mem_univ, ite_true]⟩

/-- `buildNullSeparationPlanM_spec`, which also records the single cell of the plan. -/
theorem buildNullSeparationPlanM_spec' (buyer : Fin k → Fin n) {regs : List ℝ} {B₀c : Chart n}
    (hB : ChartValid regs V (grpSet buyer) B₀c) {posB : Finset (Fin k)}
    (hposB : 0 < posB.card ∧ posB.card < k)
    (hpos : ∀ i ∈ posB, 0 < (V (buyer i)).val (chartSet regs B₀c))
    (M : Equiv.Perm (Fin k)) (G : Fin k → Fin k → Prop) (pre : Fin k → Fin k → ℝ)
    (hnull : ∀ i ∉ posB, ∀ j, G i j → pre i j ≤ pre i (M i))
    {pR : Fin k → Reg} (hpR : ∀ j, pR j < regs.length) (hp : ∀ j, 0 ≤ evalReg regs (pR j))
    (hs : 0 < 1 - ∑ j, evalReg regs (pR j)) {E : ℝ}
    (hE : ∀ i ∈ posB, ∀ j, G i j →
      (pre i j + evalReg regs (pR j)) - (pre i (M i) + evalReg regs (pR (M i))) ≤ E)
    (hEτ : E ≤ Section4.tau k * ((1 - ∑ j, evalReg regs (pR j)) / 2)) :
    ProgSpec (buildNullSeparationPlanM B₀c posB M pR) V regs 0 (k + 3) fun plan regs' =>
      plan.cells = (fun _ => B₀c) ∧ plan.pos = posB ∧ plan.M = M ∧
      plan.Valid regs' V buyer (chartSet regs B₀c) G pre (1 - ∑ j, evalReg regs (pR j))
        ((1 - ∑ j, evalReg regs (pR j)) / 2) := by
  set p : Fin k → ℝ := fun j => evalReg regs (pR j) with hpdef
  have hsplit := measuredSplit_null G M posB hposB pre hnull p hp rfl hs hE hEτ
  unfold buildNullSeparationPlanM
  refine progSpec_bind0 (unspentM_spec hpR) (by omega) fun sR r₁ hp₁ hsR => ?_
  refine progSpec_bind0 (emitConst_spec (1 / 2)) (by omega) fun halfR r₂ hp₂ hhalf => ?_
  refine progSpec_bind0 (emitMul_spec (hsR.mono hp₂).1 hhalf.1) (by omega)
    fun betaR r₃ hp₃ hbeta => ProgSpec.pure_le ?_
  have hpF : regs.IsPrefix r₃ := hp₁.trans (hp₂.trans hp₃)
  have hBF := hB.chartSet_of_isPrefix hpF
  refine ⟨rfl, rfl, rfl, fun _ => hB.of_isPrefix hpF,
    fun a b hab => absurd (Subsingleton.elim a b) hab,
    fun y => ⟨fun hy => ⟨0, by rw [constPlan, hBF]; exact hy⟩,
      fun ⟨_, hy⟩ => by rw [constPlan, hBF] at hy; exact hy⟩,
    fun _ ℓ => lt_length_of_isPrefix hpF (hpR ℓ), (hsR.mono (hp₂.trans hp₃)), ⟨hbeta.1, ?_⟩, ?_⟩
  · show evalReg r₃ betaR = _
    rw [hbeta.2, hhalf.2, (hsR.mono hp₂).2]
    push_cast; ring
  · refine hsplit.congr (fun _ _ => ⟨fun _ => rfl, fun _ => rfl⟩) (fun i hi _ => ?_)
      (fun _ ℓ => ?_)
    · show unitVal V buyer (chartSet regs B₀c) (chartSet r₃ B₀c) i = 1
      rw [hBF]; exact unitVal_self buyer (hpos i hi)
    · exact evalReg_of_isPrefix hpF (hpR ℓ)

theorem NinvPow_lt (hk : 2 ≤ k) {a b : ℕ} (h : b < a) : Finance.NinvPow k a < Finance.NinvPow k b := by
  have h1 := Finance.NinvPow_succ_le hk (a := a) (b := b) h
  have h2 := Finance.NinvPow_pos hk b
  linarith

/-- The proportion `x_i = v_i(A) / v_i(B ∪ A)` of the anchor. -/
noncomputable def FinCtx.xa (regs : List ℝ) (V : Fin n → CakeValuation) (buyer : Fin k → Fin n)
    (inp : FinIn n k) (ctx : FinCtx n k) (i : Fin k) : ℝ :=
  ctx.cv regs V buyer inp.a₀ i / (ctx.bv regs V buyer i + ctx.cv regs V buyer inp.a₀ i)

section OneCrop

variable {regs : List ℝ} {buyer : Fin k → Fin n} {inp : FinIn n k} {ctx : FinCtx n k}
  {u D : Fin k → ℝ} {t e sigma : ℝ} {m : ℕ}

theorem oneCrop_bank (h : CtxOK regs V buyer inp ctx u D t e sigma m) (imin : Fin k) :
    (∀ p, (oneCropLay inp ctx imin).sh p = none ↔
      ∃ ℓ, p = .wd ℓ ∧ (fun ℓ => decide (ℓ = inp.a₀)) ℓ = true) ∧
    chartSet regs (cropSt inp ctx.P (oneCropLay inp ctx imin)).bank =
      chartSet regs ctx.P.bank ∪ chartSet regs (ctx.P.sub (.wd inp.a₀)) ∧
    (∀ i, (V (buyer i)).val (chartSet regs (cropSt inp ctx.P (oneCropLay inp ctx imin)).bank) =
      ctx.bv regs V buyer i + ctx.cv regs V buyer inp.a₀ i) ∧
    (cropSt inp ctx.P (oneCropLay inp ctx imin)).bank.length ≤ (k + 1) * (m + 1) := by
  have hLnone := relocWd_sh_none (ctx.swL inp) (fun p _ => swLay_sh_ne_none _ _ _ p)
    (Equiv.swap inp.a₀ (inp.M imin)) fun ℓ => decide (ℓ = inp.a₀)
  have hfilt : (Finset.univ.filter fun ℓ : Fin k => decide (ℓ = inp.a₀) = true) = {inp.a₀} := by
    ext ℓ; simp
  refine ⟨hLnone, ?_, fun i => ?_, length_bankChart_wd hLnone h.lengths.1
    fun ℓ => (h.lengths.2 (.wd ℓ)).2.1⟩
  · simp only [cropSt, oneCropLay]
    rw [chartSet_bankChart_wd hLnone, hfilt]
    simp
  · simp only [cropSt, oneCropLay]
    rw [val_bankChart_wd h.phys _ hLnone]
    simp [Finset.sum_ite_eq', FinCtx.bv, FinCtx.cv, Phys.sv]

/-- The comparisons of the one-crop plan: below `N^{-500}` on every positive row. -/
theorem oneCrop_hE (h : CtxOK regs V buyer inp ctx u D t e sigma m) {imin : Fin k}
    (hmin : ∀ i, 0 < ctx.bv regs V buyer i + ctx.cv regs V buyer inp.a₀ i →
      ctx.xa regs V buyer inp imin ≤ ctx.xa regs V buyer inp i)
    {i j : Fin k} (hW : 0 < ctx.bv regs V buyer i + ctx.cv regs V buyer inp.a₀ i)
    (hij : (i, j) ∈ inp.G) :
    (bankTable regs V buyer (cropSt inp ctx.P (oneCropLay inp ctx imin)) i j +
        (if j = inp.M imin then ctx.xa regs V buyer inp imin else 0)) -
      (bankTable regs V buyer (cropSt inp ctx.P (oneCropLay inp ctx imin)) i (inp.M i) +
        (if inp.M i = inp.M imin then ctx.xa regs V buyer inp imin else 0)) ≤
      Finance.NinvPow k 500 := by
  have hu := h.u_pos i
  obtain ⟨-, -, hbankval, -⟩ := oneCrop_bank h imin
  have hc' := h.reloc_cmp' (Equiv.swap inp.a₀ (inp.M imin)) (fun ℓ => decide (ℓ = inp.a₀))
    (fun y => if y = inp.M imin then ctx.cv regs V buyer inp.a₀ i else 0) (fun y => by
      by_cases hy : y = inp.M imin
      · subst hy; simp
      · have : Equiv.swap inp.a₀ (inp.M imin) y ≠ inp.a₀ := by
          intro e'
          apply hy
          have := congrArg (Equiv.swap inp.a₀ (inp.M imin)) e'
          rwa [Equiv.swap_apply_self, Equiv.swap_apply_left] at this
        simp [hy, this]) hij
  have key := unit_shortfall hu hW h.hyp.e_nonneg (h.bv_nonneg i) hc'
  have hlt := Finance.baseline_shortfall_lt
    (vBank := fun i => (ctx.bv regs V buyer i + ctx.cv regs V buyer inp.a₀ i) / u i) h.hyp
    h.anchor (fun i' => by simp only [add_div]; exact le_rfl)
    (s₁ := sOne regs V buyer ctx u D sigma) (fun i' => by unfold sOne; exact le_rfl)
    (i := i) (div_pos hW hu)
  have hxi : ctx.xa regs V buyer inp imin ≤ ctx.xa regs V buyer inp i := hmin i hW
  have himi : inp.M i = inp.M imin → ctx.xa regs V buyer inp i = ctx.xa regs V buyer inp imin :=
    fun e' => by rw [inp.M.injective e']
  have hpre : ∀ y, bankTable regs V buyer (cropSt inp ctx.P (oneCropLay inp ctx imin)) i y =
      (V (buyer i)).val (evalBundle regs (ctx.P.bundle (oneCropLay inp ctx imin) y)) /
        (ctx.bv regs V buyer i + ctx.cv regs V buyer inp.a₀ i) := fun y => by
    simp only [bankTable, unitVal, hbankval]
    rfl
  rw [hpre, hpre]
  unfold oneCropLay
  unfold sOne at key hlt
  have hxa : ctx.xa regs V buyer inp i = ctx.cv regs V buyer inp.a₀ i /
      (ctx.bv regs V buyer i + ctx.cv regs V buyer inp.a₀ i) := rfl
  set W := ctx.bv regs V buyer i + ctx.cv regs V buyer inp.a₀ i with hWdef
  set Lj := (V (buyer i)).val (evalBundle regs (ctx.P.bundle
    (relocWd (ctx.swL inp) (Equiv.swap inp.a₀ (inp.M imin)) fun ℓ => decide (ℓ = inp.a₀)) j))
  set Lm := (V (buyer i)).val (evalBundle regs (ctx.P.bundle
    (relocWd (ctx.swL inp) (Equiv.swap inp.a₀ (inp.M imin)) fun ℓ => decide (ℓ = inp.a₀))
      (inp.M i)))
  have hWne : W ≠ 0 := hW.ne'
  have e1 : Lj / W + (if j = inp.M imin then ctx.xa regs V buyer inp imin else 0) =
      (Lj + (if j = inp.M imin then ctx.cv regs V buyer inp.a₀ i else 0)) / W -
        (if j = inp.M imin then ctx.xa regs V buyer inp i - ctx.xa regs V buyer inp imin
          else 0) := by
    rw [hxa]; split_ifs <;> field_simp <;> ring
  have e2 : Lm / W + (if inp.M i = inp.M imin then ctx.xa regs V buyer inp imin else 0) =
      (Lm + (if inp.M i = inp.M imin then ctx.cv regs V buyer inp.a₀ i else 0)) / W -
        (if inp.M i = inp.M imin then ctx.xa regs V buyer inp i - ctx.xa regs V buyer inp imin
          else 0) := by
    rw [hxa]; split_ifs <;> field_simp <;> ring
  rw [e1, e2]
  have t1 : 0 ≤ (if j = inp.M imin then ctx.xa regs V buyer inp i -
      ctx.xa regs V buyer inp imin else 0) := by split_ifs <;> linarith
  have t2 : (if inp.M i = inp.M imin then ctx.xa regs V buyer inp i -
      ctx.xa regs V buyer inp imin else 0) = 0 := by
    split_ifs with hh
    · rw [himi hh]; ring
    · rfl
  have t3 : (Lj + (if j = inp.M imin then ctx.cv regs V buyer inp.a₀ i else 0)) / W -
      (Lm + (if inp.M i = inp.M imin then ctx.cv regs V buyer inp.a₀ i else 0)) / W =
      ((Lj + (if j = inp.M imin then ctx.cv regs V buyer inp.a₀ i else 0)) -
        (Lm + (if inp.M i = inp.M imin then ctx.cv regs V buyer inp.a₀ i else 0))) / W := by ring
  have hdiv : (16 * (Finance.N_slots k : ℝ) * D i + sigma * (ctx.bv regs V buyer i / u i) +
      4 * D i + 10 * e * (ctx.bv regs V buyer i / u i)) / (W / u i) < Finance.NinvPow k 500 := by
    simpa [add_div] using hlt
  linarith

theorem oneCropPlanM_spec (h : CtxOK regs V buyer inp ctx u D t e sigma m)
    {mask : Fin k → Bool} {xR : Fin k → Reg}
    (hmask : ∀ i, mask i = true ↔ 0 < ctx.bv regs V buyer i + ctx.cv regs V buyer inp.a₀ i)
    (hx : ∀ i, mask i = true → RegHolds regs (xR i) (ctx.xa regs V buyer inp i))
    {imin imax : Fin k} (himin : mask imin = true) (himax : mask imax = true)
    (hmin : ∀ i, mask i = true → ctx.xa regs V buyer inp imin ≤ ctx.xa regs V buyer inp i)
    (hrange : Finance.NinvPow k 100 ≤
      ctx.xa regs V buyer inp imax - ctx.xa regs V buyer inp imin) :
    ProgSpec (oneCropPlanM buyer inp ctx mask xR imin) V regs 0 (planOps k m) fun res regs' =>
      TailPost regs regs' V buyer inp ctx.P res := by
  have hk := h.two_le
  obtain ⟨hLnone, hbankset, hbankval, hlen⟩ := oneCrop_bank h imin
  have hstOK : StageOK regs V (grpSet buyer) (cropSt inp ctx.P (oneCropLay inp ctx imin)) :=
    h.phys.stageOK _ _ _
  have hxv : ∀ i, mask i = true → 0 ≤ ctx.xa regs V buyer inp i ∧
      ctx.xa regs V buyer inp i ≤ 1 := fun i hi => by
    have h0 := h.bv_nonneg i
    have h1 := h.cv_nonneg inp.a₀ i
    have hp := (hmask i).mp hi
    exact ⟨div_nonneg h1 hp.le, (div_le_one hp).mpr (by linarith)⟩
  obtain ⟨hpR, hpsum⟩ := credit_sum_ite (M := inp.M) (imin := imin) (hx imin himin) h.zero
  have hs : Finance.NinvPow k 100 ≤ 1 - ctx.xa regs V buyer inp imin := by
    have := (hxv imax himax).2
    linarith
  have hs0 : 0 < 1 - ctx.xa regs V buyer inp imin := lt_of_lt_of_le (Finance.NinvPow_pos hk 100) hs
  have hpRlt : ∀ j, oneCropCreditR inp.M imin (xR imin) ctx.zeroR j < regs.length := fun j => by
    unfold oneCropCreditR; split_ifs; exacts [(hx imin himin).1, h.zero.1]
  have hp0 : ∀ j, 0 ≤ evalReg regs (oneCropCreditR inp.M imin (xR imin) ctx.zeroR j) := fun j => by
    rw [hpR]; split_ifs; exacts [(hxv imin himin).1, le_rfl]
  have hE : ∀ i, mask i = true → ∀ j, (i, j) ∈ inp.G →
      (bankTable regs V buyer (cropSt inp ctx.P (oneCropLay inp ctx imin)) i j +
          evalReg regs (oneCropCreditR inp.M imin (xR imin) ctx.zeroR j)) -
        (bankTable regs V buyer (cropSt inp ctx.P (oneCropLay inp ctx imin)) i (inp.M i) +
          evalReg regs (oneCropCreditR inp.M imin (xR imin) ctx.zeroR (inp.M i))) ≤
        Finance.NinvPow k 500 := fun i hi j hij => by
    rw [hpR, hpR]
    exact oneCrop_hE h (fun i' hi' => hmin i' ((hmask i').mpr hi')) ((hmask i).mp hi) hij
  have hsplit := Finance.split_error hk (a := 100) (E := Finance.NinvPow k 500) le_rfl
    (NinvPow_lt hk (by norm_num)) hs
  unfold oneCropPlanM
  refine ProgSpec.ite' (fun hall => ?_) (fun hall => ?_)
  · -- every buyer is positive on `B ∪ A`: a measured split on `(A, B)`
    have hallm : ∀ i, mask i = true := fun i => by
      have := List.all_eq_true.mp hall i (List.mem_finRange i)
      simpa using this
    have hbd := h.phys.bank_disj (.sb (.wd inp.a₀))
    rw [Phys.atomSet_sb] at hbd
    obtain ⟨-, hEτ⟩ := hsplit.2 _ le_rfl
    refine ProgSpec.bind_sub (buildMeasuredSplitPlanM_spec hk buyer (h.phys.sub_valid _)
        h.phys.bank_valid hbd.symm (bank := chartSet regs (cropSt inp ctx.P
          (oneCropLay inp ctx imin)).bank) (by rw [hbankset, Set.union_comm])
        (fun i => by rw [hbankval]; exact (hmask i).mp (hallm i))
        inp.M hpRlt hp0 (by rw [hpsum]; exact hs0) (fun i j => (i, j) ∈ inp.G)
        (bankTable regs V buyer (cropSt inp ctx.P (oneCropLay inp ctx imin)))
        (E := Finance.NinvPow k 500) (fun i j hij => hE i (hallm i) j hij)
        (d₀ := Finance.NinvPow k 100) (Finance.NinvPow_pos hk 100) ⟨imin, imax, ?_⟩
        (by rw [hpsum, tau_eq_fin]; exact hEτ.le)) (Nat.zero_le _) ?_
      fun plan regs' hp' ⟨hcells, hM, hpos, D', hD', hD1, hvalid⟩ => ProgSpec.pure_le ?_
    · have e : ∀ i, unitVal V buyer (chartSet regs (cropSt inp ctx.P (oneCropLay inp ctx imin)).bank)
          (chartSet regs (ctx.P.sub (.wd inp.a₀))) i = ctx.xa regs V buyer inp i := fun i => by
        rw [unitVal, hbankval]; rfl
      rw [e, e]; exact hrange
    · have h1 := (h.lengths.2 (.wd inp.a₀)).2.1
      have h2 := h.lengths.1
      have : splitPlanOps k (ctx.P.sub (.wd inp.a₀)).length ctx.P.bank.length ≤
          splitPlanOps k (2 * m) (2 * m) := by
        unfold splitPlanOps
        have := Nat.mul_le_mul_left k (show (ctx.P.sub (.wd inp.a₀)).length +
          ctx.P.bank.length + 4 ≤ 2 * m + 2 * m + 4 by omega)
        omega
      unfold planOps
      omega
    · obtain ⟨hβ0, -⟩ := hsplit.2 _ le_rfl
      have e1 := hstOK.bank_valid.chartSet_of_isPrefix hp'
      have e2 := bankTable_of_isPrefix hstOK hp' buyer
      have h1 := (h.lengths.2 (.wd inp.a₀)).2.1
      have h2 := h.lengths.1
      rw [← e1, ← e2, ← cropStC_toStageState] at hvalid
      refine ⟨⟨_, rfl⟩, ?_, hM, hpos, _, _, ?_, hvalid⟩
      · rw [cells_length_two hcells]
        exact ctx.P.sub_add_bank_le _
      · rw [hpsum]
        refine hβ0.trans ?_
        have hk2 : (0 : ℝ) < 1000 * (k : ℝ) ^ 2 := by positivity
        apply div_le_div_of_nonneg_right _ hk2.le
        exact mul_le_mul_of_nonneg_left hD' hs0.le
  · -- some buyer is null on `B ∪ A`: separate the null buyers
    have hnot : ∃ i, mask i = false := by
      by_contra hc
      push Not at hc
      exact hall (List.all_eq_true.mpr fun i _ => by simpa using hc i)
    obtain ⟨i₁, hi₁⟩ := hnot
    have hi₀ : mask ctx.i₀ = true := by
      rw [hmask]
      have := h.anchor.last_pos hk h.hyp.t_pos h.hyp.b_nonneg
      have hu := h.u_pos ctx.i₀
      have h0 := h.bv_nonneg ctx.i₀
      have : 0 < ctx.cv regs V buyer inp.a₀ ctx.i₀ := by
        have := (div_pos_iff_of_pos_right hu).mp this
        exact this
      linarith
    have hcard : 0 < (Finset.univ.filter fun i => mask i = true).card ∧
        (Finset.univ.filter fun i => mask i = true).card < k := by
      refine ⟨Finset.card_pos.mpr ⟨ctx.i₀, by simp [hi₀]⟩, ?_⟩
      have := Finset.card_lt_card (s := Finset.univ.filter fun i => mask i = true)
        (t := Finset.univ) ⟨Finset.filter_subset _ _, fun hsub => by
          have := hsub (Finset.mem_univ i₁)
          simp [hi₁] at this⟩
      simpa using this
    refine ProgSpec.bind_sub (buildNullSeparationPlanM_spec' buyer hstOK.bank_valid hcard
        (fun i hi => by
          rw [hbankval]; exact (hmask i).mp (by simpa using hi)) inp.M
        (fun i j => (i, j) ∈ inp.G)
        (bankTable regs V buyer (cropSt inp ctx.P (oneCropLay inp ctx imin)))
        (fun i hi j _ => by
          have hz : ctx.bv regs V buyer i + ctx.cv regs V buyer inp.a₀ i = 0 := by
            have := (hmask i).not.mp (by simpa using hi)
            have h0 := h.bv_nonneg i
            have h1 := h.cv_nonneg inp.a₀ i
            linarith [not_lt.mp this]
          simp only [bankTable, unitVal, hbankval, hz, div_zero, le_refl])
        hpRlt hp0 (by rw [hpsum]; exact hs0) (E := Finance.NinvPow k 500)
        (fun i hi j hij => hE i (by simpa using hi) j hij)
        (by rw [hpsum, tau_eq_fin]; exact hsplit.1.le)) (Nat.zero_le _)
        (by unfold planOps; omega)
      fun plan regs' hp' ⟨hcells, hpos, hM, hvalid⟩ => ProgSpec.pure_le ?_
    have e1 := hstOK.bank_valid.chartSet_of_isPrefix hp'
    have e2 := bankTable_of_isPrefix hstOK hp' buyer
    rw [← e1, ← e2, ← cropStC_toStageState] at hvalid
    refine ⟨⟨_, rfl⟩, ?_, hM, ?_, by rw [hpos]; exact hcard.1,
      by rw [hpos]; exact hcard.2, ?_, _, _, ?_, hvalid⟩
    · rw [hcells, Fin.sum_univ_one]
      exact Phys.length_bankChart_le_partSegs _
    · rw [hpos, cropStC_bank]
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, e1, hbankval]
      exact hmask i
    · -- a null buyer values `B` and the anchor at `0`
      intro a ha b hab
      have hm : ¬ 0 < ctx.bv regs V buyer a + ctx.cv regs V buyer inp.a₀ a := fun hlt =>
        ha (by rw [hpos]; simpa using (hmask a).mpr hlt)
      have h0 := h.bv_nonneg a
      have h1 := h.cv_nonneg inp.a₀ a
      have hb0 : ctx.bv regs V buyer a = 0 := by linarith [not_lt.mp hm]
      have hA0 : ctx.cv regs V buyer inp.a₀ a = 0 := by linarith [not_lt.mp hm]
      rw [hM]
      exact h.null_fav_st hp' (Equiv.swap inp.a₀ (inp.M imin)) (fun ℓ => decide (ℓ = inp.a₀))
        hb0 hA0 (fun ℓ hℓ => by rw [of_decide_eq_true hℓ]; exact hA0) hab
    · rw [hpsum]
      have h1 := Finance.NinvPow_succ_le hk (a := 5100) (b := 100) (by norm_num)
      have h5 := Finance.NinvPow_pos hk 5100
      linarith

end OneCrop

/-! ## Proportions -/

/-- Entrywise sums of two register families. -/
def sumRegsM (aR bR : Fin k → Reg) : ProgM n (Fin k → Reg) :=
  tabulateM k fun i => emitAdd (aR i) (bR i)

theorem sumRegsM_spec {regs : List ℝ} {aR bR : Fin k → Reg} {a b : Fin k → ℝ}
    (ha : ∀ i, RegHolds regs (aR i) (a i)) (hb : ∀ i, RegHolds regs (bR i) (b i)) :
    ProgSpec (sumRegsM aR bR) V regs 0 (k * 1) fun sR regs' =>
      ∀ i, RegHolds regs' (sR i) (a i + b i) := by
  refine tabulateM_spec (fun i r regs' => RegHolds regs' r (a i + b i))
    (fun _ _ _ _ hp h => h.mono hp) fun i regsC hpC => ?_
  refine (emitAdd_spec ((ha i).mono hpC).1 ((hb i).mono hpC).1).weaken fun r regs' _ hr =>
    ⟨hr.1, ?_⟩
  rw [hr.2, ((ha i).mono hpC).2, ((hb i).mono hpC).2]

/-- The rows with a positive denominator, and the proportions on them. -/
def ratioM (zeroR : Reg) (numR denR : Fin k → Reg) : ProgM n ((Fin k → Bool) × (Fin k → Reg)) := do
  let mask ← tabulateM k fun i => emitLt zeroR (denR i)
  let xR ← tabulateM k fun i => if mask i then emitDiv (numR i) (denR i) else pure zeroR
  pure (mask, xR)

theorem ratioM_spec {regs : List ℝ} {zeroR : Reg} (hz : RegHolds regs zeroR 0)
    {numR denR : Fin k → Reg} {num den : Fin k → ℝ} (hnum : ∀ i, RegHolds regs (numR i) (num i))
    (hden : ∀ i, RegHolds regs (denR i) (den i)) :
    ProgSpec (ratioM zeroR numR denR) V regs 0 (k * 1 + k * 1) fun out regs' =>
      (∀ i, out.1 i = true ↔ 0 < den i) ∧ (∀ i, out.2 i < regs'.length) ∧
        ∀ i, out.1 i = true → RegHolds regs' (out.2 i) (num i / den i) := by
  unfold ratioM
  refine ProgSpec.bind_sub (tabulateM_spec (op := 1) (fun i b _ => (b = true ↔ 0 < den i))
      (fun _ _ _ _ _ h => h) fun i regsC hpC => ?_) (Nat.zero_le _) (by omega)
    fun mask r₁ hp₁ hmask => ?_
  · refine (emitLt_spec ((hz.mono hpC).1) ((hden i).mono hpC).1).weaken fun b _ _ ⟨_, hb, _⟩ => ?_
    rw [hb, (hz.mono hpC).2, ((hden i).mono hpC).2]
  refine ProgSpec.bind_sub (tabulateM_spec (op := 1) (fun i r regs' => r < regs'.length ∧
      (mask i = true → RegHolds regs' r (num i / den i)))
      (fun _ _ _ _ hp h => ⟨lt_length_of_isPrefix hp h.1, fun hm => (h.2 hm).mono hp⟩)
      fun i regsC hpC => ?_) (Nat.zero_le _) (by omega) fun xR r₂ hp₂ hxR =>
    ProgSpec.pure_le ⟨hmask, fun i => (hxR i).1, fun i hm => (hxR i).2 hm⟩
  have hpC' := hp₁.trans hpC
  refine ProgSpec.ite' (fun hm => ?_) (fun hm => ProgSpec.pure_le ⟨(hz.mono hpC').1,
    fun hm' => absurd hm' hm⟩)
  have hd0 : 0 < den i := (hmask i).mp hm
  refine (emitDiv_spec ((hnum i).mono hpC').1 ((hden i).mono hpC').1
    (by rw [((hden i).mono hpC').2]; exact hd0.ne')).weaken fun r regs' _ hr =>
      ⟨hr.1, fun _ => ⟨hr.1, ?_⟩⟩
  rw [hr.2, ((hnum i).mono hpC').2, ((hden i).mono hpC').2]

/-! ## Two crops (lines 674–689) -/

/-- The two-crop test of the companion `R_ℓ`: the proportion `z` of `R_ℓ` in `B ∪ A ∪ R_ℓ` on the
rows positive there, its extremes, and whether its range is at least `N^{-20}`. -/
def twoCropTestM (zeroR N20R : Reg) (sBA : Fin k → Reg) (cRℓ : Fin k → Reg) :
    ProgM n (((Fin k → Bool) × (Fin k → Reg) × Option (Fin k × Fin k)) × Bool) := do
  let sR ← sumRegsM sBA cRℓ
  let mz ← ratioM zeroR cRℓ sR
  let ext ← extremesM mz.1 mz.2
  match ext with
  | none => pure ((mz.1, mz.2, none), false)
  | some (izmin, izmax) => do
    let d ← emitSub (mz.2 izmax) (mz.2 izmin)
    let big ← emitLe N20R d
    pure ((mz.1, mz.2, some (izmin, izmax)), big)

/-- What the two-crop test of a companion establishes. -/
def TwoTestPost (den num : Fin k → ℝ)
    (out : (Fin k → Bool) × (Fin k → Reg) × Option (Fin k × Fin k)) (regs' : List ℝ) : Prop :=
  (∀ i, out.1 i = true ↔ 0 < den i) ∧ (∀ i, out.2.1 i < regs'.length) ∧
    (∀ i, out.1 i = true → RegHolds regs' (out.2.1 i) (num i / den i)) ∧
    (∀ izmin izmax, out.2.2 = some (izmin, izmax) → out.1 izmin = true ∧ out.1 izmax = true ∧
      ∀ i, out.1 i = true → num izmin / den izmin ≤ num i / den i ∧
        num i / den i ≤ num izmax / den izmax) ∧
    (out.2.2 = none → ∀ i, out.1 i = false)

theorem twoCropTestM_spec {regs : List ℝ} {zeroR N20R : Reg} (hz : RegHolds regs zeroR 0)
    (hN : RegHolds regs N20R (Finance.NinvPow k 20)) {sBA cRℓ : Fin k → Reg} {s₀ r : Fin k → ℝ}
    (hs : ∀ i, RegHolds regs (sBA i) (s₀ i)) (hr : ∀ i, RegHolds regs (cRℓ i) (r i)) :
    ProgSpec (twoCropTestM zeroR N20R sBA cRℓ) V regs 0 (5 * k + 2) fun res regs' =>
      TwoTestPost (fun i => s₀ i + r i) r res.1 regs' ∧
        (res.2 = true ↔ ∃ i j, 0 < s₀ i + r i ∧ 0 < s₀ j + r j ∧
          Finance.NinvPow k 20 ≤ r i / (s₀ i + r i) - r j / (s₀ j + r j)) := by
  unfold twoCropTestM
  refine ProgSpec.bind_sub (sumRegsM_spec hs hr) (Nat.zero_le _) (by omega)
    fun sR r₁ hp₁ hsR => ?_
  refine ProgSpec.bind_sub (ratioM_spec (hz.mono hp₁) (fun i => (hr i).mono hp₁) hsR)
    (Nat.zero_le _) (by omega) fun mz r₂ hp₂ ⟨hm, hlt, hx⟩ => ?_
  refine ProgSpec.bind_sub (extremesM_spec mz.1 hlt) (Nat.zero_le _) (by omega)
    fun ext r₃ _ ⟨hr₃, hext⟩ => ?_
  subst hr₃
  have hval : ∀ i, mz.1 i = true → evalReg r₃ (mz.2 i) = r i / (s₀ i + r i) := fun i hi =>
    (hx i hi).2
  match ext, hext with
  | none, hext =>
    refine ProgSpec.pure_le ⟨⟨hm, hlt, hx, (fun _ _ h => by cases h), fun _ i => hext i i.2⟩, ?_⟩
    simp only [Bool.false_eq_true, false_iff, not_exists, not_and]
    intro i j hi _ _
    have := hext i i.2
    rw [(hm i).mpr hi] at this
    cases this
  | some (izmin, izmax), ⟨h1, h2, h3⟩ =>
    refine ProgSpec.bind_sub (emitSub_spec (hlt izmax) (hlt izmin)) (Nat.zero_le _) (by omega)
      fun d r₄ hp₄ ⟨hd, hdv⟩ => ?_
    refine ProgSpec.bind_sub (emitLe_spec ((hN.mono hp₁).mono (hp₂.trans hp₄)).1 hd)
      (Nat.zero_le _) (by omega) fun big r₅ _ ⟨hr₅, hb, _⟩ => ?_
    subst hr₅
    have hext' : ∀ i, mz.1 i = true → r izmin / (s₀ izmin + r izmin) ≤ r i / (s₀ i + r i) ∧
        r i / (s₀ i + r i) ≤ r izmax / (s₀ izmax + r izmax) := fun i hi => by
      have := h3 i i.2 hi
      simp only [hval i hi, hval izmin h1, hval izmax h2] at this
      exact this
    refine ProgSpec.pure_le ⟨⟨hm, fun i => lt_length_of_isPrefix hp₄ (hlt i),
      fun i hi => (hx i hi).mono hp₄, fun a b hab => ?_, fun h' => by cases h'⟩, ?_⟩
    · cases hab
      exact ⟨h1, h2, hext'⟩
    · rw [hb, ((hN.mono hp₁).mono (hp₂.trans hp₄)).2, hdv, hval izmax h2, hval izmin h1]
      constructor
      · exact fun hle => ⟨izmax, izmin, (hm izmax).mp h2, (hm izmin).mp h1, hle⟩
      · rintro ⟨i, j, hi, hj, hle⟩
        have a1 := (hext' i ((hm i).mpr hi)).2
        have a2 := (hext' j ((hm j).mpr hj)).1
        linarith

/-- The relocation of the two-crop withdrawal: the anchor parent to the label `hiL`, then the
companion parent `ℓ` to the label `loL`. -/
def twoCropPerm (a₀ ℓ hiL loL : Fin k) : Equiv.Perm (Fin k) :=
  Equiv.swap (Equiv.swap a₀ hiL ℓ) loL * Equiv.swap a₀ hiL

theorem twoCropPerm_apply {a₀ ℓ hiL loL : Fin k} (hℓ : ℓ ≠ a₀) (hne : hiL ≠ loL) :
    twoCropPerm a₀ ℓ hiL loL a₀ = hiL ∧ twoCropPerm a₀ ℓ hiL loL ℓ = loL := by
  constructor
  · show Equiv.swap (Equiv.swap a₀ hiL ℓ) loL (Equiv.swap a₀ hiL a₀) = hiL
    rw [Equiv.swap_apply_left]
    apply Equiv.swap_apply_of_ne_of_ne _ hne
    intro e
    have := congrArg (Equiv.swap a₀ hiL) e
    rw [Equiv.swap_apply_self, Equiv.swap_apply_right] at this
    exact hℓ this.symm
  · show Equiv.swap (Equiv.swap a₀ hiL ℓ) loL (Equiv.swap a₀ hiL ℓ) = loL
    exact Equiv.swap_apply_left _ _

/-- The two-crop layout. -/
def twoCropLay (inp : FinIn n k) (ctx : FinCtx n k) (ℓ izmax izmin : Fin k) : Lay k :=
  relocWd (ctx.swL inp) (twoCropPerm inp.a₀ ℓ (inp.M izmax) (inp.M izmin))
    fun ℓ' => decide (ℓ' = inp.a₀) || decide (ℓ' = ℓ)

/-- The credits `c_A` on the label `M izmax` and `c_R` on `M izmin`. -/
def twoCropCreditR (M : Equiv.Perm (Fin k)) (izmax izmin : Fin k) (cAR cRR zeroR : Reg) :
    Fin k → Reg :=
  fun j => if j = M izmax then cAR else if j = M izmin then cRR else zeroR

/-- **Two crops**, given the register of `c_A`: a measured split on `(R_ℓ, B ∪ A)`, or a
separation of the null buyers on `B ∪ A ∪ R_ℓ`. -/
def twoCropBranchM (buyer : Fin k → Fin n) (inp : FinIn n k) (ctx : FinCtx n k) (ℓ : Fin k)
    (mask : Fin k → Bool) (zR : Fin k → Reg) (izmin izmax : Fin k) (cA : Reg) :
    ProgM n (FinResult n k) :=
  if (List.finRange k).all mask then do
    let plan ← buildMeasuredSplitPlanM buyer (ctx.P.sub (.wd ℓ))
      (ctx.P.bank ++ ctx.P.sub (.wd inp.a₀)) inp.M
      (twoCropCreditR inp.M izmax izmin cA (zR izmin) ctx.zeroR)
    pure (.split2 plan (cropStC inp ctx.P (twoCropLay inp ctx ℓ izmax izmin)))
  else do
    let plan ← buildNullSeparationPlanM (cropSt inp ctx.P (twoCropLay inp ctx ℓ izmax izmin)).bank
      (Finset.univ.filter fun i => mask i = true) inp.M
      (twoCropCreditR inp.M izmax izmin cA (zR izmin) ctx.zeroR)
    pure (.split1 plan (cropStC inp ctx.P (twoCropLay inp ctx ℓ izmax izmin)))

/-- **Two crops**: compute `c_A = x_{i₀}(1 - z_max)` and run the branch. -/
def twoCropPlanM (buyer : Fin k → Fin n) (inp : FinIn n k) (ctx : FinCtx n k) (ℓ : Fin k)
    (mask : Fin k → Bool) (zR xR : Fin k → Reg) (izmin izmax : Fin k) :
    ProgM n (FinResult n k) := do
  let one ← emitConst 1
  let omz ← emitSub one (zR izmax)
  let cA ← emitMul (xR ctx.i₀) omz
  twoCropBranchM buyer inp ctx ℓ mask zR izmin izmax cA

/-- Credit registers holding `twoCropCredit`. -/
theorem twoCredit_vals {M : Equiv.Perm (Fin k)} {izmax izmin : Fin k} (hne : M izmax ≠ M izmin)
    {regs : List ℝ} {cAR cRR zeroR : Reg} {cA cR : ℝ} (hA : RegHolds regs cAR cA)
    (hR : RegHolds regs cRR cR) (hz : RegHolds regs zeroR 0) :
    (∀ j, twoCropCreditR M izmax izmin cAR cRR zeroR j < regs.length) ∧
    (∀ j, evalReg regs (twoCropCreditR M izmax izmin cAR cRR zeroR j) =
      Finance.twoCropCredit M izmax izmin cA cR j) ∧
    ∑ j, evalReg regs (twoCropCreditR M izmax izmin cAR cRR zeroR j) = cA + cR := by
  have hne' : izmax ≠ izmin := fun e => hne (by rw [e])
  have e : ∀ j, evalReg regs (twoCropCreditR M izmax izmin cAR cRR zeroR j) =
      Finance.twoCropCredit M izmax izmin cA cR j := fun j => by
    unfold twoCropCreditR Finance.twoCropCredit
    by_cases h1 : j = M izmax
    · subst h1
      simp [hne', hA.2]
    · by_cases h2 : j = M izmin
      · subst h2
        simp [Ne.symm hne', hR.2]
      · simp [h1, h2, hz.2]
  refine ⟨fun j => ?_, e, by simp only [e, Finance.twoCropCredit_sum]⟩
  unfold twoCropCreditR
  split_ifs
  exacts [hA.1, hR.1, hz.1]

section TwoCrops

variable {regs : List ℝ} {buyer : Fin k → Fin n} {inp : FinIn n k} {ctx : FinCtx n k}
  {u D : Fin k → ℝ} {t e sigma : ℝ} {m : ℕ}

theorem twoCrop_bank (h : CtxOK regs V buyer inp ctx u D t e sigma m) {ℓ : Fin k}
    (hℓ : ℓ ≠ inp.a₀) (izmax izmin : Fin k) :
    (∀ p, (twoCropLay inp ctx ℓ izmax izmin).sh p = none ↔
      ∃ ℓ', p = .wd ℓ' ∧ (fun ℓ' => decide (ℓ' = inp.a₀) || decide (ℓ' = ℓ)) ℓ' = true) ∧
    chartSet regs (cropSt inp ctx.P (twoCropLay inp ctx ℓ izmax izmin)).bank =
      chartSet regs ctx.P.bank ∪ (chartSet regs (ctx.P.sub (.wd inp.a₀)) ∪
        chartSet regs (ctx.P.sub (.wd ℓ))) ∧
    (∀ i, (V (buyer i)).val (chartSet regs (cropSt inp ctx.P
      (twoCropLay inp ctx ℓ izmax izmin)).bank) =
      ctx.bv regs V buyer i + ctx.cv regs V buyer inp.a₀ i + ctx.cv regs V buyer ℓ i) ∧
    (cropSt inp ctx.P (twoCropLay inp ctx ℓ izmax izmin)).bank.length ≤ (k + 1) * (m + 1) := by
  have hLnone := relocWd_sh_none (ctx.swL inp) (fun p _ => swLay_sh_ne_none _ _ _ p)
    (twoCropPerm inp.a₀ ℓ (inp.M izmax) (inp.M izmin))
    fun ℓ' => decide (ℓ' = inp.a₀) || decide (ℓ' = ℓ)
  have hfilt : (Finset.univ.filter fun ℓ' : Fin k =>
      (decide (ℓ' = inp.a₀) || decide (ℓ' = ℓ)) = true) = {inp.a₀, ℓ} := by
    ext ℓ'; simp
  refine ⟨hLnone, ?_, fun i => ?_, length_bankChart_wd hLnone h.lengths.1
    fun ℓ' => (h.lengths.2 (.wd ℓ')).2.1⟩
  · simp only [cropSt, twoCropLay]
    rw [chartSet_bankChart_wd hLnone, hfilt]
    simp
  · simp only [cropSt, twoCropLay]
    rw [val_bankChart_wd h.phys _ hLnone]
    have : (∑ ℓ' : Fin k, if (decide (ℓ' = inp.a₀) || decide (ℓ' = ℓ)) = true then
        ctx.P.sv regs (V (buyer i)) (.wd ℓ') else 0) =
        ctx.P.sv regs (V (buyer i)) (.wd inp.a₀) + ctx.P.sv regs (V (buyer i)) (.wd ℓ) := by
      rw [Fintype.sum_eq_add inp.a₀ ℓ (Ne.symm hℓ) fun x ⟨hx1, hx2⟩ => by simp [hx1, hx2]]
      simp [Ne.symm hℓ, hℓ]
    rw [this]
    simp only [FinCtx.bv, FinCtx.cv, Phys.sv]
    ring

end TwoCrops

/-- `ShortfallLE` for a row restricted to its open labels. -/
theorem shortfallLE_open {T : Fin k → ℝ} {m : Fin k} {E : ℝ} (O : Fin k → Prop) [DecidablePred O]
    (hm : O m) (hE : 0 ≤ E) (h : ∀ j, O j → T j - T m ≤ E) :
    Finance.ShortfallLE (fun j => if O j then T j else T m) (fun _ => 0) m E := by
  intro j
  simp only [hm, ite_true, add_zero]
  split_ifs with hj
  · linarith [h j hj]
  · linarith

section TwoCrops

variable {regs : List ℝ} {buyer : Fin k → Fin n} {inp : FinIn n k} {ctx : FinCtx n k}
  {u D : Fin k → ℝ} {t e sigma : ℝ} {m : ℕ}

theorem sOne_nonneg (h : CtxOK regs V buyer inp ctx u D t e sigma m) (i : Fin k) :
    0 ≤ sOne regs V buyer ctx u D sigma i := by
  unfold sOne
  have h1 := h.hyp.D_nonneg i
  have h2 := h.hyp.sigma_nonneg
  have h3 := h.hyp.b_nonneg i
  have h4 : (0 : ℝ) ≤ Finance.N_slots k := Nat.cast_nonneg _
  positivity

/-- The comparisons of the two-crop plan: below `N^{-500} + 2 N^{-100}` on every positive row. -/
theorem twoCrop_hE (h : CtxOK regs V buyer inp ctx u D t e sigma m) {ℓ : Fin k}
    (hℓ : ℓ ≠ inp.a₀) {izmax izmin : Fin k} (hne : inp.M izmax ≠ inp.M izmin)
    (hx : ∀ i, 0 < ctx.bv regs V buyer i + ctx.cv regs V buyer inp.a₀ i →
      |ctx.xa regs V buyer inp i - ctx.xa regs V buyer inp ctx.i₀| ≤ Finance.NinvPow k 100)
    (hmax : ∀ i ∈ Finance.posBAR (ctx.bv regs V buyer) (ctx.cv regs V buyer inp.a₀)
        (ctx.cv regs V buyer ℓ),
      Finance.zR (ctx.bv regs V buyer) (ctx.cv regs V buyer inp.a₀) (ctx.cv regs V buyer ℓ) i ≤
        Finance.zR (ctx.bv regs V buyer) (ctx.cv regs V buyer inp.a₀) (ctx.cv regs V buyer ℓ)
          izmax)
    (hmin : ∀ i ∈ Finance.posBAR (ctx.bv regs V buyer) (ctx.cv regs V buyer inp.a₀)
        (ctx.cv regs V buyer ℓ),
      Finance.zR (ctx.bv regs V buyer) (ctx.cv regs V buyer inp.a₀) (ctx.cv regs V buyer ℓ)
          izmin ≤
        Finance.zR (ctx.bv regs V buyer) (ctx.cv regs V buyer inp.a₀) (ctx.cv regs V buyer ℓ) i)
    (hzmax : izmax ∈ Finance.posBAR (ctx.bv regs V buyer) (ctx.cv regs V buyer inp.a₀)
        (ctx.cv regs V buyer ℓ))
    {i j : Fin k} (hW : 0 < ctx.bv regs V buyer i + ctx.cv regs V buyer inp.a₀ i +
      ctx.cv regs V buyer ℓ i) (hij : (i, j) ∈ inp.G) :
    (bankTable regs V buyer (cropSt inp ctx.P (twoCropLay inp ctx ℓ izmax izmin)) i j +
        Finance.twoCropCredit inp.M izmax izmin
          (ctx.xa regs V buyer inp ctx.i₀ *
            (1 - Finance.zR (ctx.bv regs V buyer) (ctx.cv regs V buyer inp.a₀)
              (ctx.cv regs V buyer ℓ) izmax))
          (Finance.zR (ctx.bv regs V buyer) (ctx.cv regs V buyer inp.a₀)
            (ctx.cv regs V buyer ℓ) izmin) j) -
      (bankTable regs V buyer (cropSt inp ctx.P (twoCropLay inp ctx ℓ izmax izmin)) i (inp.M i) +
        Finance.twoCropCredit inp.M izmax izmin
          (ctx.xa regs V buyer inp ctx.i₀ *
            (1 - Finance.zR (ctx.bv regs V buyer) (ctx.cv regs V buyer inp.a₀)
              (ctx.cv regs V buyer ℓ) izmax))
          (Finance.zR (ctx.bv regs V buyer) (ctx.cv regs V buyer inp.a₀)
            (ctx.cv regs V buyer ℓ) izmin) (inp.M i)) ≤
      Finance.NinvPow k 500 + 2 * Finance.NinvPow k 100 := by
  have hu := h.u_pos i
  obtain ⟨-, -, hbankval, -⟩ := twoCrop_bank h hℓ izmax izmin
  obtain ⟨hπa, hπℓ⟩ := twoCropPerm_apply hℓ hne (a₀ := inp.a₀)
  have hcS : ∀ y, (if (fun ℓ' => decide (ℓ' = inp.a₀) || decide (ℓ' = ℓ))
      ((twoCropPerm inp.a₀ ℓ (inp.M izmax) (inp.M izmin)).symm y) = true then
      ctx.cv regs V buyer ((twoCropPerm inp.a₀ ℓ (inp.M izmax) (inp.M izmin)).symm y) i else 0) =
      (if y = inp.M izmax then ctx.cv regs V buyer inp.a₀ i else 0) +
        (if y = inp.M izmin then ctx.cv regs V buyer ℓ i else 0) := fun y => by
    set π := twoCropPerm inp.a₀ ℓ (inp.M izmax) (inp.M izmin)
    have hne' : izmax ≠ izmin := fun e' => hne (by rw [e'])
    by_cases h1 : y = inp.M izmax
    · subst h1
      have hy : π.symm (inp.M izmax) = inp.a₀ := by rw [← hπa, Equiv.symm_apply_apply]
      simp [hy, hne']
    · by_cases h2 : y = inp.M izmin
      · subst h2
        have hy : π.symm (inp.M izmin) = ℓ := by rw [← hπℓ, Equiv.symm_apply_apply]
        simp [hy, Ne.symm hne']
      · have hy1 : π.symm y ≠ inp.a₀ := fun e' => h1 (by rw [← hπa, ← e', Equiv.apply_symm_apply])
        have hy2 : π.symm y ≠ ℓ := fun e' => h2 (by rw [← hπℓ, ← e', Equiv.apply_symm_apply])
        simp [hy1, hy2, h1, h2]
  have hlt := Finance.baseline_shortfall_lt
    (vBank := fun i => (ctx.bv regs V buyer i + ctx.cv regs V buyer inp.a₀ i +
      ctx.cv regs V buyer ℓ i) / u i) h.hyp h.anchor (fun i' => by
      simp only [add_div]
      have : 0 ≤ ctx.cv regs V buyer ℓ i' / u i' := div_nonneg (h.cv_nonneg ℓ i') (h.u_pos i').le
      linarith)
    (s₁ := sOne regs V buyer ctx u D sigma) (fun i' => by unfold sOne; exact le_rfl)
    (i := i) (div_pos hW hu)
  set W := ctx.bv regs V buyer i + ctx.cv regs V buyer inp.a₀ i + ctx.cv regs V buyer ℓ i
    with hWdef
  set E := (sOne regs V buyer ctx u D sigma i + 10 * e * (ctx.bv regs V buyer i / u i)) /
    (W / u i) with hE
  have hE0 : 0 ≤ E := div_nonneg (add_nonneg (sOne_nonneg h i)
    (mul_nonneg (mul_nonneg (by norm_num) h.hyp.e_nonneg) (div_nonneg (h.bv_nonneg i) hu.le)))
    (div_pos hW hu).le
  have hElt : E < Finance.NinvPow k 500 := hlt
  set Lv : Fin k → ℝ := fun y => (V (buyer i)).val (evalBundle regs
    (ctx.P.bundle (twoCropLay inp ctx ℓ izmax izmin) y)) with hLv
  set Y : Fin k → ℝ := fun y => Lv y + ((if y = inp.M izmax then ctx.cv regs V buyer inp.a₀ i
    else 0) + (if y = inp.M izmin then ctx.cv regs V buyer ℓ i else 0)) with hY
  have hT := shortfallLE_open (T := fun y => Y y / W) (m := inp.M i) (E := E)
    (fun y => (i, y) ∈ inp.G) (h.matched i) hE0 (fun y hy => by
      have := h.reloc_cmp' (twoCropPerm inp.a₀ ℓ (inp.M izmax) (inp.M izmin))
        (fun ℓ' => decide (ℓ' = inp.a₀) || decide (ℓ' = ℓ)) _ hcS hy
      have k2 := unit_shortfall hu hW h.hyp.e_nonneg (h.bv_nonneg i) this
      simp only [hY, hLv]
      rw [← sub_div]
      exact k2)
  have hsh := Finance.twoCrop_shortfall (b := ctx.bv regs V buyer)
    (vA := ctx.cv regs V buyer inp.a₀) (vR := ctx.cv regs V buyer ℓ) inp.M.injective
    (i₀ := ctx.i₀) (h.bv_nonneg) (h.cv_nonneg inp.a₀) (h.cv_nonneg ℓ)
    (Finance.NinvPow_pos h.two_le 100).le
    (fun i' hi' => hx i' (Finance.mem_posBA.mp hi')) hmax hmin hzmax hne
    (Finance.mem_posBAR.mpr hW) hT j
  have hpre : ∀ y, bankTable regs V buyer (cropSt inp ctx.P (twoCropLay inp ctx ℓ izmax izmin))
      i y = Lv y / W := fun y => by
    simp only [bankTable, unitVal, hbankval]
    rfl
  rw [hpre, hpre]
  have e1 : ∀ y, (i, y) ∈ inp.G → Finance.twoCropTable inp.M izmax izmin
      (Finance.yA (ctx.bv regs V buyer) (ctx.cv regs V buyer inp.a₀) (ctx.cv regs V buyer ℓ) i)
      (Finance.zR (ctx.bv regs V buyer) (ctx.cv regs V buyer inp.a₀) (ctx.cv regs V buyer ℓ) i)
      (fun y => if (i, y) ∈ inp.G then Y y / W else Y (inp.M i) / W) y = Lv y / W := by
    intro y hy
    simp only [Finance.twoCropTable, Finance.yA, Finance.zR, hy, ite_true, hY]
    rw [← hWdef]
    have hWne : W ≠ 0 := hW.ne'
    split_ifs <;> field_simp <;> ring
  rw [e1 j hij, e1 (inp.M i) (h.matched i)] at hsh
  have xeq : Finance.xA (ctx.bv regs V buyer) (ctx.cv regs V buyer inp.a₀) ctx.i₀ =
      ctx.xa regs V buyer inp ctx.i₀ := rfl
  rw [xeq] at hsh
  simp only [zero_add] at hsh
  linarith

end TwoCrops

/-! ## Prefix stability of the context -/

section CtxMono

variable {regs regs' : List ℝ} {B : Finset (Fin n)} {P : Phys n k}

theorem PhysValid.sv_eq (h : PhysValid regs V B P) (hp : regs <+: regs') (v : CakeValuation)
    (p : PId k) : P.sv regs' v p = P.sv regs v p := by
  unfold Phys.sv; rw [(h.sub_valid p).chartSet_of_isPrefix hp]

theorem PhysValid.pv_eq' (h : PhysValid regs V B P) (hp : regs <+: regs') (v : CakeValuation)
    (p : PId k) : P.pv regs' v p = P.pv regs v p := by
  unfold Phys.pv
  rw [(h.sub_valid p).chartSet_of_isPrefix hp, (h.pre_valid p).chartSet_of_isPrefix hp,
    (h.post_valid p).chartSet_of_isPrefix hp]

theorem PhysValid.bundle_eq (h : PhysValid regs V B P) (hp : regs <+: regs') (L : Lay k)
    (x : Fin k) : evalBundle regs' (P.bundle L x) = evalBundle regs (P.bundle L x) :=
  Set.iUnion₂_congr fun I hI => RegInterval.toSet_of_isPrefix hp (h.bundle_valid L x I hI)

variable {buyer : Fin k → Fin n} {inp : FinIn n k} {ctx : FinCtx n k}
  {u D : Fin k → ℝ} {t e sigma : ℝ} {m : ℕ}

theorem CtxOK.bv_eq (h : CtxOK regs V buyer inp ctx u D t e sigma m) (hp : regs <+: regs') :
    ctx.bv regs' V buyer = ctx.bv regs V buyer := by
  funext i; unfold FinCtx.bv; rw [h.phys.bank_valid.chartSet_of_isPrefix hp]

theorem CtxOK.cv_eq (h : CtxOK regs V buyer inp ctx u D t e sigma m) (hp : regs <+: regs') :
    ctx.cv regs' V buyer = ctx.cv regs V buyer := by
  funext ℓ i; unfold FinCtx.cv; rw [h.phys.sv_eq hp]

theorem CtxOK.xa_eq (h : CtxOK regs V buyer inp ctx u D t e sigma m) (hp : regs <+: regs') :
    ctx.xa regs' V buyer inp = ctx.xa regs V buyer inp := by
  funext i; unfold FinCtx.xa; rw [h.bv_eq hp, h.cv_eq hp]

theorem CtxOK.mono (h : CtxOK regs V buyer inp ctx u D t e sigma m) (hp : regs <+: regs') :
    CtxOK regs' V buyer inp ctx u D t e sigma m := by
  have hb := h.bv_eq hp
  have hc := h.cv_eq hp
  have hs := h.phys.sv_eq hp
  have hpv := h.phys.pv_eq' hp
  refine ⟨h.two_le, h.phys.of_isPrefix hp, h.wd_pre, h.lengths, h.zero.mono hp, h.t_reg.mono hp,
    fun i => (h.u_reg i).mono hp, h.u_pos, fun i => by rw [hb]; exact (h.b_reg i).mono hp,
    fun ℓ i => by rw [hc]; exact (h.c_reg ℓ i).mono hp, fun i x => ?_, by rw [hb]; exact h.hyp,
    by rw [hb, hc]; exact h.anchor, fun ℓ => by rw [hc]; exact h.comp ℓ, fun i j hij => ?_,
    h.matched, fun i p q => by rw [hpv, hpv, hb]; exact h.diam i p q,
    fun i => by rw [hs, hs]; exact h.wit_all i, by rw [hs, hs]; exact h.wit_ref,
    by rw [hs, hs]; exact h.wit_last⟩
  · obtain ⟨h1, h2⟩ := h.T_reg i x
    refine ⟨lt_length_of_isPrefix hp h1, ?_⟩
    rw [evalReg_of_isPrefix hp h1, h2, h.phys.bundle_eq hp]
  · rw [evalReg_of_isPrefix hp (h.T_reg i j).1, evalReg_of_isPrefix hp (h.T_reg i (inp.M i)).1,
      hb]
    exact h.short i j hij

end CtxMono

theorem small_two_crop (hk : 2 ≤ k) :
    Finance.NinvPow k 500 + 2 * Finance.NinvPow k 100 < Finance.NinvPow k (2 * 20 + 15) := by
  have h1 := Finance.NinvPow_succ_le hk (a := 500) (b := 55) (by norm_num)
  have h2 := Finance.NinvPow_succ_le hk (a := 100) (b := 55) (by norm_num)
  have h3 := Finance.NinvPow_pos hk 55
  norm_num at h1 h2 ⊢
  linarith

section TwoCropPlan

variable {regs : List ℝ} {buyer : Fin k → Fin n} {inp : FinIn n k} {ctx : FinCtx n k}
  {u D : Fin k → ℝ} {t e sigma : ℝ} {m : ℕ}

theorem twoCropBranchM_spec (h : CtxOK regs V buyer inp ctx u D t e sigma m) {ℓ : Fin k}
    (hℓ : ℓ ≠ inp.a₀)
    (hx : ∀ i, 0 < ctx.bv regs V buyer i + ctx.cv regs V buyer inp.a₀ i →
      |ctx.xa regs V buyer inp i - ctx.xa regs V buyer inp ctx.i₀| ≤ Finance.NinvPow k 100)
    {mask : Fin k → Bool} {zR : Fin k → Reg}
    (hmask : ∀ i, mask i = true ↔
      0 < ctx.bv regs V buyer i + ctx.cv regs V buyer inp.a₀ i + ctx.cv regs V buyer ℓ i)
    (hz : ∀ i, mask i = true → RegHolds regs (zR i)
      (Finance.zR (ctx.bv regs V buyer) (ctx.cv regs V buyer inp.a₀) (ctx.cv regs V buyer ℓ) i))
    {izmin izmax : Fin k} (h1 : mask izmin = true) (h2 : mask izmax = true)
    (hext : ∀ i, mask i = true →
      Finance.zR (ctx.bv regs V buyer) (ctx.cv regs V buyer inp.a₀) (ctx.cv regs V buyer ℓ)
          izmin ≤
        Finance.zR (ctx.bv regs V buyer) (ctx.cv regs V buyer inp.a₀) (ctx.cv regs V buyer ℓ) i ∧
      Finance.zR (ctx.bv regs V buyer) (ctx.cv regs V buyer inp.a₀) (ctx.cv regs V buyer ℓ) i ≤
        Finance.zR (ctx.bv regs V buyer) (ctx.cv regs V buyer inp.a₀) (ctx.cv regs V buyer ℓ)
          izmax)
    (hrange : Finance.NinvPow k 20 ≤
      Finance.zR (ctx.bv regs V buyer) (ctx.cv regs V buyer inp.a₀) (ctx.cv regs V buyer ℓ)
          izmax -
        Finance.zR (ctx.bv regs V buyer) (ctx.cv regs V buyer inp.a₀) (ctx.cv regs V buyer ℓ)
          izmin)
    {cA : Reg} (hcA : RegHolds regs cA (ctx.xa regs V buyer inp ctx.i₀ *
      (1 - Finance.zR (ctx.bv regs V buyer) (ctx.cv regs V buyer inp.a₀)
        (ctx.cv regs V buyer ℓ) izmax))) :
    ProgSpec (twoCropBranchM buyer inp ctx ℓ mask zR izmin izmax cA) V regs 0 (planOps k m)
      fun res regs' => TailPost regs regs' V buyer inp ctx.P res := by
  have hk := h.two_le
  obtain ⟨hLnone, hbankset, hbankval, hlen⟩ := twoCrop_bank h hℓ izmax izmin
  have hstOK : StageOK regs V (grpSet buyer)
      (cropSt inp ctx.P (twoCropLay inp ctx ℓ izmax izmin)) := h.phys.stageOK _ _ _
  have hposR : ∀ i, i ∈ Finance.posBAR (ctx.bv regs V buyer) (ctx.cv regs V buyer inp.a₀)
      (ctx.cv regs V buyer ℓ) ↔ mask i = true := fun i => by
    rw [Finance.mem_posBAR, hmask]
  have hne' : izmax ≠ izmin := by
    rintro rfl
    have := Finance.NinvPow_pos hk 20
    linarith
  have hne : inp.M izmax ≠ inp.M izmin := fun e' => hne' (inp.M.injective e')
  have hzmax1 := Finance.zR_le_one (vR := ctx.cv regs V buyer ℓ) (h.bv_nonneg izmax)
    (h.cv_nonneg inp.a₀ izmax) (h.cv_nonneg ℓ izmax)
  have hx01 : ctx.xa regs V buyer inp ctx.i₀ ≤ 1 :=
    Finance.xA_le_one (h.bv_nonneg ctx.i₀) (h.cv_nonneg inp.a₀ ctx.i₀)
  obtain ⟨hpRlt, hpR, hpsum⟩ := twoCredit_vals hne hcA (hz izmin h1) h.zero
  obtain ⟨hcA0, hcR0⟩ := Finance.twoCrop_credits_nonneg (b := ctx.bv regs V buyer)
    (vA := ctx.cv regs V buyer inp.a₀) (vR := ctx.cv regs V buyer ℓ)
    (i₀ := ctx.i₀) (izmax := izmax) (izmin := izmin) h.bv_nonneg (h.cv_nonneg inp.a₀)
    (h.cv_nonneg ℓ)
  have hunsp := (Finance.twoCrop_unspent (zmin := Finance.zR (ctx.bv regs V buyer)
    (ctx.cv regs V buyer inp.a₀) (ctx.cv regs V buyer ℓ) izmin) hx01 hzmax1).2
  have hs : Finance.NinvPow k 20 ≤ 1 - ∑ j, evalReg regs
      (twoCropCreditR inp.M izmax izmin cA (zR izmin) ctx.zeroR j) := by
    rw [hpsum]
    have : (ctx.xa regs V buyer inp ctx.i₀ : ℝ) = Finance.xA (ctx.bv regs V buyer)
      (ctx.cv regs V buyer inp.a₀) ctx.i₀ := rfl
    rw [this] at hunsp ⊢
    linarith
  have hs0 := lt_of_lt_of_le (Finance.NinvPow_pos hk 20) hs
  have hp0 : ∀ j, 0 ≤ evalReg regs
      (twoCropCreditR inp.M izmax izmin cA (zR izmin) ctx.zeroR j) := fun j => by
    rw [hpR]
    have e : (ctx.xa regs V buyer inp ctx.i₀ : ℝ) = Finance.xA (ctx.bv regs V buyer)
      (ctx.cv regs V buyer inp.a₀) ctx.i₀ := rfl
    unfold Finance.twoCropCredit
    rw [e]
    split_ifs <;> linarith
  have hE : ∀ i, mask i = true → ∀ j, (i, j) ∈ inp.G →
      (bankTable regs V buyer (cropSt inp ctx.P (twoCropLay inp ctx ℓ izmax izmin)) i j +
          evalReg regs (twoCropCreditR inp.M izmax izmin cA (zR izmin) ctx.zeroR j)) -
        (bankTable regs V buyer (cropSt inp ctx.P (twoCropLay inp ctx ℓ izmax izmin)) i
            (inp.M i) +
          evalReg regs (twoCropCreditR inp.M izmax izmin cA (zR izmin) ctx.zeroR (inp.M i))) ≤
        Finance.NinvPow k 500 + 2 * Finance.NinvPow k 100 := fun i hi j hij => by
    rw [hpR, hpR]
    exact twoCrop_hE h hℓ hne hx (fun i' hi' => (hext i' ((hposR i').mp hi')).2)
      (fun i' hi' => (hext i' ((hposR i').mp hi')).1) ((hposR izmax).mpr h2)
      ((hmask i).mp hi) hij
  have hsplit := Finance.split_error hk (a := 20)
    (E := Finance.NinvPow k 500 + 2 * Finance.NinvPow k 100) (by norm_num) (small_two_crop hk) hs
  unfold twoCropBranchM
  refine ProgSpec.ite' (fun hall => ?_) (fun hall => ?_)
  · have hallm : ∀ i, mask i = true := fun i => by
      have := List.all_eq_true.mp hall i (List.mem_finRange i)
      simpa using this
    have hbdA := h.phys.bank_disj (.sb (.wd inp.a₀))
    have hbdR := h.phys.bank_disj (.sb (.wd ℓ))
    have hAR := h.phys.atom_disj (.sb (.wd ℓ)) (.sb (.wd inp.a₀)) (by simp [hℓ])
    rw [Phys.atomSet_sb] at hbdA hbdR
    rw [Phys.atomSet_sb, Phys.atomSet_sb] at hAR
    have hRc : ChartValid regs V (grpSet buyer) (ctx.P.bank ++ ctx.P.sub (.wd inp.a₀)) :=
      ChartValid.append h.phys.bank_valid (h.phys.sub_valid _) hbdA
    obtain ⟨-, hEτ⟩ := hsplit.2 _ le_rfl
    refine ProgSpec.bind_sub (buildMeasuredSplitPlanM_spec hk buyer (h.phys.sub_valid _) hRc
        (by rw [chartSet_append]; exact Disjoint.union_right hbdR.symm hAR)
        (bank := chartSet regs (cropSt inp ctx.P (twoCropLay inp ctx ℓ izmax izmin)).bank)
        (by rw [hbankset, chartSet_append]; ext y; simp only [Set.mem_union]; tauto)
        (fun i => by rw [hbankval]; exact (hmask i).mp (hallm i))
        inp.M hpRlt hp0 hs0 (fun i j => (i, j) ∈ inp.G)
        (bankTable regs V buyer (cropSt inp ctx.P (twoCropLay inp ctx ℓ izmax izmin)))
        (E := Finance.NinvPow k 500 + 2 * Finance.NinvPow k 100)
        (fun i j hij => hE i (hallm i) j hij)
        (d₀ := Finance.NinvPow k 20) (Finance.NinvPow_pos hk 20) ⟨izmin, izmax, ?_⟩
        (by rw [tau_eq_fin]; exact hEτ.le)) (Nat.zero_le _) ?_
      fun plan regs' hp' ⟨hcells, hM, hpos, D', hD', hD1, hvalid⟩ => ProgSpec.pure_le ?_
    · have e : ∀ i, unitVal V buyer
          (chartSet regs (cropSt inp ctx.P (twoCropLay inp ctx ℓ izmax izmin)).bank)
          (chartSet regs (ctx.P.sub (.wd ℓ))) i = Finance.zR (ctx.bv regs V buyer)
            (ctx.cv regs V buyer inp.a₀) (ctx.cv regs V buyer ℓ) i := fun i => by
        rw [unitVal, hbankval]; rfl
      rw [e, e]; exact hrange
    · have l1 := (h.lengths.2 (.wd ℓ)).2.1
      have l2 := h.lengths.1
      have l3 := (h.lengths.2 (.wd inp.a₀)).2.1
      have : splitPlanOps k (ctx.P.sub (.wd ℓ)).length
          (ctx.P.bank ++ ctx.P.sub (.wd inp.a₀)).length ≤ splitPlanOps k (2 * m) (2 * m) := by
        unfold splitPlanOps
        rw [List.length_append]
        have := Nat.mul_le_mul_left k (show (ctx.P.sub (.wd ℓ)).length +
          (ctx.P.bank.length + (ctx.P.sub (.wd inp.a₀)).length) + 4 ≤ 2 * m + 2 * m + 4 by omega)
        omega
      unfold planOps
      omega
    · obtain ⟨hβ0, -⟩ := hsplit.2 _ le_rfl
      have e1 := hstOK.bank_valid.chartSet_of_isPrefix hp'
      have e2 := bankTable_of_isPrefix hstOK hp' buyer
      have l1 := (h.lengths.2 (.wd ℓ)).2.1
      have l2 := h.lengths.1
      have l3 := (h.lengths.2 (.wd inp.a₀)).2.1
      rw [← e1, ← e2, ← cropStC_toStageState] at hvalid
      refine ⟨⟨_, rfl⟩, ?_, hM, hpos, _, _, ?_, hvalid⟩
      · rw [cells_length_two hcells, List.length_append]
        exact ctx.P.sub_add_bank_add_sub_le (by simpa using hℓ)
      · refine hβ0.trans ?_
        have hk2 : (0 : ℝ) < 1000 * (k : ℝ) ^ 2 := by positivity
        apply div_le_div_of_nonneg_right _ hk2.le
        exact mul_le_mul_of_nonneg_left hD' hs0.le
  · have hnot : ∃ i, mask i = false := by
      by_contra hc
      push Not at hc
      exact hall (List.all_eq_true.mpr fun i _ => by simpa using hc i)
    obtain ⟨i₁, hi₁⟩ := hnot
    have hcard : 0 < (Finset.univ.filter fun i => mask i = true).card ∧
        (Finset.univ.filter fun i => mask i = true).card < k := by
      refine ⟨Finset.card_pos.mpr ⟨izmax, by simp [h2]⟩, ?_⟩
      have := Finset.card_lt_card (s := Finset.univ.filter fun i => mask i = true)
        (t := Finset.univ) ⟨Finset.filter_subset _ _, fun hsub => by
          have := hsub (Finset.mem_univ i₁)
          simp [hi₁] at this⟩
      simpa using this
    refine ProgSpec.bind_sub (buildNullSeparationPlanM_spec' buyer hstOK.bank_valid hcard
        (fun i hi => by rw [hbankval]; exact (hmask i).mp (by simpa using hi)) inp.M
        (fun i j => (i, j) ∈ inp.G)
        (bankTable regs V buyer (cropSt inp ctx.P (twoCropLay inp ctx ℓ izmax izmin)))
        (fun i hi j _ => by
          have hz0 : ctx.bv regs V buyer i + ctx.cv regs V buyer inp.a₀ i +
              ctx.cv regs V buyer ℓ i = 0 := by
            have := (hmask i).not.mp (by simpa using hi)
            have h0 := h.bv_nonneg i
            have h1 := h.cv_nonneg inp.a₀ i
            have h2 := h.cv_nonneg ℓ i
            linarith [not_lt.mp this]
          simp only [bankTable, unitVal, hbankval, hz0, div_zero, le_refl])
        hpRlt hp0 hs0 (E := Finance.NinvPow k 500 + 2 * Finance.NinvPow k 100)
        (fun i hi j hij => hE i (by simpa using hi) j hij)
        (by rw [tau_eq_fin]; exact hsplit.1.le)) (Nat.zero_le _) (by unfold planOps; omega)
      fun plan regs' hp' ⟨hcells, hpos, hM, hvalid⟩ => ProgSpec.pure_le ?_
    have e1 := hstOK.bank_valid.chartSet_of_isPrefix hp'
    have e2 := bankTable_of_isPrefix hstOK hp' buyer
    rw [← e1, ← e2, ← cropStC_toStageState] at hvalid
    refine ⟨⟨_, rfl⟩, ?_, hM, ?_, by rw [hpos]; exact hcard.1,
      by rw [hpos]; exact hcard.2, ?_, _, _, ?_, hvalid⟩
    · rw [hcells, Fin.sum_univ_one]
      exact Phys.length_bankChart_le_partSegs _
    · rw [hpos, cropStC_bank]
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, e1, hbankval]
      exact hmask i
    · -- a null buyer values `B`, the anchor and the companion `R_ℓ` at `0`
      intro a ha b hab
      have hm : ¬ 0 < ctx.bv regs V buyer a + ctx.cv regs V buyer inp.a₀ a +
          ctx.cv regs V buyer ℓ a := fun hlt =>
        ha (by rw [hpos]; simpa using (hmask a).mpr hlt)
      have h0 := h.bv_nonneg a
      have h1 := h.cv_nonneg inp.a₀ a
      have h2 := h.cv_nonneg ℓ a
      have hb0 : ctx.bv regs V buyer a = 0 := by linarith [not_lt.mp hm]
      have hA0 : ctx.cv regs V buyer inp.a₀ a = 0 := by linarith [not_lt.mp hm]
      have hR0 : ctx.cv regs V buyer ℓ a = 0 := by linarith [not_lt.mp hm]
      rw [hM]
      exact h.null_fav_st hp' (twoCropPerm inp.a₀ ℓ (inp.M izmax) (inp.M izmin))
        (fun ℓ' => decide (ℓ' = inp.a₀) || decide (ℓ' = ℓ)) hb0 hA0 (fun ℓ' hℓ' => by
          rcases Bool.or_eq_true_iff.mp hℓ' with e | e
          · rw [of_decide_eq_true e]; exact hA0
          · rw [of_decide_eq_true e]; exact hR0) hab
    · have h1' := Finance.NinvPow_succ_le hk (a := 5100) (b := 20) (by norm_num)
      have h5 := Finance.NinvPow_pos hk 5100
      linarith

end TwoCropPlan

section TwoCropPlan

variable {regs : List ℝ} {buyer : Fin k → Fin n} {inp : FinIn n k} {ctx : FinCtx n k}
  {u D : Fin k → ℝ} {t e sigma : ℝ} {m : ℕ}

theorem twoCropPlanM_spec (h : CtxOK regs V buyer inp ctx u D t e sigma m) {ℓ : Fin k}
    (hℓ : ℓ ≠ inp.a₀)
    (hx : ∀ i, 0 < ctx.bv regs V buyer i + ctx.cv regs V buyer inp.a₀ i →
      |ctx.xa regs V buyer inp i - ctx.xa regs V buyer inp ctx.i₀| ≤ Finance.NinvPow k 100)
    {xR : Fin k → Reg} (hxR : RegHolds regs (xR ctx.i₀) (ctx.xa regs V buyer inp ctx.i₀))
    {mask : Fin k → Bool} {zR : Fin k → Reg}
    (hmask : ∀ i, mask i = true ↔
      0 < ctx.bv regs V buyer i + ctx.cv regs V buyer inp.a₀ i + ctx.cv regs V buyer ℓ i)
    (hz : ∀ i, mask i = true → RegHolds regs (zR i)
      (Finance.zR (ctx.bv regs V buyer) (ctx.cv regs V buyer inp.a₀) (ctx.cv regs V buyer ℓ) i))
    {izmin izmax : Fin k} (h1 : mask izmin = true) (h2 : mask izmax = true)
    (hext : ∀ i, mask i = true →
      Finance.zR (ctx.bv regs V buyer) (ctx.cv regs V buyer inp.a₀) (ctx.cv regs V buyer ℓ)
          izmin ≤
        Finance.zR (ctx.bv regs V buyer) (ctx.cv regs V buyer inp.a₀) (ctx.cv regs V buyer ℓ) i ∧
      Finance.zR (ctx.bv regs V buyer) (ctx.cv regs V buyer inp.a₀) (ctx.cv regs V buyer ℓ) i ≤
        Finance.zR (ctx.bv regs V buyer) (ctx.cv regs V buyer inp.a₀) (ctx.cv regs V buyer ℓ)
          izmax)
    (hrange : Finance.NinvPow k 20 ≤
      Finance.zR (ctx.bv regs V buyer) (ctx.cv regs V buyer inp.a₀) (ctx.cv regs V buyer ℓ)
          izmax -
        Finance.zR (ctx.bv regs V buyer) (ctx.cv regs V buyer inp.a₀) (ctx.cv regs V buyer ℓ)
          izmin) :
    ProgSpec (twoCropPlanM buyer inp ctx ℓ mask zR xR izmin izmax) V regs 0 (planOps k m + 3)
      fun res regs' => TailPost regs regs' V buyer inp ctx.P res := by
  unfold twoCropPlanM
  refine ProgSpec.bind_sub (emitConst_spec 1) (Nat.zero_le _) (by omega)
    fun one r₁ hp₁ hone => ?_
  have hz' := (hz izmax h2).mono hp₁
  refine ProgSpec.bind_sub (emitSub_spec hone.1 hz'.1) (Nat.zero_le _) (by omega)
    fun omz r₂ hp₂ homz => ?_
  have hx' := hxR.mono (hp₁.trans hp₂)
  refine ProgSpec.bind_sub (emitMul_spec hx'.1 homz.1) (Nat.zero_le _) (by omega)
    fun cA r₃ hp₃ hcA => ?_
  have hp := hp₁.trans (hp₂.trans hp₃)
  have h3 := h.mono hp
  have eb := h.bv_eq hp
  have ec := h.cv_eq hp
  have ex := h.xa_eq hp
  refine (twoCropBranchM_spec h3 hℓ (by rw [eb, ec, ex]; exact hx) (by rw [eb, ec]; exact hmask)
    (fun i hi => by rw [eb, ec]; exact (hz i hi).mono hp) h1 h2 (by rw [eb, ec]; exact hext)
    (by rw [eb, ec]; exact hrange) ⟨hcA.1, ?_⟩).mono le_rfl (by omega)
    fun _ _ _ h' => h'.mono_left hp
  rw [hcA.2, hx'.2, homz.2, hone.2, hz'.2, ex, eb, ec]
  push_cast
  ring

end TwoCropPlan

/-! ## All crops (lines 690–711) -/

/-- Every crop withdrawn, the remainders on their labels. -/
def allLay (inp : FinIn n k) (ctx : FinCtx n k) : Lay k :=
  relocWd (ctx.swL inp) 1 fun _ => true

/-- The second witness label: the spare's label, or the next label if the spare shares the label
of the first witness parent. -/
def spareLab (labS lam1 : Fin k) : Fin k := if labS = lam1 then Currency.nextL lam1 else labS

theorem spareLab_ne (hk : 2 ≤ k) (labS lam1 : Fin k) : spareLab labS lam1 ≠ lam1 := by
  unfold spareLab
  split_ifs with h
  · exact Currency.nextL_ne hk lam1
  · exact h

/-- The layout before the trials: every crop withdrawn, and the spare moved to `lam2` by one swap
with the filler `fb lam2` when it shares the label of the first witness parent. -/
def lay0 (inp : FinIn n k) (ctx : FinCtx n k) : Lay k :=
  if inp.labS = ctx.loc.lab inp.labT then
    swapP (allLay inp ctx) .cs (.fb (spareLab inp.labS (ctx.loc.lab inp.labT)))
  else allLay inp ctx

/-- The movable parent of label `m`: the first witness parent, the spare, or the filler `fa m`. -/
def movP (P1 : PId k) (lam1 l2 : Fin k) (m : Fin k) : PId k :=
  if m = lam1 then P1 else if m = l2 then .cs else .fa m

/-- The movable parents of the trials. -/
def FinCtx.mov (inp : FinIn n k) (ctx : FinCtx n k) : Fin k → PId k :=
  movP ctx.loc.pid (ctx.loc.lab inp.labT) (spareLab inp.labS (ctx.loc.lab inp.labT))

/-- The slot of a movable parent. -/
def movInv (P1 : PId k) (lam1 l2 : Fin k) (p : PId k) : Fin k :=
  if p = P1 then lam1 else if p = .cs then l2 else
    match p with
    | .fa m => m
    | _ => lam1

theorem movP_inj {P1 : PId k} (hP1 : P1 ≠ .cs) (hP1' : ∀ m, P1 ≠ .fa m)
    {lam1 l2 : Fin k} (hl : l2 ≠ lam1) : Function.Injective (movP P1 lam1 l2) := by
  have gA : movInv P1 lam1 l2 P1 = lam1 := by simp [movInv]
  have gB : movInv P1 lam1 l2 .cs = l2 := by
    have : (PId.cs : PId k) ≠ P1 := Ne.symm hP1
    simp [movInv, this]
  have gC : ∀ m, movInv P1 lam1 l2 (.fa m) = m := by
    intro m
    have h1 : (PId.fa m : PId k) ≠ P1 := fun e => hP1' m e.symm
    have h2 : (PId.fa m : PId k) ≠ .cs := by simp
    simp only [movInv, h1, h2, ite_false]
  refine Function.LeftInverse.injective (g := movInv P1 lam1 l2) fun m => ?_
  by_cases h1 : m = lam1
  · subst h1
    simp only [movP, ite_true]
    exact gA
  · by_cases h2 : m = l2
    · subst h2
      have : movP P1 lam1 m m = .cs := by simp [movP, h1]
      rw [this, gB]
    · have : movP P1 lam1 l2 m = .fa m := by simp [movP, h1, h2]
      rw [this, gC]

section AllCrops

variable {regs : List ℝ} {buyer : Fin k → Fin n} {inp : FinIn n k} {ctx : FinCtx n k}
  {u D : Fin k → ℝ} {t e sigma : ℝ} {m : ℕ}

end AllCrops

section AllCropLays

variable {regs : List ℝ} {buyer : Fin k → Fin n} {inp : FinIn n k} {ctx : FinCtx n k}
  {u D : Fin k → ℝ} {t e sigma : ℝ} {m : ℕ}

/-- The first witness parent's label. -/
abbrev FinCtx.lam1 (inp : FinIn n k) (ctx : FinCtx n k) : Fin k := ctx.loc.lab inp.labT

/-- The spare's label in the trials. -/
abbrev FinCtx.lam2 (inp : FinIn n k) (ctx : FinCtx n k) : Fin k :=
  spareLab inp.labS (ctx.lam1 inp)

theorem allLay_none (p : PId k) : (allLay inp ctx).sh p = none ↔
    ∃ ℓ, p = .wd ℓ ∧ (fun _ : Fin k => true) ℓ = true :=
  relocWd_sh_none _ (fun p _ => swLay_sh_ne_none _ _ _ p) _ _ p

theorem lay0_none (p : PId k) : (lay0 inp ctx).sh p = none ↔
    ∃ ℓ, p = .wd ℓ ∧ (fun _ : Fin k => true) ℓ = true := by
  rw [← allLay_none (inp := inp) (ctx := ctx)]
  unfold lay0
  split_ifs
  · unfold swapP
    by_cases h1 : p = .cs
    · subst h1
      simp [allLay, relocWd, FinCtx.swL, swLay, swSub]
    · by_cases h2 : p = .fb (spareLab inp.labS (ctx.loc.lab inp.labT))
      · subst h2
        simp [allLay, relocWd, FinCtx.swL, swLay, swSub]
      · simp [h1, h2]
  · rfl

theorem relocWd_nonwd (L : Lay k) (π : Equiv.Perm (Fin k)) (S : Fin k → Bool) {p : PId k}
    (hp : ∀ ℓ, p ≠ .wd ℓ) : (relocWd L π S).ph p = L.ph p ∧ (relocWd L π S).sh p = L.sh p := by
  cases p
  case wd ℓ => exact absurd rfl (hp ℓ)
  all_goals exact ⟨rfl, rfl⟩

theorem WLoc.pid_ne_wd (w : WLoc k) (ℓ : Fin k) : w.pid ≠ .wd ℓ := by cases w <;> simp [WLoc.pid]

theorem CtxOK.val_allLay (h : CtxOK regs V buyer inp ctx u D t e sigma m) (i x : Fin k) :
    (V (buyer i)).val (evalBundle regs (ctx.P.bundle (allLay inp ctx) x)) =
      u i * evalReg regs (ctx.TR i x) - ctx.cv regs V buyer x i := by
  unfold allLay
  rw [val_relocWd h.phys _ h.swL_wd, ← (h.T_reg i x).2]
  have e1 : (1 : Equiv.Perm (Fin k)).symm x = x := rfl
  simp only [e1, ite_true, FinCtx.cv]
  ring

theorem CtxOK.lay0_pos (h : CtxOK regs V buyer inp ctx u D t e sigma m) :
    (∀ mm, (lay0 inp ctx).ph (ctx.mov inp mm) = mm ∧
      (lay0 inp ctx).sh (ctx.mov inp mm) = some mm) := by
  have hk := h.two_le
  have hl := spareLab_ne hk inp.labS (ctx.loc.lab inp.labT)
  have hw := WLoc.whole inp.labT inp.labS ctx.loc
  have hpcs := ctx.loc.pid_ne_cs
  have hpfa : ∀ m', ctx.loc.pid ≠ .fa m' := fun m' => by cases ctx.loc <;> simp [WLoc.pid]
  have hpfb : ∀ m', ctx.loc.pid ≠ .fb m' := fun m' => by cases ctx.loc <;> simp [WLoc.pid]
  intro mm
  unfold FinCtx.mov movP
  by_cases h1 : mm = ctx.loc.lab inp.labT
  · subst h1
    simp only [ite_true]
    have hw' := relocWd_nonwd (ctx.swL inp) 1 (fun _ => true) (ctx.loc.pid_ne_wd)
    unfold lay0
    split_ifs
    · simp only [swapP, hpcs, hpfb, ite_false]
      unfold allLay
      rw [hw'.1, hw'.2]
      exact hw
    · unfold allLay
      rw [hw'.1, hw'.2]
      exact hw
  · by_cases h2 : mm = spareLab inp.labS (ctx.loc.lab inp.labT)
    · subst h2
      simp only [h1, ite_false, ite_true]
      unfold lay0
      split_ifs with h3
      · simp [swapP, allLay, relocWd, FinCtx.swL, swLay, swSub, home]
      · simp [allLay, relocWd, FinCtx.swL, swLay, swSub, home, spareLab, h3]
    · simp only [h1, h2, ite_false]
      unfold lay0
      split_ifs
      · simp [swapP, allLay, relocWd, FinCtx.swL, swLay, swSub, home]
      · simp [allLay, relocWd, FinCtx.swL, swLay, swSub, home]

/-- The pre-swap adjustment of a label. -/
noncomputable def preAdj (regs : List ℝ) (V : Fin n → CakeValuation) (buyer : Fin k → Fin n)
    (inp : FinIn n k) (ctx : FinCtx n k) (i x : Fin k) : ℝ :=
  if inp.labS = ctx.lam1 inp then
    (if inp.labS = x then ctx.P.pv regs (V (buyer i)) (.fb (ctx.lam2 inp)) -
      ctx.P.pv regs (V (buyer i)) .cs else 0) +
    (if ctx.lam2 inp = x then ctx.P.pv regs (V (buyer i)) .cs -
      ctx.P.pv regs (V (buyer i)) (.fb (ctx.lam2 inp)) else 0)
  else 0

theorem CtxOK.val_lay0 (h : CtxOK regs V buyer inp ctx u D t e sigma m) (i x : Fin k) :
    (V (buyer i)).val (evalBundle regs (ctx.P.bundle (lay0 inp ctx) x)) =
      u i * evalReg regs (ctx.TR i x) - ctx.cv regs V buyer x i +
        preAdj regs V buyer inp ctx i x := by
  rw [← h.val_allLay]
  unfold lay0 preAdj FinCtx.lam2 FinCtx.lam1
  by_cases hS : inp.labS = ctx.loc.lab inp.labT
  · rw [ite_eq_left hS, ite_eq_left hS]
    rw [val_swapP h.phys _ (by simp) (yp := inp.labS)
      (yq := spareLab inp.labS (ctx.loc.lab inp.labT))
      (by simp [allLay, relocWd, FinCtx.swL, swLay, swSub, home])
      (by simp [allLay, relocWd, FinCtx.swL, swLay, swSub, home])]
    ring
  · rw [ite_eq_right hS, ite_eq_right hS]
    ring

theorem CtxOK.preAdj_abs (h : CtxOK regs V buyer inp ctx u D t e sigma m) (i x : Fin k) :
    |preAdj regs V buyer inp ctx i x| ≤ e * ctx.bv regs V buyer i := by
  have hl := spareLab_ne h.two_le inp.labS (ctx.lam1 inp)
  have hd := h.diam i (.fb (ctx.lam2 inp)) .cs
  have h0 : 0 ≤ e * ctx.bv regs V buyer i :=
    mul_nonneg h.hyp.e_nonneg (h.bv_nonneg i)
  unfold preAdj
  split_ifs with h1 h2 h3 h3
  · exfalso; subst h3; rw [h1] at h2; exact hl h2.symm
  · simpa using hd
  · rw [abs_sub_comm] at hd; simpa using hd
  · simpa using h0
  · simpa using h0

end AllCropLays

/-- The companions: the labels other than the anchor's. -/
abbrev Comp (a₀ : Fin k) := {ℓ : Fin k // ℓ ≠ a₀}

/-- The crop of a label: the anchor (`none`) or a companion. -/
def cropOf (a₀ : Fin k) (x : Fin k) : Option (Comp a₀) := if h : x = a₀ then none else some ⟨x, h⟩

theorem sum_comp (a₀ : Fin k) (f : Fin k → ℝ) : ∑ x : Comp a₀, f x.1 = ∑ x, f x - f a₀ := by
  rw [← Finset.sum_subtype (Finset.univ.erase a₀) (fun x => by simp) f,
    ← Finset.sum_erase_add _ _ (Finset.mem_univ a₀)]
  ring

theorem card_comp (a₀ : Fin k) : Fintype.card (Comp a₀) = k - 1 := by
  rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]

/-- The value `v_i(B_full)` of the full bank, `B` and every crop. -/
noncomputable def FinCtx.fullv (regs : List ℝ) (V : Fin n → CakeValuation)
    (buyer : Fin k → Fin n) (ctx : FinCtx n k) (i : Fin k) : ℝ :=
  ctx.bv regs V buyer i + ∑ ℓ, ctx.cv regs V buyer ℓ i

section AllCropFacts

variable {regs : List ℝ} {buyer : Fin k → Fin n} {inp : FinIn n k} {ctx : FinCtx n k}
  {u D : Fin k → ℝ} {t e sigma : ℝ} {m : ℕ}

theorem vFull_eq (inp : FinIn n k) (ctx : FinCtx n k) (i : Fin k) :
    Finance.vFull (ctx.bv regs V buyer) (ctx.cv regs V buyer inp.a₀)
      (fun (ℓ : Comp inp.a₀) i => ctx.cv regs V buyer ℓ.1 i) i = ctx.fullv regs V buyer i := by
  unfold Finance.vFull FinCtx.fullv
  rw [sum_comp inp.a₀ (fun ℓ => ctx.cv regs V buyer ℓ i)]
  ring

theorem cropVal_eq (inp : FinIn n k) (ctx : FinCtx n k) (x i : Fin k) :
    Finance.cropVal (ctx.cv regs V buyer inp.a₀) (fun (ℓ : Comp inp.a₀) i => ctx.cv regs V buyer ℓ.1 i)
      (cropOf inp.a₀ x) i = ctx.cv regs V buyer x i := by
  unfold cropOf
  split_ifs with hx
  · subst hx; rfl
  · rfl

/-- **What all crops give** (lines 690–697): a row is positive on the full bank exactly when it is
positive on `B ∪ A`, and on such a row all crops are within `12 N^{-20}` of each other in full bank
units. -/
theorem CtxOK.all_crops_facts (h : CtxOK regs V buyer inp ctx u D t e sigma m)
    (hxr : ∀ i j, 0 < ctx.bv regs V buyer i + ctx.cv regs V buyer inp.a₀ i →
      0 < ctx.bv regs V buyer j + ctx.cv regs V buyer inp.a₀ j →
      ctx.xa regs V buyer inp i - ctx.xa regs V buyer inp j < Finance.NinvPow k 100)
    (hzr : ∀ ℓ, ℓ ≠ inp.a₀ → ∀ i j,
      0 < ctx.bv regs V buyer i + ctx.cv regs V buyer inp.a₀ i + ctx.cv regs V buyer ℓ i →
      0 < ctx.bv regs V buyer j + ctx.cv regs V buyer inp.a₀ j + ctx.cv regs V buyer ℓ j →
      Finance.zR (ctx.bv regs V buyer) (ctx.cv regs V buyer inp.a₀) (ctx.cv regs V buyer ℓ) i -
        Finance.zR (ctx.bv regs V buyer) (ctx.cv regs V buyer inp.a₀) (ctx.cv regs V buyer ℓ) j <
        Finance.NinvPow k 20) :
    (∀ i, 0 < ctx.fullv regs V buyer i ↔ 0 < ctx.bv regs V buyer i + ctx.cv regs V buyer inp.a₀ i) ∧
    ∀ i, 0 < ctx.bv regs V buyer i + ctx.cv regs V buyer inp.a₀ i → ∀ x y,
      |ctx.cv regs V buyer x i / ctx.fullv regs V buyer i -
        ctx.cv regs V buyer y i / ctx.fullv regs V buyer i| ≤ 12 * Finance.NinvPow k 20 := by
  have hk := h.two_le
  have hi₀ : ctx.i₀ ∈ Finance.posBA (ctx.bv regs V buyer) (ctx.cv regs V buyer inp.a₀) := by
    rw [Finance.mem_posBA]
    have := h.anchor.last_pos hk h.hyp.t_pos h.hyp.b_nonneg
    have h0 := h.bv_nonneg ctx.i₀
    have hu := h.u_pos ctx.i₀
    have : 0 < ctx.cv regs V buyer inp.a₀ ctx.i₀ := (div_pos_iff_of_pos_right hu).mp this
    linarith
  obtain ⟨⟨-, hposF⟩, -, -, c4, -⟩ := Finance.all_crops (M := inp.M) (T := fun _ _ => 0)
    (p := fun _ => 0) (E := fun _ => 0) hk h.bv_nonneg (h.cv_nonneg inp.a₀)
    (vR := fun (ℓ : Comp inp.a₀) i => ctx.cv regs V buyer ℓ.1 i)
    (fun ℓ i => h.cv_nonneg ℓ.1 i) hi₀ (fun ℓ => h.comp ℓ.1)
    (fun i hi j hj => hxr i j (Finance.mem_posBA.mp hi) (Finance.mem_posBA.mp hj))
    (fun ℓ i hi j hj => hzr ℓ.1 ℓ.2 i j (Finance.mem_posBAR.mp hi) (Finance.mem_posBAR.mp hj))
    (cropOf inp.a₀) (fun _ _ => Finance.NinvPow_pos hk 500)
    (fun _ _ j => by simp)
  refine ⟨fun i => ?_, fun i hi x y => ?_⟩
  · have := congrArg (fun s => i ∈ s) hposF
    simp only [Finance.mem_posFull, Finance.mem_posBA, vFull_eq] at this
    exact this.to_iff
  · have := c4 (cropOf inp.a₀ x) (cropOf inp.a₀ y) i (Finance.mem_posBA.mpr hi)
    simpa only [cropVal_eq, vFull_eq] using this

end AllCropFacts

section AllNull

variable {regs : List ℝ} {buyer : Fin k → Fin n} {inp : FinIn n k} {ctx : FinCtx n k}
  {u D : Fin k → ℝ} {t e sigma : ℝ} {m : ℕ}

/-- The bank of a layout that withdraws every crop. -/
theorem CtxOK.full_bank (h : CtxOK regs V buyer inp ctx u D t e sigma m) {L : Lay k}
    (hL : ∀ p, L.sh p = none ↔ ∃ ℓ, p = .wd ℓ ∧ (fun _ : Fin k => true) ℓ = true) :
    (∀ i, (V (buyer i)).val (chartSet regs (ctx.P.bankChart L)) = ctx.fullv regs V buyer i) ∧
    (ctx.P.bankChart L).length ≤ (k + 1) * (m + 1) := by
  refine ⟨fun i => ?_, length_bankChart_wd hL h.lengths.1 fun ℓ => (h.lengths.2 (.wd ℓ)).2.1⟩
  rw [val_bankChart_wd h.phys _ hL]
  simp [FinCtx.fullv, FinCtx.bv, FinCtx.cv]

/-- **All crops with null buyers**: separate the null buyers on the full bank, with no credits. -/
def allNullM (inp : FinIn n k) (ctx : FinCtx n k) (mask : Fin k → Bool) :
    ProgM n (FinResult n k) := do
  let plan ← buildNullSeparationPlanM (cropSt inp ctx.P (allLay inp ctx)).bank
    (Finset.univ.filter fun i => mask i = true) inp.M fun _ => ctx.zeroR
  pure (.split1 plan (cropStC inp ctx.P (allLay inp ctx)))

theorem null_sep_lt (hk : 2 ≤ k) :
    Finance.NinvPow k 500 + 12 * Finance.NinvPow k 20 < Finance.tau k * (1 / 2) := by
  have := Finance.null_sep_bound hk
  linarith

theorem allNullM_spec (h : CtxOK regs V buyer inp ctx u D t e sigma m)
    (hxr : ∀ i j, 0 < ctx.bv regs V buyer i + ctx.cv regs V buyer inp.a₀ i →
      0 < ctx.bv regs V buyer j + ctx.cv regs V buyer inp.a₀ j →
      ctx.xa regs V buyer inp i - ctx.xa regs V buyer inp j < Finance.NinvPow k 100)
    (hzr : ∀ ℓ, ℓ ≠ inp.a₀ → ∀ i j,
      0 < ctx.bv regs V buyer i + ctx.cv regs V buyer inp.a₀ i + ctx.cv regs V buyer ℓ i →
      0 < ctx.bv regs V buyer j + ctx.cv regs V buyer inp.a₀ j + ctx.cv regs V buyer ℓ j →
      Finance.zR (ctx.bv regs V buyer) (ctx.cv regs V buyer inp.a₀) (ctx.cv regs V buyer ℓ) i -
        Finance.zR (ctx.bv regs V buyer) (ctx.cv regs V buyer inp.a₀) (ctx.cv regs V buyer ℓ) j <
        Finance.NinvPow k 20)
    {mask : Fin k → Bool}
    (hmask : ∀ i, mask i = true ↔ 0 < ctx.bv regs V buyer i + ctx.cv regs V buyer inp.a₀ i)
    (hnot : ∃ i, mask i = false) :
    ProgSpec (allNullM inp ctx mask) V regs 0 (k + 3) fun res regs' =>
      TailPost regs regs' V buyer inp ctx.P res := by
  have hk := h.two_le
  obtain ⟨hpos, hcrop⟩ := h.all_crops_facts hxr hzr
  obtain ⟨hbankval, hlen⟩ := h.full_bank (L := allLay inp ctx) allLay_none
  have hstOK : StageOK regs V (grpSet buyer) (cropSt inp ctx.P (allLay inp ctx)) :=
    h.phys.stageOK _ _ _
  obtain ⟨i₁, hi₁⟩ := hnot
  have hi₀ : mask ctx.i₀ = true := by
    rw [hmask]
    have := h.anchor.last_pos hk h.hyp.t_pos h.hyp.b_nonneg
    have h0 := h.bv_nonneg ctx.i₀
    have hu := h.u_pos ctx.i₀
    have : 0 < ctx.cv regs V buyer inp.a₀ ctx.i₀ := (div_pos_iff_of_pos_right hu).mp this
    linarith
  have hcard : 0 < (Finset.univ.filter fun i => mask i = true).card ∧
      (Finset.univ.filter fun i => mask i = true).card < k := by
    refine ⟨Finset.card_pos.mpr ⟨ctx.i₀, by simp [hi₀]⟩, ?_⟩
    have := Finset.card_lt_card (s := Finset.univ.filter fun i => mask i = true)
      (t := Finset.univ) ⟨Finset.filter_subset _ _, fun hsub => by
        have := hsub (Finset.mem_univ i₁)
        simp [hi₁] at this⟩
    simpa using this
  have hz : ∀ j : Fin k, evalReg regs ((fun _ : Fin k => ctx.zeroR) j) = 0 := fun _ => h.zero.2
  have hsum : ∑ j : Fin k, evalReg regs ((fun _ : Fin k => ctx.zeroR) j) = 0 := by
    simp [h.zero.2]
  have hE : ∀ i, mask i = true → ∀ j, (i, j) ∈ inp.G →
      (bankTable regs V buyer (cropSt inp ctx.P (allLay inp ctx)) i j +
          evalReg regs ((fun _ => ctx.zeroR) j)) -
        (bankTable regs V buyer (cropSt inp ctx.P (allLay inp ctx)) i (inp.M i) +
          evalReg regs ((fun _ => ctx.zeroR) (inp.M i))) ≤
        Finance.NinvPow k 500 + 12 * Finance.NinvPow k 20 := fun i hi j hij => by
    have hW := (hpos i).mpr ((hmask i).mp hi)
    have hu := h.u_pos i
    simp only [h.zero.2, add_zero]
    have hpre : ∀ y, bankTable regs V buyer (cropSt inp ctx.P (allLay inp ctx)) i y =
        (u i * evalReg regs (ctx.TR i y) - ctx.cv regs V buyer y i) / ctx.fullv regs V buyer i :=
      fun y => by
        simp only [bankTable, unitVal, cropSt, hbankval, h.val_allLay]
    rw [hpre, hpre]
    have hX : u i * evalReg regs (ctx.TR i j) - u i * evalReg regs (ctx.TR i (inp.M i)) ≤
        u i * sOne regs V buyer ctx u D sigma i + 2 * e * ctx.bv regs V buyer i := by
      have := mul_le_mul_of_nonneg_left (h.short i j hij) hu.le
      have := mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) h.hyp.e_nonneg) (h.bv_nonneg i)
      unfold sOne
      nlinarith
    have key := unit_shortfall hu hW h.hyp.e_nonneg (h.bv_nonneg i) hX
    have hlt := Finance.baseline_shortfall_lt
      (vBank := fun i => ctx.fullv regs V buyer i / u i) h.hyp h.anchor (fun i' => by
        unfold FinCtx.fullv
        rw [add_div]
        have : ctx.cv regs V buyer inp.a₀ i' / u i' ≤ (∑ ℓ, ctx.cv regs V buyer ℓ i') / u i' := by
          apply div_le_div_of_nonneg_right _ (h.u_pos i').le
          exact Finset.single_le_sum (fun ℓ _ => h.cv_nonneg ℓ i') (Finset.mem_univ _)
        linarith)
      (s₁ := sOne regs V buyer ctx u D sigma) (fun i' => by unfold sOne; exact le_rfl)
      (i := i) (div_pos hW hu)
    have hc := abs_le.mp (hcrop i ((hmask i).mp hi) j (inp.M i))
    have e1 : (u i * evalReg regs (ctx.TR i j) - ctx.cv regs V buyer j i) / ctx.fullv regs V buyer i -
        (u i * evalReg regs (ctx.TR i (inp.M i)) - ctx.cv regs V buyer (inp.M i) i) /
          ctx.fullv regs V buyer i =
        (u i * evalReg regs (ctx.TR i j) - u i * evalReg regs (ctx.TR i (inp.M i))) /
          ctx.fullv regs V buyer i -
        (ctx.cv regs V buyer j i / ctx.fullv regs V buyer i -
          ctx.cv regs V buyer (inp.M i) i / ctx.fullv regs V buyer i) := by ring
    rw [e1]
    have : (sOne regs V buyer ctx u D sigma i + 10 * e * (ctx.bv regs V buyer i / u i)) /
        (ctx.fullv regs V buyer i / u i) < Finance.NinvPow k 500 := by
      unfold sOne at hlt ⊢; exact hlt
    linarith
  unfold allNullM
  refine ProgSpec.bind_sub (buildNullSeparationPlanM_spec' buyer hstOK.bank_valid hcard
      (fun i hi => by
        simp only [cropSt]
        rw [hbankval]; exact (hpos i).mpr ((hmask i).mp (by simpa using hi))) inp.M
      (fun i j => (i, j) ∈ inp.G) (bankTable regs V buyer (cropSt inp ctx.P (allLay inp ctx)))
      (fun i hi j _ => by
        have hz0 : ctx.fullv regs V buyer i = 0 := by
          have := (hmask i).not.mp (by simpa using hi)
          have := (hpos i).not.mpr this
          have h0 : 0 ≤ ctx.fullv regs V buyer i := add_nonneg (h.bv_nonneg i)
            (Finset.sum_nonneg fun ℓ _ => h.cv_nonneg ℓ i)
          linarith [not_lt.mp this]
        simp only [bankTable, unitVal, cropSt, hbankval, hz0, div_zero, le_refl])
      (fun _ => h.zero.1) (fun j => by rw [hz j]) (by rw [hsum]; norm_num)
      (E := Finance.NinvPow k 500 + 12 * Finance.NinvPow k 20)
      (fun i hi j hij => hE i (by simpa using hi) j hij)
      (by rw [hsum, tau_eq_fin, sub_zero]; exact (null_sep_lt hk).le)) (Nat.zero_le _) le_rfl
    fun plan regs' hp' ⟨hcells, hposP, hM, hvalid⟩ => ProgSpec.pure_le ?_
  have e1 := hstOK.bank_valid.chartSet_of_isPrefix hp'
  have e2 := bankTable_of_isPrefix hstOK hp' buyer
  rw [← e1, ← e2, ← cropStC_toStageState] at hvalid
  refine ⟨⟨_, rfl⟩, ?_, hM, ?_, by rw [hposP]; exact hcard.1,
    by rw [hposP]; exact hcard.2, ?_, _, _, ?_, hvalid⟩
  · rw [hcells, Fin.sum_univ_one]
    exact Phys.length_bankChart_le_partSegs _
  · rw [hposP, cropStC_bank]
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [e1]
    show mask i = true ↔ 0 < (V (buyer i)).val (chartSet regs (ctx.P.bankChart (allLay inp ctx)))
    rw [hbankval, hmask, hpos]
  · -- a null buyer values `B` and every crop at `0`
    intro a ha b hab
    have hm : ¬ 0 < ctx.fullv regs V buyer a := fun hlt =>
      ha (by rw [hposP]; simpa using (hmask a).mpr ((hpos a).mp hlt))
    have h0 := h.bv_nonneg a
    have hs0 : 0 ≤ ∑ ℓ, ctx.cv regs V buyer ℓ a := Finset.sum_nonneg fun ℓ _ => h.cv_nonneg ℓ a
    have hb0 : ctx.bv regs V buyer a = 0 := by unfold FinCtx.fullv at hm; linarith [not_lt.mp hm]
    have hc0 : ∀ ℓ, ctx.cv regs V buyer ℓ a = 0 := by
      have hs : ∑ ℓ, ctx.cv regs V buyer ℓ a = 0 := by
        unfold FinCtx.fullv at hm; linarith [not_lt.mp hm]
      exact fun ℓ => (Finset.sum_eq_zero_iff_of_nonneg fun ℓ _ => h.cv_nonneg ℓ a).mp hs ℓ
        (Finset.mem_univ ℓ)
    rw [hM]
    exact h.null_fav_st hp' 1 (fun _ => true) hb0 (hc0 inp.a₀) (fun ℓ _ => hc0 ℓ) hab
  · rw [hsum]
    have h1 := Finance.NinvPow_succ_le hk (a := 5100) (b := 0) (by norm_num)
    rw [Finance.NinvPow_zero] at h1
    linarith

end AllNull

/-! ## The exchange (lines 699–711) -/

/-- `start` plus the registers of a list, by additions. -/
def addAllM (start : Reg) : List Reg → ProgM n Reg
  | [] => pure start
  | r :: rs => do
    let a ← emitAdd start r
    addAllM a rs

theorem addAllM_spec {regs : List ℝ} :
    ∀ (rs : List Reg) (start : Reg) (s : ℝ), RegHolds regs start s →
      (∀ r ∈ rs, r < regs.length) →
      ProgSpec (addAllM (n := n) start rs) V regs 0 rs.length fun out regs' =>
        RegHolds regs' out (s + (rs.map (evalReg regs)).sum)
  | [], start, s, hs, _ => ProgSpec.pure_le (by simpa using hs)
  | r :: rs, start, s, hs, hrs => by
    rw [addAllM]
    have hr := hrs r List.mem_cons_self
    refine ProgSpec.bind_sub (emitAdd_spec hs.1 hr) (Nat.zero_le _) (by simp) fun a r₁ hp₁ ha => ?_
    have := addAllM_spec rs a (s + evalReg regs r) ⟨ha.1, by rw [ha.2, hs.2]⟩
      (fun r' h' => lt_length_of_isPrefix hp₁ (hrs r' (List.mem_cons_of_mem _ h')))
    refine this.mono (Nat.zero_le _) (by simp) fun out regs' _ hout => ⟨hout.1, ?_⟩
    rw [hout.2, List.map_cons, List.sum_cons]
    rw [show rs.map (evalReg r₁) = rs.map (evalReg regs) from
      List.map_congr_left fun x hx => evalReg_of_isPrefix hp₁ (hrs x (List.mem_cons_of_mem _ hx))]
    ring

/-- The value of a whole parent to buyer `b`. -/
def pvM (P : Phys n k) (p : PId k) (b : Fin n) : ProgM n Reg := do
  let a ← totalChartValM (P.pre p) b
  let s ← totalChartValM (P.sub p) b
  let c ← totalChartValM (P.post p) b
  let d ← emitAdd a s
  emitAdd d c

theorem pvM_spec {regs : List ℝ} {B : Finset (Fin n)} {P : Phys n k} (h : PhysValid regs V B P)
    (p : PId k) {b : Fin n} (hb : b ∈ B) {m : ℕ} (hm : (P.pre p).length ≤ m ∧
      (P.sub p).length ≤ m ∧ (P.post p).length ≤ m) :
    ProgSpec (pvM P p b) V regs 0 (3 * m + 5) fun out regs' =>
      RegHolds regs' out (P.pv regs (V b) p) := by
  unfold pvM
  refine ProgSpec.bind_sub (totalChartValM_spec (h.pre_valid p) hb) (Nat.zero_le _) (by omega)
    fun a r₁ hp₁ ha => ?_
  have h₁ := h.of_isPrefix hp₁
  refine ProgSpec.bind_sub (totalChartValM_spec (h₁.sub_valid p) hb) (Nat.zero_le _) (by omega)
    fun s r₂ hp₂ hs => ?_
  have h₂ := h₁.of_isPrefix hp₂
  refine ProgSpec.bind_sub (totalChartValM_spec (h₂.post_valid p) hb) (Nat.zero_le _) (by omega)
    fun c r₃ hp₃ hc => ?_
  refine ProgSpec.bind_sub (emitAdd_spec (lt_length_of_isPrefix (hp₂.trans hp₃) ha.1)
    (lt_length_of_isPrefix hp₃ hs.1)) (Nat.zero_le _) (by omega) fun d r₄ hp₄ hd => ?_
  refine (emitAdd_spec hd.1 (lt_length_of_isPrefix hp₄ hc.1)).mono le_rfl (by omega)
    fun out regs' _ ho => ⟨ho.1, ?_⟩
  rw [ho.2, hd.2, evalReg_of_isPrefix hp₄ hc.1, evalReg_of_isPrefix (hp₂.trans hp₃) ha.1,
    evalReg_of_isPrefix hp₃ hs.1, ha.2, hs.2, hc.2, (h.sub_valid p).chartSet_of_isPrefix hp₁,
    (h.post_valid p).chartSet_of_isPrefix (hp₁.trans hp₂)]
  rfl

/-- The registers of the trials, in units of the full bank. -/
structure ExRegs (k : ℕ) where
  fullR : Fin k → Reg
  movR : Fin k → Fin k → Reg
  fbR : Fin k → Reg
  backR : Fin k → Fin k → Reg
  valR : Fin k → Fin k → Reg
  w1R : Fin k → Reg
  w2R : Fin k → Reg
  uR : Reg

/-- One entry of the background table: label `x` before the trials, without its movable parent,
in units of the full bank. -/
def backEntryM (inp : FinIn n k) (ctx : FinCtx n k) (movR : Fin k → Fin k → Reg)
    (fbR fullR : Fin k → Reg) (i x : Fin k) : ProgM n Reg := do
  let a ← emitMul (inp.uR i) (ctx.TR i x)
  let b ← emitSub a (ctx.cR x i)
  let c ← (if inp.labS = ctx.lam1 inp then
      (if x = inp.labS then emitSub (fbR i) (movR i (ctx.lam2 inp))
       else if x = ctx.lam2 inp then emitSub (movR i (ctx.lam2 inp)) (fbR i)
       else pure ctx.zeroR)
    else pure ctx.zeroR)
  let d ← emitAdd b c
  let f ← emitSub d (movR i x)
  emitDiv f (fullR i)

/-- The rational `1/(256 k³)`. -/
def uQ (k : ℕ) : ℚ := 1 / (256 * (k : ℚ) ^ 3)

/-- **The registers of the trials**: the full bank, the movable parents, the background table,
the subpieces, and the threshold `u = (t/2)/(128 k³)`. -/
def exRegsM (buyer : Fin k → Fin n) (inp : FinIn n k) (ctx : FinCtx n k) : ProgM n (ExRegs k) := do
  let fullR ← tabulateM k fun i => addAllM (ctx.bR i) ((List.finRange k).map fun ℓ => ctx.cR ℓ i)
  let movR ← tabulateM k fun i => tabulateM k fun mm => pvM ctx.P (ctx.mov inp mm) (buyer i)
  let fbR ← tabulateM k fun i => pvM ctx.P (.fb (ctx.lam2 inp)) (buyer i)
  let w1 ← tabulateM k fun i => totalChartValM (ctx.P.sub ctx.loc.pid) (buyer i)
  let w2 ← tabulateM k fun i => totalChartValM (ctx.P.sub .cs) (buyer i)
  let backR ← tabulateM k fun i => tabulateM k fun x => backEntryM inp ctx movR fbR fullR i x
  let valR ← tabulateM k fun i => tabulateM k fun mm => emitDiv (movR i mm) (fullR i)
  let w1R ← tabulateM k fun i => emitDiv (w1 i) (fullR i)
  let w2R ← tabulateM k fun i => emitDiv (w2 i) (fullR i)
  let cU ← emitConst (uQ k)
  let uR ← emitMul inp.tR cU
  pure ⟨fullR, movR, fbR, backR, valR, w1R, w2R, uR⟩

/-- The operations of `exRegsM` on charts of length at most `m`. -/
def exOps (k m : ℕ) : ℕ :=
  k * k + k * (k * (3 * m + 5)) + k * (3 * m + 5) + k * (m + 1) + k * (m + 1) +
    k * (k * 6) + k * (k * 1) + k * 1 + k * 1 + 1 + 1

section ExRegsSpec

variable {regs : List ℝ} {buyer : Fin k → Fin n} {inp : FinIn n k} {ctx : FinCtx n k}
  {u D : Fin k → ℝ} {t e sigma : ℝ} {m : ℕ}

/-- What the registers of the trials hold. -/
structure ExOK (regs regs' : List ℝ) (V : Fin n → CakeValuation) (buyer : Fin k → Fin n)
    (inp : FinIn n k) (ctx : FinCtx n k) (u : Fin k → ℝ) (t : ℝ) (R : ExRegs k) : Prop where
  full : ∀ i, RegHolds regs' (R.fullR i) (ctx.fullv regs V buyer i)
  back : ∀ i x, RegHolds regs' (R.backR i x)
    ((u i * evalReg regs (ctx.TR i x) - ctx.cv regs V buyer x i + preAdj regs V buyer inp ctx i x -
      ctx.P.pv regs (V (buyer i)) (ctx.mov inp x)) / ctx.fullv regs V buyer i)
  val : ∀ i mm, RegHolds regs' (R.valR i mm)
    (ctx.P.pv regs (V (buyer i)) (ctx.mov inp mm) / ctx.fullv regs V buyer i)
  w1 : ∀ i, RegHolds regs' (R.w1R i)
    (ctx.P.sv regs (V (buyer i)) ctx.loc.pid / ctx.fullv regs V buyer i)
  w2 : ∀ i, RegHolds regs' (R.w2R i) (ctx.P.sv regs (V (buyer i)) .cs / ctx.fullv regs V buyer i)
  u : RegHolds regs' R.uR (t * (1 / (256 * (k : ℝ) ^ 3)))


theorem CtxOK.mov_lam2 (h : CtxOK regs V buyer inp ctx u D t e sigma m) :
    ctx.mov inp (ctx.lam2 inp) = .cs := by
  have hl := spareLab_ne h.two_le inp.labS (ctx.lam1 inp)
  simp [FinCtx.mov, movP, hl]

theorem CtxOK.mov_lam1 (_h : CtxOK regs V buyer inp ctx u D t e sigma m) :
    ctx.mov inp (ctx.lam1 inp) = ctx.loc.pid := by
  simp [FinCtx.mov, movP]

theorem backEntryM_spec (h : CtxOK regs V buyer inp ctx u D t e sigma m) {regsC : List ℝ}
    (hpC : regs <+: regsC) {movR : Fin k → Fin k → Reg} {fbR fullR : Fin k → Reg}
    (hmov : ∀ i mm, RegHolds regsC (movR i mm) (ctx.P.pv regs (V (buyer i)) (ctx.mov inp mm)))
    (hfb : ∀ i, RegHolds regsC (fbR i) (ctx.P.pv regs (V (buyer i)) (.fb (ctx.lam2 inp))))
    (hfull : ∀ i, RegHolds regsC (fullR i) (ctx.fullv regs V buyer i))
    (hF : ∀ i, 0 < ctx.fullv regs V buyer i) (i x : Fin k) :
    ProgSpec (backEntryM inp ctx movR fbR fullR i x) V regsC 0 6 fun r regs' =>
      RegHolds regs' r ((u i * evalReg regs (ctx.TR i x) - ctx.cv regs V buyer x i +
        preAdj regs V buyer inp ctx i x - ctx.P.pv regs (V (buyer i)) (ctx.mov inp x)) /
          ctx.fullv regs V buyer i) := by
  have hl := spareLab_ne h.two_le inp.labS (ctx.lam1 inp)
  have hu := (h.u_reg i).mono hpC
  have hT : RegHolds regsC (ctx.TR i x) (evalReg regs (ctx.TR i x)) :=
    ⟨lt_length_of_isPrefix hpC (h.T_reg i x).1, evalReg_of_isPrefix hpC (h.T_reg i x).1⟩
  have hc := (h.c_reg x i).mono hpC
  have hz := h.zero.mono hpC
  unfold backEntryM
  refine ProgSpec.bind_sub (emitMul_spec hu.1 hT.1) (Nat.zero_le _) (by omega)
    fun a r₁ hp₁ ha => ?_
  refine ProgSpec.bind_sub (emitSub_spec ha.1 (lt_length_of_isPrefix hp₁ hc.1)) (Nat.zero_le _)
    (by omega) fun b r₂ hp₂ hb => ?_
  have hp₁₂ := hp₁.trans hp₂
  -- the adjustment
  have hadj : ProgSpec (if inp.labS = ctx.lam1 inp then
      (if x = inp.labS then emitSub (fbR i) (movR i (ctx.lam2 inp))
       else if x = ctx.lam2 inp then emitSub (movR i (ctx.lam2 inp)) (fbR i)
       else pure ctx.zeroR)
      else pure ctx.zeroR : ProgM n Reg) V r₂ 0 1 fun c regs' =>
        RegHolds regs' c (preAdj regs V buyer inp ctx i x) := by
    have hm2 := (hmov i (ctx.lam2 inp)).mono hp₁₂
    have hf := (hfb i).mono hp₁₂
    rw [h.mov_lam2] at hm2
    unfold preAdj
    refine ProgSpec.ite' (fun hS => ?_) (fun hS => ProgSpec.pure_le ?_)
    · rw [ite_eq_left hS]
      refine ProgSpec.ite' (fun hx => ?_) (fun hx => ProgSpec.ite' (fun hx2 => ?_)
        (fun hx2 => ProgSpec.pure_le ?_))
      · refine (emitSub_spec hf.1 hm2.1).weaken fun c regs' _ hc' => ⟨hc'.1, ?_⟩
        have hx2 : ¬ ctx.lam2 inp = x := by rw [hx, hS]; exact hl
        rw [hc'.2, hf.2, hm2.2, ite_eq_left hx.symm, ite_eq_right hx2]
        ring
      · refine (emitSub_spec hm2.1 hf.1).weaken fun c regs' _ hc' => ⟨hc'.1, ?_⟩
        rw [hc'.2, hf.2, hm2.2, ite_eq_right (fun e => hx e.symm), ite_eq_left hx2.symm]
        ring
      · refine ⟨(hz.mono hp₁₂).1, ?_⟩
        rw [(hz.mono hp₁₂).2, ite_eq_right (fun e => hx e.symm),
          ite_eq_right (fun e => hx2 e.symm)]
        ring
    · rw [ite_eq_right hS]
      exact hz.mono hp₁₂
  refine ProgSpec.bind_sub hadj (Nat.zero_le _) (by omega) fun c r₃ hp₃ hc' => ?_
  refine ProgSpec.bind_sub (emitAdd_spec (lt_length_of_isPrefix hp₃ hb.1) hc'.1) (Nat.zero_le _)
    (by omega) fun d r₄ hp₄ hd => ?_
  have hp₁₄ := hp₁₂.trans (hp₃.trans hp₄)
  have hmx := (hmov i x).mono hp₁₄
  refine ProgSpec.bind_sub (emitSub_spec hd.1 hmx.1) (Nat.zero_le _) (by omega)
    fun f r₅ hp₅ hf => ?_
  have hfu := (hfull i).mono (hp₁₄.trans hp₅)
  refine (emitDiv_spec hf.1 hfu.1 (by rw [hfu.2]; exact (hF i).ne')).mono le_rfl (by omega)
    fun r regs' _ hr => ⟨hr.1, ?_⟩
  rw [hr.2, hfu.2, hf.2, hmx.2, hd.2, evalReg_of_isPrefix hp₃ hb.1, hc'.2, hb.2, ha.2, hu.2,
    hT.2, evalReg_of_isPrefix hp₁ hc.1, hc.2]


theorem uQ_cast (k : ℕ) : ((uQ k : ℚ) : ℝ) = 1 / (256 * (k : ℝ) ^ 3) := by
  unfold uQ; push_cast; ring

theorem exRegsM_spec (h : CtxOK regs V buyer inp ctx u D t e sigma m)
    (hF : ∀ i, 0 < ctx.fullv regs V buyer i) :
    ProgSpec (exRegsM buyer inp ctx) V regs 0 (exOps k m) fun R regs' =>
      ExOK regs regs' V buyer inp ctx u t R := by
  have hbuy : ∀ i, buyer i ∈ grpSet buyer := mem_grpSet buyer
  unfold exRegsM
  -- the full bank
  refine ProgSpec.bind_sub (tabulateM_spec (op := k)
      (fun i r regs' => RegHolds regs' r (ctx.fullv regs V buyer i))
      (fun _ _ _ _ hp h' => h'.mono hp) fun i regsC hpC => ?_) (Nat.zero_le _)
      (by unfold exOps; omega) fun fullR r₁ hp₁ hfull => ?_
  · have := addAllM_spec (V := V) (regs := regsC) ((List.finRange k).map fun ℓ => ctx.cR ℓ i)
      (ctx.bR i) (ctx.bv regs V buyer i) ((h.b_reg i).mono hpC) (fun r hr => by
        obtain ⟨ℓ, -, rfl⟩ := List.mem_map.mp hr
        exact lt_length_of_isPrefix hpC (h.c_reg ℓ i).1)
    refine this.mono le_rfl (by simp) fun out regs' _ ho => ⟨ho.1, ?_⟩
    rw [ho.2, FinCtx.fullv, List.map_map, Fin.sum_univ_def]
    congr 2
    exact List.map_congr_left fun ℓ _ => by
      simp only [Function.comp_apply, ((h.c_reg ℓ i).mono hpC).2]
  -- the movable parents
  refine ProgSpec.bind_sub (tabulateM_spec (op := k * (3 * m + 5))
      (fun i (f : Fin k → Reg) regs' => ∀ mm, RegHolds regs' (f mm)
        (ctx.P.pv regs (V (buyer i)) (ctx.mov inp mm)))
      (fun _ _ _ _ hp h' mm => (h' mm).mono hp) fun i regsC hpC => ?_) (Nat.zero_le _)
      (by unfold exOps; omega) fun movR r₂ hp₂ hmov => ?_
  · refine tabulateM_spec (fun mm r regs' => RegHolds regs' r
      (ctx.P.pv regs (V (buyer i)) (ctx.mov inp mm))) (fun _ _ _ _ hp h' => h'.mono hp)
      fun mm regsD hpD => ?_
    have hp' := hp₁.trans (hpC.trans hpD)
    refine (pvM_spec (h.phys.of_isPrefix hp') (ctx.mov inp mm) (hbuy i)
      (h.lengths.2 _)).weaken fun out regs' _ ho => ⟨ho.1, by rw [ho.2, h.phys.pv_eq' hp']⟩
  have hp₁₂ := hp₁.trans hp₂
  -- the filler `fb lam2`
  refine ProgSpec.bind_sub (tabulateM_spec (op := 3 * m + 5)
      (fun i r regs' => RegHolds regs' r (ctx.P.pv regs (V (buyer i)) (.fb (ctx.lam2 inp))))
      (fun _ _ _ _ hp h' => h'.mono hp) fun i regsC hpC => ?_) (Nat.zero_le _)
      (by unfold exOps; omega) fun fbR r₃ hp₃ hfb => ?_
  · have hp' := hp₁₂.trans hpC
    refine (pvM_spec (h.phys.of_isPrefix hp') _ (hbuy i) (h.lengths.2 _)).weaken
      fun out regs' _ ho => ⟨ho.1, by rw [ho.2, h.phys.pv_eq' hp']⟩
  have hp₁₃ := hp₁₂.trans hp₃
  -- the two subpieces
  refine ProgSpec.bind_sub (tabulateM_spec (op := m + 1)
      (fun i r regs' => RegHolds regs' r (ctx.P.sv regs (V (buyer i)) ctx.loc.pid))
      (fun _ _ _ _ hp h' => h'.mono hp) fun i regsC hpC => ?_) (Nat.zero_le _)
      (by unfold exOps; omega) fun w1 r₄ hp₄ hw1 => ?_
  · have hp' := hp₁₃.trans hpC
    refine ((totalChartValM_spec ((h.phys.of_isPrefix hp').sub_valid _) (hbuy i)).mono le_rfl
      (by have := (h.lengths.2 ctx.loc.pid).2.1; omega) fun _ _ _ h' => h').weaken
      fun out regs' _ ho => ⟨ho.1, ?_⟩
    rw [ho.2, (h.phys.sub_valid _).chartSet_of_isPrefix hp']
    rfl
  have hp₁₄ := hp₁₃.trans hp₄
  refine ProgSpec.bind_sub (tabulateM_spec (op := m + 1)
      (fun i r regs' => RegHolds regs' r (ctx.P.sv regs (V (buyer i)) .cs))
      (fun _ _ _ _ hp h' => h'.mono hp) fun i regsC hpC => ?_) (Nat.zero_le _)
      (by unfold exOps; omega) fun w2 r₅ hp₅ hw2 => ?_
  · have hp' := hp₁₄.trans hpC
    refine ((totalChartValM_spec ((h.phys.of_isPrefix hp').sub_valid _) (hbuy i)).mono le_rfl
      (by have := (h.lengths.2 .cs).2.1; omega) fun _ _ _ h' => h').weaken
      fun out regs' _ ho => ⟨ho.1, ?_⟩
    rw [ho.2, (h.phys.sub_valid _).chartSet_of_isPrefix hp']
    rfl
  have hp₁₅ := hp₁₄.trans hp₅
  -- the background table
  refine ProgSpec.bind_sub (tabulateM_spec (op := k * 6)
      (fun i (f : Fin k → Reg) regs' => ∀ x, RegHolds regs' (f x)
        ((u i * evalReg regs (ctx.TR i x) - ctx.cv regs V buyer x i +
          preAdj regs V buyer inp ctx i x - ctx.P.pv regs (V (buyer i)) (ctx.mov inp x)) /
            ctx.fullv regs V buyer i))
      (fun _ _ _ _ hp h' x => (h' x).mono hp) fun i regsC hpC => ?_) (Nat.zero_le _)
      (by unfold exOps; omega) fun backR r₆ hp₆ hback => ?_
  · refine tabulateM_spec (fun x r regs' => RegHolds regs' r
      ((u i * evalReg regs (ctx.TR i x) - ctx.cv regs V buyer x i +
          preAdj regs V buyer inp ctx i x - ctx.P.pv regs (V (buyer i)) (ctx.mov inp x)) /
            ctx.fullv regs V buyer i)) (fun _ _ _ _ hp h' => h'.mono hp) fun x regsD hpD => ?_
    have hq := hp₂.trans (hp₃.trans (hp₄.trans (hp₅.trans (hpC.trans hpD))))
    have hq₁ := hp₃.trans (hp₄.trans (hp₅.trans (hpC.trans hpD)))
    exact backEntryM_spec h (hp₁₅.trans (hpC.trans hpD)) (fun i mm => (hmov i mm).mono hq₁)
      (fun i => (hfb i).mono (hp₄.trans (hp₅.trans (hpC.trans hpD))))
      (fun i => (hfull i).mono hq) hF i x
  have hp₁₆ := hp₁₅.trans hp₆
  -- the whole-parent values
  have hfull₆ : ∀ i, RegHolds r₆ (fullR i) (ctx.fullv regs V buyer i) := fun i =>
    (hfull i).mono (hp₂.trans (hp₃.trans (hp₄.trans (hp₅.trans hp₆))))
  refine ProgSpec.bind_sub (tabulateM_spec (op := k * 1)
      (fun i (f : Fin k → Reg) regs' => ∀ mm, RegHolds regs' (f mm)
        (ctx.P.pv regs (V (buyer i)) (ctx.mov inp mm) / ctx.fullv regs V buyer i))
      (fun _ _ _ _ hp h' mm => (h' mm).mono hp) fun i regsC hpC => ?_) (Nat.zero_le _)
      (by unfold exOps; omega) fun valR r₇ hp₇ hval => ?_
  · refine tabulateM_spec (fun mm r regs' => RegHolds regs' r
      (ctx.P.pv regs (V (buyer i)) (ctx.mov inp mm) / ctx.fullv regs V buyer i))
      (fun _ _ _ _ hp h' => h'.mono hp) fun mm regsD hpD => ?_
    have a := (hmov i mm).mono (hp₃.trans (hp₄.trans (hp₅.trans (hp₆.trans (hpC.trans hpD)))))
    have b := (hfull₆ i).mono (hpC.trans hpD)
    refine (emitDiv_spec a.1 b.1 (by rw [b.2]; exact (hF i).ne')).weaken fun r regs' _ hr =>
      ⟨hr.1, by rw [hr.2, a.2, b.2]⟩
  have hfull₇ : ∀ i, RegHolds r₇ (fullR i) (ctx.fullv regs V buyer i) := fun i =>
    (hfull₆ i).mono hp₇
  refine ProgSpec.bind_sub (tabulateM_spec (op := 1)
      (fun i r regs' => RegHolds regs' r
        (ctx.P.sv regs (V (buyer i)) ctx.loc.pid / ctx.fullv regs V buyer i))
      (fun _ _ _ _ hp h' => h'.mono hp) fun i regsC hpC => ?_) (Nat.zero_le _)
      (by unfold exOps; omega) fun w1R r₈ hp₈ hw1R => ?_
  · have a := (hw1 i).mono (hp₅.trans (hp₆.trans (hp₇.trans hpC)))
    have b := (hfull₇ i).mono hpC
    refine (emitDiv_spec a.1 b.1 (by rw [b.2]; exact (hF i).ne')).weaken fun r regs' _ hr =>
      ⟨hr.1, by rw [hr.2, a.2, b.2]⟩
  refine ProgSpec.bind_sub (tabulateM_spec (op := 1)
      (fun i r regs' => RegHolds regs' r
        (ctx.P.sv regs (V (buyer i)) .cs / ctx.fullv regs V buyer i))
      (fun _ _ _ _ hp h' => h'.mono hp) fun i regsC hpC => ?_) (Nat.zero_le _)
      (by unfold exOps; omega) fun w2R r₉ hp₉ hw2R => ?_
  · have a := (hw2 i).mono (hp₆.trans (hp₇.trans (hp₈.trans hpC)))
    have b := (hfull₇ i).mono (hp₈.trans hpC)
    refine (emitDiv_spec a.1 b.1 (by rw [b.2]; exact (hF i).ne')).weaken fun r regs' _ hr =>
      ⟨hr.1, by rw [hr.2, a.2, b.2]⟩
  refine ProgSpec.bind_sub (emitConst_spec (uQ k)) (Nat.zero_le _)
    (by unfold exOps; omega) fun cU r₁₀ hp₁₀ hcU => ?_
  have ht := h.t_reg.mono (hp₁₆.trans (hp₇.trans (hp₈.trans (hp₉.trans hp₁₀))))
  refine ProgSpec.bind_sub (emitMul_spec ht.1 hcU.1) (Nat.zero_le _)
    (by unfold exOps; omega) fun uR r₁₁ hp₁₁ huR => ProgSpec.pure_le ?_
  have q₁ := hp₈.trans (hp₉.trans (hp₁₀.trans hp₁₁))
  refine ⟨fun i => (hfull₇ i).mono q₁, fun i x => (hback i x).mono (hp₇.trans q₁),
    fun i mm => (hval i mm).mono q₁, fun i => (hw1R i).mono (hp₉.trans (hp₁₀.trans hp₁₁)),
    fun i => (hw2R i).mono (hp₁₀.trans hp₁₁), huR.1, ?_⟩
  rw [huR.2, ht.2, hcU.2, uQ_cast]

end ExRegsSpec

/-! ### The trials of Proposition 1 in the physical layout -/

/-- The two swaps that bring the first witness parent (slot `lam1`) to `j` and the spare
(slot `l2`) to `ℓ`: label `x` receives the parent of slot `piP lam1 l2 j ℓ x`. -/
def piP (lam1 l2 j ℓ : Fin k) : Equiv.Perm (Fin k) :=
  Equiv.swap (Equiv.swap ℓ l2 j) lam1 * Equiv.swap ℓ l2

theorem piP_apply {lam1 l2 j ℓ : Fin k} (hl : l2 ≠ lam1) (hjℓ : j ≠ ℓ) :
    piP lam1 l2 j ℓ j = lam1 ∧ piP lam1 l2 j ℓ ℓ = l2 := by
  constructor
  · show Equiv.swap (Equiv.swap ℓ l2 j) lam1 (Equiv.swap ℓ l2 j) = lam1
    exact Equiv.swap_apply_left _ _
  · show Equiv.swap (Equiv.swap ℓ l2 j) lam1 (Equiv.swap ℓ l2 ℓ) = l2
    rw [Equiv.swap_apply_left]
    apply Equiv.swap_apply_of_ne_of_ne _ hl
    intro e
    have := congrArg (Equiv.swap ℓ l2) e
    rw [Equiv.swap_apply_self, Equiv.swap_apply_right] at this
    exact hjℓ this.symm

/-- Where the `pre`/`post` parts (`ρ`) and the `sub` parts (`τ`) of the movable parents go in a
trial: nowhere for the baseline; for an exchange the bodies follow `piP` and the subpieces are
exchanged (`inter = false`), or the subpieces follow `piP` and the bodies are exchanged
(`inter = true`). -/
def rhoTau (lam1 l2 : Fin k) : Option (Fin k × Fin k × Bool) →
    Equiv.Perm (Fin k) × Equiv.Perm (Fin k)
  | none => (1, 1)
  | some (j, ℓ, false) => (piP lam1 l2 j ℓ, piP lam1 l2 j ℓ * Equiv.swap j ℓ)
  | some (j, ℓ, true) => (piP lam1 l2 j ℓ * Equiv.swap j ℓ, piP lam1 l2 j ℓ)

/-- The layout of a trial. -/
def cLay (inp : FinIn n k) (ctx : FinCtx n k) (c : Option (Fin k × Fin k × Bool)) : Lay k :=
  trialLay (lay0 inp ctx) (ctx.mov inp) (rhoTau (ctx.lam1 inp) (ctx.lam2 inp) c).1
    (rhoTau (ctx.lam1 inp) (ctx.lam2 inp) c).2

/-- The stage state of a trial with matching `M`. -/
def cSt (inp : FinIn n k) (ctx : FinCtx n k) (c : Option (Fin k × Fin k × Bool))
    (M : Equiv.Perm (Fin k)) : StageState n k :=
  ⟨ctx.P.bankChart (cLay inp ctx c), ctx.P.bundle (cLay inp ctx c), inp.G, M⟩

/-- The stage state of a trial with matching `M`, with the labels as charts. -/
def cStC (inp : FinIn n k) (ctx : FinCtx n k) (c : Option (Fin k × Fin k × Bool))
    (M : Equiv.Perm (Fin k)) : ChartStageState n k :=
  layState ctx.P (cLay inp ctx c) inp.G M

theorem cStC_toStageState (inp : FinIn n k) (ctx : FinCtx n k)
    (c : Option (Fin k × Fin k × Bool)) (M : Equiv.Perm (Fin k)) :
    (cStC inp ctx c M).toStageState = cSt inp ctx c M :=
  layState_toStageState ctx.P (cLay inp ctx c) inp.G M

theorem cStC_bank (inp : FinIn n k) (ctx : FinCtx n k) (c : Option (Fin k × Fin k × Bool))
    (M : Equiv.Perm (Fin k)) : (cStC inp ctx c M).bank = (cSt inp ctx c M).bank := rfl

/-- The swaps of the search, as `findOnePairPhysicalM` takes them. -/
def swA1 (l2 : Fin k) (j ℓ : Fin k) : Fin k := Equiv.swap ℓ l2 j
def swB1 (lam1 : Fin k) (_j _ℓ : Fin k) : Fin k := lam1
def swA2 (_j ℓ : Fin k) : Fin k := ℓ
def swB2 (l2 : Fin k) (_j _ℓ : Fin k) : Fin k := l2

theorem twoSwaps_eq (lam1 l2 j ℓ : Fin k) :
    Section3.Trials.twoSwaps (id : Fin k → Fin k) (swA1 l2 j ℓ) (swB1 lam1 j ℓ) (swA2 j ℓ)
      (swB2 l2 j ℓ) = ⇑(piP lam1 l2 j ℓ) := by
  funext x
  simp [Section3.Trials.twoSwaps, piP, swA1, swB1, swA2, swB2, Equiv.Perm.mul_apply]

theorem rhoTau_cases {lam1 l2 : Fin k} (hl : l2 ≠ lam1) {c : Option (Fin k × Fin k × Bool)}
    (hc : ∀ j ℓ b, c = some (j, ℓ, b) → j ≠ ℓ) (x : Fin k) :
    (rhoTau lam1 l2 c).2 x = (rhoTau lam1 l2 c).1 x ∨
      ((rhoTau lam1 l2 c).1 x = lam1 ∧ (rhoTau lam1 l2 c).2 x = l2) ∨
      ((rhoTau lam1 l2 c).1 x = l2 ∧ (rhoTau lam1 l2 c).2 x = lam1) := by
  rcases c with _ | ⟨j, ℓ, b⟩
  · exact Or.inl rfl
  have hjℓ := hc j ℓ b rfl
  obtain ⟨h1, h2⟩ := piP_apply (j := j) (ℓ := ℓ) hl hjℓ
  by_cases hxj : x = j
  · subst hxj
    cases b
    · right; left
      simp only [rhoTau, Equiv.Perm.mul_apply, Equiv.swap_apply_left]
      exact ⟨h1, h2⟩
    · right; right
      simp only [rhoTau, Equiv.Perm.mul_apply, Equiv.swap_apply_left]
      exact ⟨h2, h1⟩
  · by_cases hxℓ : x = ℓ
    · subst hxℓ
      cases b
      · right; right
        simp only [rhoTau, Equiv.Perm.mul_apply, Equiv.swap_apply_right]
        exact ⟨h2, h1⟩
      · right; left
        simp only [rhoTau, Equiv.Perm.mul_apply, Equiv.swap_apply_right]
        exact ⟨h1, h2⟩
    · left
      cases b <;> simp [rhoTau, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hxj hxℓ]

theorem mem_onePairCands_cases {c : Option (Fin k × Fin k × Bool)}
    (hc : c ∈ Section3.onePairCands k) : ∀ j ℓ b, c = some (j, ℓ, b) → j ≠ ℓ := by
  intro j ℓ b e
  subst e
  simp only [Section3.onePairCands, List.mem_cons, reduceCtorEq, false_or, List.mem_flatMap,
    Section3.offDiagPairs, List.mem_filter, decide_eq_true_eq] at hc
  obtain ⟨⟨j', ℓ'⟩, ⟨-, hne⟩, hmem⟩ := hc
  simp only [Option.some.injEq, Prod.mk.injEq, List.not_mem_nil, or_false] at hmem
  rcases hmem with ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ <;> exact hne

section TrialFacts

variable {regs : List ℝ} {buyer : Fin k → Fin n} {inp : FinIn n k} {ctx : FinCtx n k}
  {u D : Fin k → ℝ} {t e sigma : ℝ} {m : ℕ}

theorem CtxOK.mov_inj (h : CtxOK regs V buyer inp ctx u D t e sigma m) :
    Function.Injective (ctx.mov inp) :=
  movP_inj ctx.loc.pid_ne_cs (fun m' => by cases ctx.loc <;> simp [WLoc.pid])
    (spareLab_ne h.two_le inp.labS (ctx.lam1 inp))

theorem mov_ne_wd (inp : FinIn n k) (ctx : FinCtx n k) (mm ℓ : Fin k) : ctx.mov inp mm ≠ .wd ℓ := by
  unfold FinCtx.mov movP
  split_ifs
  · exact ctx.loc.pid_ne_wd ℓ
  · simp
  · simp

theorem cLay_none (hk : 2 ≤ k) (c : Option (Fin k × Fin k × Bool)) (p : PId k) :
    (cLay inp ctx c).sh p = none ↔ ∃ ℓ, p = .wd ℓ ∧ (fun _ : Fin k => true) ℓ = true := by
  by_cases hp : ∃ mm, ctx.mov inp mm = p
  · obtain ⟨mm, rfl⟩ := hp
    have hinj : Function.Injective (ctx.mov inp) :=
      movP_inj ctx.loc.pid_ne_cs (fun m' => by cases ctx.loc <;> simp [WLoc.pid])
        (spareLab_ne hk inp.labS (ctx.lam1 inp))
    simp only [cLay, trialLay, find_mov hinj, reduceCtorEq, false_iff, not_exists, not_and]
    exact fun ℓ e => absurd e (mov_ne_wd inp ctx mm ℓ)
  · push Not at hp
    rw [← lay0_none (inp := inp) (ctx := ctx)]
    simp only [cLay, trialLay, find_mov_none hp]

end TrialFacts

section TrialFacts2

variable {regs : List ℝ} {buyer : Fin k → Fin n} {inp : FinIn n k} {ctx : FinCtx n k}
  {u D : Fin k → ℝ} {t e sigma : ℝ} {m : ℕ}

theorem CtxOK.val_cLay (h : CtxOK regs V buyer inp ctx u D t e sigma m)
    (c : Option (Fin k × Fin k × Bool)) (v : CakeValuation) (x : Fin k) :
    v.val (evalBundle regs (ctx.P.bundle (cLay inp ctx c) x)) =
      v.val (evalBundle regs (ctx.P.bundle (lay0 inp ctx) x)) - ctx.P.pv regs v (ctx.mov inp x) +
        (ctx.P.pv regs v (ctx.mov inp ((rhoTau (ctx.lam1 inp) (ctx.lam2 inp) c).1 x)) -
          ctx.P.sv regs v (ctx.mov inp ((rhoTau (ctx.lam1 inp) (ctx.lam2 inp) c).1 x))) +
        ctx.P.sv regs v (ctx.mov inp ((rhoTau (ctx.lam1 inp) (ctx.lam2 inp) c).2 x)) :=
  val_trialLay h.phys v h.mov_inj h.lay0_pos _ _ x

/-- **The physical trial tables.** In units of the full bank, the labels of a trial layout are the
tables of Proposition 1 in the swap model. -/
theorem CtxOK.table_eq (h : CtxOK regs V buyer inp ctx u D t e sigma m)
    {c : Option (Fin k × Fin k × Bool)} (hc : c ∈ Section3.onePairCands k) (i x : Fin k) :
    (V (buyer i)).val (evalBundle regs (ctx.P.bundle (cLay inp ctx c) x)) /
        ctx.fullv regs V buyer i =
      Section3.onePairPhysTable
        (fun i x => ((V (buyer i)).val (evalBundle regs (ctx.P.bundle (lay0 inp ctx) x)) -
          ctx.P.pv regs (V (buyer i)) (ctx.mov inp x)) / ctx.fullv regs V buyer i)
        (fun i mm => ctx.P.pv regs (V (buyer i)) (ctx.mov inp mm) / ctx.fullv regs V buyer i) id
        (swA1 (ctx.lam2 inp)) (swB1 (ctx.lam1 inp)) swA2 (swB2 (ctx.lam2 inp))
        (fun i => ctx.P.sv regs (V (buyer i)) ctx.loc.pid / ctx.fullv regs V buyer i)
        (fun i => ctx.P.sv regs (V (buyer i)) .cs / ctx.fullv regs V buyer i) c i x := by
  have hl := spareLab_ne h.two_le inp.labS (ctx.lam1 inp)
  rw [h.val_cLay]
  rcases c with _ | ⟨j, ℓ, b⟩
  · simp only [rhoTau, Section3.onePairPhysTable, Section3.Trials.placeTable, id,
      Equiv.Perm.coe_one]
    ring
  have hjℓ := mem_onePairCands_cases hc j ℓ b rfl
  obtain ⟨h1, h2⟩ := piP_apply (j := j) (ℓ := ℓ) hl hjℓ
  simp only [Section3.onePairPhysTable, Section3.Trials.exchTable, twoSwaps_eq]
  have m1 := h.mov_lam1
  have m2 := h.mov_lam2
  by_cases hxj : x = j
  · subst hxj
    cases b <;> simp [rhoTau, Equiv.Perm.mul_apply, h1, h2, m1, m2] <;> ring
  · by_cases hxℓ : x = ℓ
    · subst hxℓ
      cases b <;> simp [rhoTau, Equiv.Perm.mul_apply, h1, h2, m1, m2, hxj] <;> ring
    · cases b <;> simp [rhoTau, Equiv.Perm.mul_apply, hxj, hxℓ,
        Equiv.swap_apply_of_ne_of_ne hxj hxℓ] <;> ring

end TrialFacts2

section TrialShortfall

variable {regs : List ℝ} {buyer : Fin k → Fin n} {inp : FinIn n k} {ctx : FinCtx n k}
  {u D : Fin k → ℝ} {t e sigma : ℝ} {m : ℕ}

theorem vFull_U (_h : CtxOK regs V buyer inp ctx u D t e sigma m) (i : Fin k) :
    Finance.vFull (fun i => ctx.bv regs V buyer i / u i) (fun i => ctx.cv regs V buyer inp.a₀ i / u i)
      (fun (ℓ : Comp inp.a₀) i => ctx.cv regs V buyer ℓ.1 i / u i) i =
      ctx.fullv regs V buyer i / u i := by
  have := vFull_eq (regs := regs) (V := V) (buyer := buyer) inp ctx i
  unfold Finance.vFull at this ⊢
  rw [← this, add_div, add_div, Finset.sum_div]

theorem CtxOK.witness_small (h : CtxOK regs V buyer inp ctx u D t e sigma m) (i : Fin k)
    (hF : 0 < ctx.fullv regs V buyer i) :
    D i * u i / ctx.fullv regs V buyer i ≤ 1 / Finance.K_scale k := by
  have hw := Finance.witness_diff_le h.hyp h.anchor
    (vR := fun (ℓ : Comp inp.a₀) i => ctx.cv regs V buyer ℓ.1 i / u i)
    (fun ℓ i => div_nonneg (h.cv_nonneg ℓ.1 i) (h.u_pos i).le) i
  rw [vFull_U h i] at hw
  have hu := h.u_pos i
  calc D i * u i / ctx.fullv regs V buyer i = D i / (ctx.fullv regs V buyer i / u i) := by
        field_simp
    _ ≤ 1 / Finance.K_scale k := hw

/-- **The shortfall of a trial.** On every open comparison, the tested matching loses at most
`N^{-500} + 12 N^{-20} + 2/K + 10 e` in full bank units in every trial (lines 707–709). -/
theorem CtxOK.trial_cmp (h : CtxOK regs V buyer inp ctx u D t e sigma m)
    (hxr : ∀ i j, 0 < ctx.bv regs V buyer i + ctx.cv regs V buyer inp.a₀ i →
      0 < ctx.bv regs V buyer j + ctx.cv regs V buyer inp.a₀ j →
      ctx.xa regs V buyer inp i - ctx.xa regs V buyer inp j < Finance.NinvPow k 100)
    (hzr : ∀ ℓ, ℓ ≠ inp.a₀ → ∀ i j,
      0 < ctx.bv regs V buyer i + ctx.cv regs V buyer inp.a₀ i + ctx.cv regs V buyer ℓ i →
      0 < ctx.bv regs V buyer j + ctx.cv regs V buyer inp.a₀ j + ctx.cv regs V buyer ℓ j →
      Finance.zR (ctx.bv regs V buyer) (ctx.cv regs V buyer inp.a₀) (ctx.cv regs V buyer ℓ) i -
        Finance.zR (ctx.bv regs V buyer) (ctx.cv regs V buyer inp.a₀) (ctx.cv regs V buyer ℓ) j <
        Finance.NinvPow k 20)
    (hall : ∀ i, 0 < ctx.bv regs V buyer i + ctx.cv regs V buyer inp.a₀ i)
    {c : Option (Fin k × Fin k × Bool)} (hc : c ∈ Section3.onePairCands k) {i j : Fin k}
    (hij : (i, j) ∈ inp.G) :
    (V (buyer i)).val (evalBundle regs (ctx.P.bundle (cLay inp ctx c) j)) /
        ctx.fullv regs V buyer i -
      (V (buyer i)).val (evalBundle regs (ctx.P.bundle (cLay inp ctx c) (inp.M i))) /
        ctx.fullv regs V buyer i ≤
      Finance.NinvPow k 500 + 12 * Finance.NinvPow k 20 + 2 / Finance.K_scale k + 10 * e := by
  have hk := h.two_le
  have hl := spareLab_ne hk inp.labS (ctx.lam1 inp)
  obtain ⟨hpos, hcrop⟩ := h.all_crops_facts hxr hzr
  have hF := (hpos i).mpr (hall i)
  have hu := h.u_pos i
  set F := ctx.fullv regs V buyer i with hFdef
  set ρ := (rhoTau (ctx.lam1 inp) (ctx.lam2 inp) c).1
  set τ := (rhoTau (ctx.lam1 inp) (ctx.lam2 inp) c).2
  -- the change of every label in the trial
  have hΔ : ∀ x, |(ctx.P.pv regs (V (buyer i)) (ctx.mov inp (ρ x)) -
      ctx.P.pv regs (V (buyer i)) (ctx.mov inp x)) +
      (ctx.P.sv regs (V (buyer i)) (ctx.mov inp (τ x)) -
        ctx.P.sv regs (V (buyer i)) (ctx.mov inp (ρ x)))| ≤
      e * ctx.bv regs V buyer i + D i * u i := by
    intro x
    refine (abs_add_le _ _).trans (add_le_add (h.diam i _ _) ?_)
    rcases rhoTau_cases hl (mem_onePairCands_cases hc) x with e1 | ⟨e1, e2⟩ | ⟨e1, e2⟩
    · rw [show τ x = ρ x from e1, sub_self, abs_zero]
      exact mul_nonneg (h.hyp.D_nonneg i) (h.u_pos i).le
    · rw [show τ x = ctx.lam2 inp from e2, show ρ x = ctx.lam1 inp from e1, h.mov_lam1, h.mov_lam2,
        abs_sub_comm]
      exact h.wit_all i
    · rw [show τ x = ctx.lam1 inp from e2, show ρ x = ctx.lam2 inp from e1, h.mov_lam1,
        h.mov_lam2]
      exact h.wit_all i
  have hlab : ∀ x, (V (buyer i)).val (evalBundle regs (ctx.P.bundle (cLay inp ctx c) x)) =
      u i * evalReg regs (ctx.TR i x) - ctx.cv regs V buyer x i + preAdj regs V buyer inp ctx i x +
        ((ctx.P.pv regs (V (buyer i)) (ctx.mov inp (ρ x)) -
          ctx.P.pv regs (V (buyer i)) (ctx.mov inp x)) +
        (ctx.P.sv regs (V (buyer i)) (ctx.mov inp (τ x)) -
          ctx.P.sv regs (V (buyer i)) (ctx.mov inp (ρ x)))) := fun x => by
    rw [h.val_cLay, h.val_lay0]
    ring
  rw [hlab, hlab]
  -- the comparison before the trials
  have hX : (u i * evalReg regs (ctx.TR i j) + preAdj regs V buyer inp ctx i j) -
      (u i * evalReg regs (ctx.TR i (inp.M i)) + preAdj regs V buyer inp ctx i (inp.M i)) ≤
      u i * sOne regs V buyer ctx u D sigma i + 2 * e * ctx.bv regs V buyer i := by
    have := mul_le_mul_of_nonneg_left (h.short i j hij) hu.le
    have a1 := abs_le.mp (h.preAdj_abs i j)
    have a2 := abs_le.mp (h.preAdj_abs i (inp.M i))
    unfold sOne
    nlinarith
  have key := unit_shortfall hu hF h.hyp.e_nonneg (h.bv_nonneg i) hX
  have hlt := Finance.baseline_shortfall_lt
    (vBank := fun i => ctx.fullv regs V buyer i / u i) h.hyp h.anchor (fun i' => by
      unfold FinCtx.fullv
      rw [add_div]
      have : ctx.cv regs V buyer inp.a₀ i' / u i' ≤ (∑ ℓ, ctx.cv regs V buyer ℓ i') / u i' := by
        apply div_le_div_of_nonneg_right _ (h.u_pos i').le
        exact Finset.single_le_sum (fun ℓ _ => h.cv_nonneg ℓ i') (Finset.mem_univ _)
      linarith)
    (s₁ := sOne regs V buyer ctx u D sigma) (fun i' => by unfold sOne; exact le_rfl)
    (i := i) (div_pos hF hu)
  have hlt' : (sOne regs V buyer ctx u D sigma i + 10 * e * (ctx.bv regs V buyer i / u i)) /
      (F / u i) < Finance.NinvPow k 500 := by unfold sOne at hlt ⊢; exact hlt
  have hc := abs_le.mp (hcrop i (hall i) j (inp.M i))
  have hd1 := abs_le.mp (hΔ j)
  have hd2 := abs_le.mp (hΔ (inp.M i))
  have hbvF : ctx.bv regs V buyer i ≤ F := by
    rw [hFdef, FinCtx.fullv]
    have := Finset.sum_nonneg fun ℓ (_ : ℓ ∈ Finset.univ) => h.cv_nonneg ℓ i
    linarith
  have hws := h.witness_small i hF
  rw [← hFdef] at hc hws
  have heF : e * ctx.bv regs V buyer i / F ≤ e := by
    rw [mul_div_assoc]
    have : ctx.bv regs V buyer i / F ≤ 1 := (div_le_one hF).mpr hbvF
    nlinarith [h.hyp.e_nonneg]
  set A := u i * evalReg regs (ctx.TR i j) + preAdj regs V buyer inp ctx i j
  set Bm := u i * evalReg regs (ctx.TR i (inp.M i)) + preAdj regs V buyer inp ctx i (inp.M i)
  set Δj := (ctx.P.pv regs (V (buyer i)) (ctx.mov inp (ρ j)) -
      ctx.P.pv regs (V (buyer i)) (ctx.mov inp j)) +
    (ctx.P.sv regs (V (buyer i)) (ctx.mov inp (τ j)) -
      ctx.P.sv regs (V (buyer i)) (ctx.mov inp (ρ j)))
  set Δm := (ctx.P.pv regs (V (buyer i)) (ctx.mov inp (ρ (inp.M i))) -
      ctx.P.pv regs (V (buyer i)) (ctx.mov inp (inp.M i))) +
    (ctx.P.sv regs (V (buyer i)) (ctx.mov inp (τ (inp.M i))) -
      ctx.P.sv regs (V (buyer i)) (ctx.mov inp (ρ (inp.M i))))
  have e1 : (u i * evalReg regs (ctx.TR i j) - ctx.cv regs V buyer j i +
        preAdj regs V buyer inp ctx i j + Δj) / F -
      (u i * evalReg regs (ctx.TR i (inp.M i)) - ctx.cv regs V buyer (inp.M i) i +
        preAdj regs V buyer inp ctx i (inp.M i) + Δm) / F =
      (A - Bm) / F - (ctx.cv regs V buyer j i / F - ctx.cv regs V buyer (inp.M i) i / F) +
        (Δj - Δm) / F := by
    simp only [A, Bm]; ring
  rw [e1]
  have hΔF : (Δj - Δm) / F ≤ 2 * (e * ctx.bv regs V buyer i / F) + 2 * (D i * u i / F) := by
    rw [div_le_iff₀ hF]
    have : (2 * (e * ctx.bv regs V buyer i / F) + 2 * (D i * u i / F)) * F =
        2 * (e * ctx.bv regs V buyer i) + 2 * (D i * u i) := by field_simp
    rw [this]
    linarith
  have s1 : (A - Bm) / F < Finance.NinvPow k 500 := lt_of_le_of_lt key hlt'
  have s2 : -(ctx.cv regs V buyer j i / F - ctx.cv regs V buyer (inp.M i) i / F) ≤
      12 * Finance.NinvPow k 20 := by linarith [hc.1]
  have s3 : (Δj - Δm) / F ≤ 2 * e + 2 / Finance.K_scale k := by
    have : 2 / Finance.K_scale k = 2 * (1 / Finance.K_scale k) := by ring
    linarith
  have := h.hyp.e_nonneg
  linarith

end TrialShortfall

/-! ### Credits, threshold and budgets of the exchange -/

theorem rowMax_le_of {G : Fin k → Fin k → Prop} [DecidableRel G] {T : Fin k → Fin k → ℝ}
    {i : Fin k} {c : ℝ} (hne : ∃ j, G i j) (h : ∀ j, G i j → T i j ≤ c) :
    Section1.rowMax G T i ≤ c := by
  obtain ⟨j₀, hj₀⟩ := hne
  have hn : (Finset.univ.filter (G i)).Nonempty := ⟨j₀, by simp [hj₀]⟩
  unfold Section1.rowMax
  rw [dite_eq_left hn]
  exact Finset.sup'_le _ _ fun j hj => h j (by simpa using hj)

/-- **Credit amplification for a trial.** If an open matching loses at most `E` on every open
comparison of the trial table, the least credits of the trial are at most `k E` each. -/
theorem trialCredits_le {G : Finset (Fin k × Fin k)} {T : Fin k → Fin k → ℝ}
    {M₀ : Equiv.Perm (Fin k)} (hM₀ : ∀ i, (i, M₀ i) ∈ G) {E : ℝ}
    (hE : ∀ i j, (i, j) ∈ G → T i j - T i (M₀ i) ≤ E) (j : Fin k) :
    Section3.trialCredits G T j ≤ k * E := by
  have hmax := Section3.trialMatching_isMax ⟨M₀, hM₀⟩ T
  have hM₀' : Section1.IsOpenMatching (fun i j => Section3.openRel G i j = true) M₀ :=
    fun i => Section3.openRel_eq_true.mpr (hM₀ i)
  have hsf : ∀ i, Section1.shortfall (fun i j => Section3.openRel G i j = true) T M₀ i ≤ E := by
    intro i
    unfold Section1.shortfall
    have := rowMax_le_of (G := fun i j => Section3.openRel G i j = true) (T := T) (i := i)
      (c := T i (M₀ i) + E) ⟨M₀ i, Section3.openRel_eq_true.mpr (hM₀ i)⟩ fun j hj => by
        have := hE i j (Section3.openRel_eq_true.mp hj)
        linarith
    linarith
  exact (Section1.shortfall_credit_amplification hmax hM₀' hsf).2.2.2 j

/-- The payment threshold `u = t/(256 k³)` is at least `N^{-3163}` when `t ≥ N^{-3056}`. -/
theorem threshold_ge (hk : 2 ≤ k) {t : ℝ} (ht : Finance.NinvPow k 3056 ≤ t) :
    Section4.nInvPow k 3163 ≤ t * (1 / (256 * (k : ℝ) ^ 3)) := by
  rw [nInvPow_eq_fin]
  have h1 := Finance.k_mul_NinvPow hk (a := 3059) (b := 3058) rfl
  have h2 := Finance.k_mul_NinvPow hk (a := 3058) (b := 3057) rfl
  have h3 := Finance.k_mul_NinvPow hk (a := 3057) (b := 3056) rfl
  have h4 := Finance.NinvPow_anti hk (a := 3163) (b := 3059) (by norm_num)
  have hkp := Finance.k_pos hk
  have hk3 : (0 : ℝ) < 256 * (k : ℝ) ^ 3 := by positivity
  have hp := Finance.NinvPow_pos hk 3056
  have e : (k : ℝ) ^ 3 * Finance.NinvPow k 3059 = Finance.NinvPow k 3056 / 1000000000 := by
    calc (k : ℝ) ^ 3 * Finance.NinvPow k 3059 = k * (k * (k * Finance.NinvPow k 3059)) := by ring
      _ = Finance.NinvPow k 3056 / 1000000000 := by
        rw [h1]
        have : (k : ℝ) * (k * (Finance.NinvPow k 3058 / 1000)) =
            k * (k * Finance.NinvPow k 3058) / 1000 := by ring
        rw [this, h2]
        have : (k : ℝ) * (Finance.NinvPow k 3057 / 1000) = k * Finance.NinvPow k 3057 / 1000 := by
          ring
        rw [this, h3]
        ring
  rw [mul_one_div, le_div_iff₀ hk3]
  have : Finance.NinvPow k 3163 * (256 * (k : ℝ) ^ 3) ≤ 256 * ((k : ℝ) ^ 3 * Finance.NinvPow k 3059) := by
    nlinarith [pow_pos hkp 3]
  rw [e] at this
  linarith

theorem payOps_mono (k : ℕ) {m m' : ℕ} (h : m ≤ m') : payOps k m ≤ payOps k m' := by
  unfold payOps
  have a1 := Nat.mul_le_mul_left k (show m + 1 ≤ m' + 1 by omega)
  have a2 := cutOps_mono h k k
  have a3 := Nat.mul_le_mul_left (k + 1) (Nat.mul_le_mul_left k (show m + k + 6 ≤ m' + k + 6 by omega))
  have a4 : splitPlanOps k (m + k) 0 ≤ splitPlanOps k (m' + k) 0 :=
    splitPlanOps_mono (by omega) k
  omega

/-- **The exchange** (lines 699–711): the registers of the trials, the search of Proposition 1,
and the payment of the marked slacks at `h = u`. -/
def exchangeM (buyer : Fin k → Fin n) (inp : FinIn n k) (ctx : FinCtx n k) :
    ProgM n (FinResult n k) := do
  let R ← exRegsM buyer inp ctx
  let res ← Section3.findOnePairPhysicalM k inp.tIds inp.G R.uR R.backR R.valR id
    (swA1 (ctx.lam2 inp)) (swB1 (ctx.lam1 inp)) swA2 (swB2 (ctx.lam2 inp)) R.w1R R.w2R
  match res with
  | none => pure .fail
  | some (c, out) => do
    let pr ← payTheSlacksChartM buyer inp.r (cStC inp ctx c out.M) out.marks out.pReg R.uR
    pure (.paid pr (cStC inp ctx c out.M))

/-- The operations of the exchange on charts of length at most `m`. -/
def exchOps (k m : ℕ) : ℕ :=
  exOps k m + Section3.C_onePairPhys * (k + 1) ^ 6 + payOps k ((k + 1) * (m + 1))

section Exchange

variable {regs : List ℝ} {buyer : Fin k → Fin n} {inp : FinIn n k} {ctx : FinCtx n k}
  {u D : Fin k → ℝ} {t e sigma : ℝ} {m : ℕ}

theorem exchangeM_spec (h : CtxOK regs V buyer inp ctx u D t e sigma m)
    (hxr : ∀ i j, 0 < ctx.bv regs V buyer i + ctx.cv regs V buyer inp.a₀ i →
      0 < ctx.bv regs V buyer j + ctx.cv regs V buyer inp.a₀ j →
      ctx.xa regs V buyer inp i - ctx.xa regs V buyer inp j < Finance.NinvPow k 100)
    (hzr : ∀ ℓ, ℓ ≠ inp.a₀ → ∀ i j,
      0 < ctx.bv regs V buyer i + ctx.cv regs V buyer inp.a₀ i + ctx.cv regs V buyer ℓ i →
      0 < ctx.bv regs V buyer j + ctx.cv regs V buyer inp.a₀ j + ctx.cv regs V buyer ℓ j →
      Finance.zR (ctx.bv regs V buyer) (ctx.cv regs V buyer inp.a₀) (ctx.cv regs V buyer ℓ) i -
        Finance.zR (ctx.bv regs V buyer) (ctx.cv regs V buyer inp.a₀) (ctx.cv regs V buyer ℓ) j <
        Finance.NinvPow k 20)
    (hall : ∀ i, 0 < ctx.bv regs V buyer i + ctx.cv regs V buyer inp.a₀ i) (hkn : k ≤ n)
    (ht_inj : Function.Injective inp.tIds) (ht_range : ∀ ℓ, 1 ≤ inp.tIds ℓ ∧ inp.tIds ℓ ≤ n)
    (hElem : Section3.IsElementary k inp.G) (htlow : Finance.NinvPow k 3056 ≤ t) :
    ProgSpec (exchangeM buyer inp ctx) V regs (k * (k + 1)) (exchOps k m) fun res regs' =>
      TailPost regs regs' V buyer inp ctx.P res := by
  have hk := h.two_le
  obtain ⟨hpos, -⟩ := h.all_crops_facts hxr hzr
  have hF : ∀ i, 0 < ctx.fullv regs V buyer i := fun i => (hpos i).mpr (hall i)
  unfold exchangeM
  refine ProgSpec.bind_sub (exRegsM_spec h hF) (Nat.zero_le _) (by unfold exchOps; omega)
    fun R r₁ hp₁ hR => ?_
  -- the values of the registers
  have hback : (fun i x => evalReg r₁ (R.backR i x)) = fun i x =>
      ((V (buyer i)).val (evalBundle regs (ctx.P.bundle (lay0 inp ctx) x)) -
        ctx.P.pv regs (V (buyer i)) (ctx.mov inp x)) / ctx.fullv regs V buyer i := by
    funext i x; rw [(hR.back i x).2, h.val_lay0]
  have hval : (fun i mm => evalReg r₁ (R.valR i mm)) = fun i mm =>
      ctx.P.pv regs (V (buyer i)) (ctx.mov inp mm) / ctx.fullv regs V buyer i := by
    funext i mm; exact (hR.val i mm).2
  have hw1 : (fun i => evalReg r₁ (R.w1R i)) = fun i =>
      ctx.P.sv regs (V (buyer i)) ctx.loc.pid / ctx.fullv regs V buyer i := by
    funext i; exact (hR.w1 i).2
  have hw2 : (fun i => evalReg r₁ (R.w2R i)) = fun i =>
      ctx.P.sv regs (V (buyer i)) .cs / ctx.fullv regs V buyer i := by
    funext i; exact (hR.w2 i).2
  have hu : evalReg r₁ R.uR = t * (1 / (256 * (k : ℝ) ^ 3)) := hR.u.2
  have hkp := Finance.k_pos hk
  have hk3 : (0 : ℝ) < 256 * (k : ℝ) ^ 3 := by positivity
  have hug : evalReg r₁ R.uR = (t / 2) / (128 * (k : ℝ) ^ 3) := by
    rw [hu]; field_simp; ring
  -- the witness has range `> t/2`
  have hz : ∃ i₁ i₂, t / 2 ≤ (evalReg r₁ (R.w2R i₁) - evalReg r₁ (R.w1R i₁)) -
      (evalReg r₁ (R.w2R i₂) - evalReg r₁ (R.w1R i₂)) := by
    obtain ⟨i₁, i₂, hlt⟩ := Finance.witness_range h.hyp h.anchor
      (vR := fun (ℓ : Comp inp.a₀) i => ctx.cv regs V buyer ℓ.1 i / u i)
      (fun ℓ => by
        show ctx.cv regs V buyer ℓ.1 ctx.i₀ / u ctx.i₀ = ctx.cv regs V buyer inp.a₀ ctx.i₀ / u ctx.i₀
        rw [h.comp ℓ.1]) (card_comp inp.a₀) inp.r
      (fun i => evalReg r₁ (R.w2R i) - evalReg r₁ (R.w1R i))
      (by simp only [(hR.w1 _).2, (hR.w2 _).2]; rw [h.wit_ref]; ring) (by
        simp only [(hR.w1 _).2, (hR.w2 _).2]
        rw [vFull_U h, ← sub_div, abs_div, abs_of_pos (hF ctx.i₀), abs_sub_comm, h.wit_last]
        have := h.u_pos ctx.i₀
        field_simp)
    exact ⟨i₁, i₂, hlt.le⟩
  have hdiam : ∀ i, ∀ p ∈ (Set.univ : Set (Fin k)), ∀ p' ∈ (Set.univ : Set (Fin k)),
      |evalReg r₁ (R.valR i p) - evalReg r₁ (R.valR i p')| ≤ e := by
    intro i p _ p' _
    rw [(hR.val i p).2, (hR.val i p').2, ← sub_div, abs_div, abs_of_pos (hF i),
      div_le_iff₀ (hF i)]
    have hbvF : ctx.bv regs V buyer i ≤ ctx.fullv regs V buyer i := by
      unfold FinCtx.fullv
      have := Finset.sum_nonneg fun ℓ (_ : ℓ ∈ Finset.univ) => h.cv_nonneg ℓ i
      linarith
    exact (h.diam i _ _).trans (mul_le_mul_of_nonneg_left hbvF h.hyp.e_nonneg)
  have ht0 := h.hyp.t_pos
  refine ProgSpec.bind_sub (Section3.findOnePairPhysicalM_spec' hk hkn ht_inj ht_range hElem
      hR.u.1 (fun i ℓ => (hR.back i ℓ).1) (fun i p => (hR.val i p).1) (fun i => (hR.w1 i).1)
      (fun i => (hR.w2 i).1) id (swA1 (ctx.lam2 inp)) (swB1 (ctx.lam1 inp)) swA2
      (swB2 (ctx.lam2 inp)) Set.univ (g := t / 2) (e := e) (by linarith) hz
      (by rw [hu]; positivity) hug.le h.hyp.e_nonneg (Finance.e_le_g h.hyp) hdiam
      (fun _ _ _ _ _ => trivial) (fun _ _ _ => trivial) (fun _ _ _ => trivial))
    (Nat.zero_le _) (by unfold exchOps; omega) fun res r₂ hp₂ ⟨c, out, hres, hc, hsucc⟩ => ?_
  subst hres
  dsimp only
  have hp₁₂ := hp₁.trans hp₂
  have hphys := h.phys.of_isPrefix hp₁₂
  have hstOK : StageOK r₂ V (grpSet buyer) (cSt inp ctx c out.M) := hphys.stageOK _ _ _
  obtain ⟨hbankval₀, hlen⟩ := h.full_bank (L := cLay inp ctx c) (cLay_none hk c)
  have hbankval : ∀ i, (V (buyer i)).val (chartSet r₂ (cSt inp ctx c out.M).bank) =
      ctx.fullv regs V buyer i := fun i => by
    show (V (buyer i)).val (chartSet r₂ (ctx.P.bankChart (cLay inp ctx c))) = _
    rw [(h.phys.bankChart_valid _).chartSet_of_isPrefix hp₁₂, hbankval₀]
  have hT : Section3.onePairPhysTable (fun i ℓ => evalReg r₁ (R.backR i ℓ))
      (fun i p => evalReg r₁ (R.valR i p)) id (swA1 (ctx.lam2 inp)) (swB1 (ctx.lam1 inp)) swA2
      (swB2 (ctx.lam2 inp)) (fun i => evalReg r₁ (R.w1R i)) (fun i => evalReg r₁ (R.w2R i)) c =
      bankTable r₂ V buyer (cSt inp ctx c out.M) := by
    funext i x
    rw [hback, hval, hw1, hw2, ← h.table_eq hc i x]
    simp only [bankTable, unitVal, hbankval]
    show _ = (V (buyer i)).val (evalBundle r₂ (ctx.P.bundle (cLay inp ctx c) x)) / _
    rw [h.phys.bundle_eq hp₁₂]
  rw [hT] at hsucc
  -- the credits are small
  have hE' : ∀ i j, (i, j) ∈ inp.G → bankTable r₂ V buyer (cSt inp ctx c out.M) i j -
      bankTable r₂ V buyer (cSt inp ctx c out.M) i (inp.M i) ≤
      Finance.NinvPow k 500 + 12 * Finance.NinvPow k 20 + 2 / Finance.K_scale k + 10 * e := by
    intro i j hij
    simp only [bankTable, unitVal, hbankval]
    show (V (buyer i)).val (evalBundle r₂ (ctx.P.bundle (cLay inp ctx c) j)) / _ -
      (V (buyer i)).val (evalBundle r₂ (ctx.P.bundle (cLay inp ctx c) (inp.M i))) / _ ≤ _
    rw [h.phys.bundle_eq hp₁₂, h.phys.bundle_eq hp₁₂]
    exact h.trial_cmp hxr hzr hall hc hij
  have hcred : ∀ j, evalReg r₂ (out.pReg j) ≤ k *
      (Finance.NinvPow k 500 + 12 * Finance.NinvPow k 20 + 2 / Finance.K_scale k + 10 * e) :=
    fun j => by rw [(hsucc.post.credits j).2]; exact trialCredits_le h.matched hE' j
  have hpsum : ∑ j, evalReg r₂ (out.pReg j) ≤ 1 / 4 := by
    have := Finance.credits_total_le hcred
    have := Finance.credits_bound_lt h.hyp
    linarith
  have hmne : out.marks.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro he
    have h1 := hsucc.succeeds
    rw [he, Finset.sdiff_empty] at h1
    have := Section3.Z_val_pos n inp.tIds inp.G
    linarith
  have hu₂ : evalReg r₂ R.uR = t * (1 / (256 * (k : ℝ) ^ 3)) := (hR.u.mono hp₂).2
  have hhb := Finance.h_bounds h.hyp
  have hTS := cStC_toStageState inp ctx c out.M
  refine ProgSpec.bind_sub (payTheSlacksChartM_spec hk buyer inp.r (cStC inp ctx c out.M)
      hstOK.bank_valid (fun j => hphys.bundleChart_valid _ j)
      (fun j j' hj => hphys.disjoint_bundleCharts _ hj)
      (fun j => hphys.disjoint_bundleChart_bankChart _ j)
      (fun i => by rw [cStC_bank, hbankval]; exact hF i) hsucc.isOpen
      (fun j => (hsucc.post.credits j).1) hsucc.credits_nonneg
      hpsum (by rw [hTS]; exact hsucc.supports) (hR.u.mono hp₂).1
      (by rw [hu₂]; exact threshold_ge hk htlow)
      (by rw [hu₂, ← hu, hug]; exact hhb.2) out.marks hsucc.marks_subset hmne
      (fun e' he' => by
        have := hsucc.marks_slack e' he'
        rw [hTS, evalReg_of_isPrefix hp₂ hR.u.1]
        exact this)
      n inp.tIds hsucc.succeeds) le_rfl
    (by
      have := payOps_mono k
        (show (cStC inp ctx c out.M).bank.length ≤ (k + 1) * (m + 1) from hlen)
      unfold exchOps; omega) fun pr r₃ hp₃ hpay =>
      ProgSpec.pure_le ⟨r₂, out.marks, out.pReg, cLay inp ctx c, out.M, hp₁₂, hp₃, rfl,
        hsucc.isOpen, hsucc.marks_subset, hmne, hpay⟩

end Exchange

/-! ## The tests (lines 662–698) -/

/-- `N^{-e}` as a rational. -/
def NQ (k e : ℕ) : ℚ := 1 / (1000 * (k : ℚ)) ^ e

theorem NQ_cast (k e : ℕ) : ((NQ k e : ℚ) : ℝ) = Finance.NinvPow k e := by
  rw [Finance.NinvPow_def, NQ, Finance.N_slots]
  push_cast
  rw [one_div, inv_pow]

/-- **The crop tests.** The one-crop test on `x = v(A)/v(B ∪ A)`, then the two-crop test of every
companion, then all crops: a null separation if some buyer is null on `B ∪ A`, and the exchange
otherwise. -/
def finTailM (buyer : Fin k → Fin n) (inp : FinIn n k) (ctx : FinCtx n k) :
    ProgM n (FinResult n k) := do
  let sBA ← sumRegsM ctx.bR (ctx.cR inp.a₀)
  let mx ← ratioM ctx.zeroR (ctx.cR inp.a₀) sBA
  let ext ← extremesM mx.1 mx.2
  match ext with
  | none => pure .fail
  | some (imin, imax) => do
    let n100 ← emitConst (NQ k 100)
    let d ← emitSub (mx.2 imax) (mx.2 imin)
    let big ← emitLe n100 d
    if big then oneCropPlanM buyer inp ctx mx.1 mx.2 imin
    else do
      let n20 ← emitConst (NQ k 20)
      let found ← Section3.firstSuccessM (fun ℓ => twoCropTestM ctx.zeroR n20 sBA (ctx.cR ℓ))
        ((List.finRange k).filter fun ℓ => ℓ ≠ inp.a₀)
      match found with
      | some (ℓ, (maskR, zR, some (izmin, izmax))) =>
        twoCropPlanM buyer inp ctx ℓ maskR zR mx.2 izmin izmax
      | some (_, (_, _, none)) => pure .fail
      | none =>
        if (List.finRange k).all mx.1 then exchangeM buyer inp ctx else allNullM inp ctx mx.1

/-- The operations of the tests and their plans on charts of length at most `m`. -/
def tailOps (k m : ℕ) : ℕ :=
  5 * k + 3 + k * (5 * k + 2) + 1 + (planOps k m + 3) + planOps k m + exchOps k m + (k + 3)

section Tail

variable {regs : List ℝ} {buyer : Fin k → Fin n} {inp : FinIn n k} {ctx : FinCtx n k}
  {u D : Fin k → ℝ} {t e sigma : ℝ} {m : ℕ}

theorem CtxOK.i₀_pos (h : CtxOK regs V buyer inp ctx u D t e sigma m) :
    0 < ctx.bv regs V buyer ctx.i₀ + ctx.cv regs V buyer inp.a₀ ctx.i₀ := by
  have := h.anchor.last_pos h.two_le h.hyp.t_pos h.hyp.b_nonneg
  have h0 := h.bv_nonneg ctx.i₀
  have hu := h.u_pos ctx.i₀
  have : 0 < ctx.cv regs V buyer inp.a₀ ctx.i₀ := (div_pos_iff_of_pos_right hu).mp this
  linarith

theorem finTailM_spec (h : CtxOK regs V buyer inp ctx u D t e sigma m) (hkn : k ≤ n)
    (ht_inj : Function.Injective inp.tIds) (ht_range : ∀ ℓ, 1 ≤ inp.tIds ℓ ∧ inp.tIds ℓ ≤ n)
    (hElem : Section3.IsElementary k inp.G) (htlow : Finance.NinvPow k 3056 ≤ t) :
    ProgSpec (finTailM buyer inp ctx) V regs (k * (k + 1)) (tailOps k m) fun res regs' =>
      TailPost regs regs' V buyer inp ctx.P res := by
  have hk := h.two_le
  unfold finTailM
  refine ProgSpec.bind_sub (sumRegsM_spec (a := ctx.bv regs V buyer)
      (b := ctx.cv regs V buyer inp.a₀) h.b_reg (h.c_reg inp.a₀)) (Nat.zero_le _)
    (by unfold tailOps; omega) fun sBA r₁ hp₁ hsBA => ?_
  refine ProgSpec.bind_sub (ratioM_spec (h.zero.mono hp₁) (fun i => (h.c_reg inp.a₀ i).mono hp₁)
      hsBA) (Nat.zero_le _) (by unfold tailOps; omega) fun mx r₂ hp₂ ⟨hmask, hxlt, hx⟩ => ?_
  refine ProgSpec.bind_sub (extremesM_spec mx.1 hxlt) (Nat.zero_le _) (by unfold tailOps; omega)
    fun ext r₃ _ ⟨hr₃, hext⟩ => ?_
  subst hr₃
  have hp₂' := hp₁.trans hp₂
  have hxv : ∀ i, mx.1 i = true → evalReg r₃ (mx.2 i) = ctx.xa regs V buyer inp i :=
    fun i hi => (hx i hi).2
  have hi₀ : mx.1 ctx.i₀ = true := (hmask ctx.i₀).mpr h.i₀_pos
  match ext, hext with
  | none, hext =>
    have := hext ctx.i₀ ctx.i₀.2
    rw [hi₀] at this
    cases this
  | some (imin, imax), ⟨e1, e2, e3⟩ =>
    have hext' : ∀ i, mx.1 i = true → ctx.xa regs V buyer inp imin ≤ ctx.xa regs V buyer inp i ∧
        ctx.xa regs V buyer inp i ≤ ctx.xa regs V buyer inp imax := fun i hi => by
      have := e3 i i.2 hi
      simp only [hxv i hi, hxv imin e1, hxv imax e2] at this
      exact this
    dsimp only
    refine ProgSpec.bind_sub (emitConst_spec (NQ k 100)) (Nat.zero_le _) (by unfold tailOps; omega)
      fun n100 r₄ hp₄ hn100 => ?_
    refine ProgSpec.bind_sub (emitSub_spec (lt_length_of_isPrefix hp₄ (hxlt imax))
        (lt_length_of_isPrefix hp₄ (hxlt imin))) (Nat.zero_le _) (by unfold tailOps; omega)
      fun d r₅ hp₅ hd => ?_
    refine ProgSpec.bind_sub (emitLe_spec (lt_length_of_isPrefix hp₅ hn100.1) hd.1)
      (Nat.zero_le _) (by unfold tailOps; omega) fun big r₆ _ ⟨hr₆, hbig, hbig'⟩ => ?_
    subst hr₆
    have hdv : evalReg r₆ d = ctx.xa regs V buyer inp imax - ctx.xa regs V buyer inp imin := by
      rw [hd.2, evalReg_of_isPrefix hp₄ (hxlt imax), evalReg_of_isPrefix hp₄ (hxlt imin),
        hxv imax e2, hxv imin e1]
    have hnv : evalReg r₆ n100 = Finance.NinvPow k 100 := by
      rw [evalReg_of_isPrefix hp₅ hn100.1, hn100.2, NQ_cast]
    have hp := hp₂'.trans (hp₄.trans hp₅)
    have eb := h.bv_eq hp
    have ec := h.cv_eq hp
    have ex := h.xa_eq hp
    refine ProgSpec.ite' (fun hb => ?_) (fun hb => ?_)
    · -- one crop
      have hrange : Finance.NinvPow k 100 ≤
          ctx.xa regs V buyer inp imax - ctx.xa regs V buyer inp imin := by
        rw [← hnv, ← hdv]; exact hbig.mp hb
      refine (oneCropPlanM_spec (h.mono hp) (by rw [eb, ec]; exact hmask)
        (fun i hi => by rw [ex]; exact (hx i hi).mono (hp₄.trans hp₅)) e1 e2
        (by rw [ex]; exact fun i hi => (hext' i hi).1) (by rw [ex]; exact hrange)).mono
        (Nat.zero_le _) (by unfold tailOps; omega) fun _ _ _ h' => h'.mono_left hp
    · -- the anchor's proportions are close
      have hlt : ctx.xa regs V buyer inp imax - ctx.xa regs V buyer inp imin <
          Finance.NinvPow k 100 := by
        rw [← hnv, ← hdv]; exact hbig'.mp (by simpa using hb)
      have hxr : ∀ i j, 0 < ctx.bv regs V buyer i + ctx.cv regs V buyer inp.a₀ i →
          0 < ctx.bv regs V buyer j + ctx.cv regs V buyer inp.a₀ j →
          ctx.xa regs V buyer inp i - ctx.xa regs V buyer inp j < Finance.NinvPow k 100 :=
        fun i j hi hj => by
          have a1 := hext' i ((hmask i).mpr hi)
          have a2 := hext' j ((hmask j).mpr hj)
          linarith
      refine ProgSpec.bind_sub (emitConst_spec (NQ k 20)) (Nat.zero_le _) (by unfold tailOps; omega)
        fun n20 r₇ hp₇ hn20 => ?_
      have hn20' : RegHolds r₇ n20 (Finance.NinvPow k 20) := ⟨hn20.1, by rw [hn20.2, NQ_cast]⟩
      have hp₇' := hp.trans hp₇
      have hlen : ((List.finRange k).filter fun ℓ => decide (ℓ ≠ inp.a₀)).length * (5 * k + 2) ≤
          k * (5 * k + 2) := Nat.mul_le_mul_right _
            ((List.length_filter_le _ _).trans (List.length_finRange).le)
      refine ProgSpec.bind_sub (Section3.firstSuccessM_spec (V := V)
          (fun ℓ out regs' => TwoTestPost (fun i => (ctx.bv regs V buyer i +
            ctx.cv regs V buyer inp.a₀ i) + ctx.cv regs V buyer ℓ i) (ctx.cv regs V buyer ℓ) out regs')
          (fun ℓ => ∃ i j, 0 < (ctx.bv regs V buyer i + ctx.cv regs V buyer inp.a₀ i) +
              ctx.cv regs V buyer ℓ i ∧
            0 < (ctx.bv regs V buyer j + ctx.cv regs V buyer inp.a₀ j) + ctx.cv regs V buyer ℓ j ∧
            Finance.NinvPow k 20 ≤ ctx.cv regs V buyer ℓ i / ((ctx.bv regs V buyer i +
              ctx.cv regs V buyer inp.a₀ i) + ctx.cv regs V buyer ℓ i) -
              ctx.cv regs V buyer ℓ j / ((ctx.bv regs V buyer j +
              ctx.cv regs V buyer inp.a₀ j) + ctx.cv regs V buyer ℓ j))
          (op := 5 * k + 2) _ r₇ fun ℓ _ regsCur hpC =>
            twoCropTestM_spec (h.zero.mono (hp₇'.trans hpC)) (hn20'.mono hpC)
              (fun i => (hsBA i).mono ((hp₂.trans (hp₄.trans (hp₅.trans hp₇))).trans hpC))
              (fun i => (h.c_reg ℓ i).mono (hp₇'.trans hpC)))
        (Nat.zero_le _) (by unfold tailOps; omega) fun found r₈ hp₈ ⟨hfound, hnone⟩ => ?_
      have hq := hp₇'.trans hp₈
      have eb8 := h.bv_eq hq
      have ec8 := h.cv_eq hq
      have ex8 := h.xa_eq hq
      have hxi₀ : ∀ i, 0 < ctx.bv regs V buyer i + ctx.cv regs V buyer inp.a₀ i →
          |ctx.xa regs V buyer inp i - ctx.xa regs V buyer inp ctx.i₀| ≤ Finance.NinvPow k 100 :=
        fun i hi => by
          have a1 := hext' i ((hmask i).mpr hi)
          have a2 := hext' ctx.i₀ hi₀
          rw [abs_le]; constructor <;> linarith
      match found with
      | some (ℓ, (maskR, zR, some (izmin, izmax))) =>
        obtain ⟨hmem, ⟨i, j, hi, hj, hij⟩, hm, hzlt, hzv, hzext, -⟩ := hfound ℓ _ rfl
        have hℓ : ℓ ≠ inp.a₀ := by simpa using (List.mem_filter.mp hmem).2
        obtain ⟨g1, g2, g3⟩ := hzext izmin izmax rfl
        have hzr' : ∀ i, maskR i = true → RegHolds r₈ (zR i)
            (Finance.zR (ctx.bv regs V buyer) (ctx.cv regs V buyer inp.a₀)
              (ctx.cv regs V buyer ℓ) i) := fun i hi' => hzv i hi'
        have hrange : Finance.NinvPow k 20 ≤
            Finance.zR (ctx.bv regs V buyer) (ctx.cv regs V buyer inp.a₀) (ctx.cv regs V buyer ℓ)
              izmax -
            Finance.zR (ctx.bv regs V buyer) (ctx.cv regs V buyer inp.a₀) (ctx.cv regs V buyer ℓ)
              izmin := by
          have a1 := (g3 i ((hm i).mpr hi)).2
          have a2 := (g3 j ((hm j).mpr hj)).1
          simp only [Finance.zR] at a1 a2 ⊢
          linarith
        refine (twoCropPlanM_spec (h.mono hq) hℓ (by rw [eb8, ec8, ex8]; exact hxi₀)
          (by rw [ex8]; exact (hx ctx.i₀ hi₀).mono ((hp₄.trans hp₅).trans hp₇ |>.trans hp₈))
          (by rw [eb8, ec8]; exact fun i => hm i)
          (by rw [eb8, ec8]; exact hzr') g1 g2
          (by rw [eb8, ec8]; exact fun i hi' => g3 i hi')
          (by rw [eb8, ec8]; exact hrange)).mono (Nat.zero_le _) (by unfold tailOps; omega)
          fun _ _ _ h' => h'.mono_left hq
      | some (ℓ, (maskR, zR, none)) =>
        obtain ⟨-, ⟨i, -, hi, -, -⟩, hm, -, -, -, hnone'⟩ := hfound ℓ _ rfl
        have := hnone' rfl i
        rw [(hm i).mpr hi] at this
        cases this
      | none =>
        have hzr : ∀ ℓ, ℓ ≠ inp.a₀ → ∀ i j,
            0 < ctx.bv regs V buyer i + ctx.cv regs V buyer inp.a₀ i + ctx.cv regs V buyer ℓ i →
            0 < ctx.bv regs V buyer j + ctx.cv regs V buyer inp.a₀ j + ctx.cv regs V buyer ℓ j →
            Finance.zR (ctx.bv regs V buyer) (ctx.cv regs V buyer inp.a₀)
                (ctx.cv regs V buyer ℓ) i -
              Finance.zR (ctx.bv regs V buyer) (ctx.cv regs V buyer inp.a₀)
                (ctx.cv regs V buyer ℓ) j < Finance.NinvPow k 20 := by
          intro ℓ hℓ i j hi hj
          by_contra hc
          exact hnone rfl ℓ (List.mem_filter.mpr ⟨List.mem_finRange ℓ, by simpa using hℓ⟩)
            ⟨i, j, hi, hj, by simp only [Finance.zR] at hc; linarith⟩
        dsimp only
        refine ProgSpec.ite' (fun hall => ?_) (fun hall => ?_)
        · have hall' : ∀ i, 0 < ctx.bv regs V buyer i + ctx.cv regs V buyer inp.a₀ i := fun i =>
            (hmask i).mp (by simpa using List.all_eq_true.mp hall i (List.mem_finRange i))
          refine (exchangeM_spec (h.mono hq) (by rw [eb8, ec8, ex8]; exact hxr)
            (by rw [eb8, ec8]; exact hzr) (by rw [eb8, ec8]; exact hall') hkn ht_inj ht_range hElem
            htlow).mono (by omega) (by unfold tailOps; omega) fun _ _ _ h' => h'.mono_left hq
        · have hnot : ∃ i, mx.1 i = false := by
            by_contra hc
            push Not at hc
            exact hall (List.all_eq_true.mpr fun i _ => by simpa using hc i)
          refine (allNullM_spec (h.mono hq) (by rw [eb8, ec8, ex8]; exact hxr)
            (by rw [eb8, ec8]; exact hzr) (by rw [eb8, ec8]; exact hmask) hnot).mono
            (Nat.zero_le _) (by unfold tailOps; omega) fun _ _ _ h' => h'.mono_left hq
  
end Tail

/-! ## Preparing the exchange (lines 648–661) -/

/-- Charts are compared by their register indices, which costs no operation. -/
instance instDecEqRecordedSegFin : DecidableEq (RecordedSeg n) := fun a b =>
  decidable_of_iff (a.seg = b.seg ∧ a.valReg = b.valReg) (by cases a; cases b; simp)

/-- The first parent of a witness piece: the template, or the parent of the payment or backup
prefix that the piece is. -/
def classify (P : Phys n k) : PieceSrc n → Option (WLoc k)
  | .tmpl lo hi => some (.tmpl lo hi)
  | .spare _ _ => none
  | .chart C =>
    match (List.finRange k).find? (fun j => decide (C = P.sub (.pc j))) with
    | some j => some (.pay j)
    | none =>
      match (List.finRange k).find? (fun j => decide (C = P.sub (.bc j))) with
      | some j => some (.bk j)
      | none => none

/-- The witness shapes of Section 4.3: the second piece is a spare interval, and the first one is
a template interval or a payment or backup prefix. -/
def WShape (P : Phys n k) (w : WitRec n) : Prop :=
  (∃ lo hi, w.p₂ = .spare lo hi) ∧
    ((∃ lo hi, w.p₁ = .tmpl lo hi) ∨ ∃ j, w.p₁ = .chart (P.sub (.pc j)) ∨
      w.p₁ = .chart (P.sub (.bc j)))

theorem classify_some {P : Phys n k} {p : PieceSrc n} {loc : WLoc k}
    (h : classify P p = some loc) :
    (∃ lo hi, loc = .tmpl lo hi ∧ p = .tmpl lo hi) ∨
      (∃ j, loc = .pay j ∧ p = .chart (P.sub (.pc j))) ∨
      (∃ j, loc = .bk j ∧ p = .chart (P.sub (.bc j))) := by
  cases p with
  | tmpl lo hi => cases h; exact Or.inl ⟨lo, hi, rfl, rfl⟩
  | spare lo hi => cases h
  | chart C =>
    simp only [classify] at h
    split at h
    · rename_i j hj
      cases h
      have := List.find?_some hj
      simp only [decide_eq_true_eq] at this
      exact Or.inr (Or.inl ⟨j, rfl, by rw [this]⟩)
    · split at h
      · rename_i j hj
        cases h
        have := List.find?_some hj
        simp only [decide_eq_true_eq] at this
        exact Or.inr (Or.inr ⟨j, rfl, by rw [this]⟩)
      · cases h

theorem classify_isSome {P : Phys n k} {w : WitRec n} (h : WShape P w) :
    ∃ loc, classify P w.p₁ = some loc := by
  rcases h.2 with ⟨lo, hi, e⟩ | ⟨j, e | e⟩ <;> rw [e]
  · exact ⟨_, rfl⟩
  · simp only [classify]
    split
    · exact ⟨_, rfl⟩
    · rename_i hn
      rw [List.find?_eq_none] at hn
      exact absurd (by simp) (hn j (List.mem_finRange j))
  · simp only [classify]
    split
    · exact ⟨_, rfl⟩
    · split
      · exact ⟨_, rfl⟩
      · rename_i _ hn
        rw [List.find?_eq_none] at hn
        exact absurd (by simp) (hn j (List.mem_finRange j))

/-- The refined physical state: the crops of the withdrawal layer, and the isolated witness
pieces in the template (if it holds one) and in the spare. -/
def refineP (P : Phys n k) (cuts : Fin k → Chart n × Chart n)
    (isoT : Option (Chart n × Chart n × Chart n)) (isoS : Chart n × Chart n × Chart n) :
    Phys n k where
  bank := P.bank
  stat := P.stat
  pre := fun p => match p with
    | .wd _ => []
    | .ct => (isoT.map (·.1)).getD (P.pre .ct)
    | .cs => isoS.1
    | p => P.pre p
  sub := fun p => match p with
    | .wd ℓ => (cuts ℓ).1
    | .ct => (isoT.map (·.2.1)).getD (P.sub .ct)
    | .cs => isoS.2.1
    | p => P.sub p
  post := fun p => match p with
    | .wd ℓ => (cuts ℓ).2
    | .ct => (isoT.map (·.2.2)).getD (P.post .ct)
    | .cs => isoS.2.2
    | p => P.post p

section Refine

variable {regs regs' : List ℝ} {B : Finset (Fin n)} {P : Phys n k}

/-- The parts of a parent that is not refined, on a longer register file. -/
theorem PhysValid.same_parts (h : PhysValid regs V B P) (hp : regs <+: regs') (p : PId k) :
    ChartValid regs' V B (P.pre p) ∧ ChartValid regs' V B (P.sub p) ∧
      ChartValid regs' V B (P.post p) ∧ P.parSet regs' p = P.parSet regs p ∧
      Disjoint (chartSet regs' (P.pre p)) (chartSet regs' (P.sub p)) ∧
      Disjoint (chartSet regs' (P.pre p)) (chartSet regs' (P.post p)) ∧
      Disjoint (chartSet regs' (P.sub p)) (chartSet regs' (P.post p)) := by
  have e1 := (h.pre_valid p).chartSet_of_isPrefix hp
  have e2 := (h.sub_valid p).chartSet_of_isPrefix hp
  have e3 := (h.post_valid p).chartSet_of_isPrefix hp
  have d1 := h.atom_disj (.pr p) (.sb p) (by simp)
  have d2 := h.atom_disj (.pr p) (.po p) (by simp)
  have d3 := h.atom_disj (.sb p) (.po p) (by simp)
  simp only [Phys.atomSet_pr, Phys.atomSet_sb, Phys.atomSet_po] at d1 d2 d3
  refine ⟨(h.pre_valid p).of_isPrefix hp, (h.sub_valid p).of_isPrefix hp,
    (h.post_valid p).of_isPrefix hp, by unfold Phys.parSet; rw [e1, e2, e3], ?_, ?_, ?_⟩ <;>
    simp only [e1, e2, e3] <;> assumption

/-- Three parts of a parent from an isolation. -/
theorem iso_parts {C : Chart n} {lo hi : ChartPos} {t : Chart n × Chart n × Chart n}
    (hI : IsoOK regs V B C lo hi t regs') :
    ChartValid regs' V B t.1 ∧ ChartValid regs' V B t.2.1 ∧ ChartValid regs' V B t.2.2 ∧
      chartSet regs' t.1 ∪ chartSet regs' t.2.1 ∪ chartSet regs' t.2.2 = chartSet regs C ∧
      Disjoint (chartSet regs' t.1) (chartSet regs' t.2.1) ∧
      Disjoint (chartSet regs' t.1) (chartSet regs' t.2.2) ∧
      Disjoint (chartSet regs' t.2.1) (chartSet regs' t.2.2) :=
  ⟨hI.pre_valid, hI.sub_valid, hI.post_valid, hI.union_eq, hI.pre_sub, hI.pre_post, hI.sub_post⟩

/-- **The refined state is valid**, and every parent keeps its cake. -/
theorem refineP_valid (h : PhysValid regs V B P) (hp : regs <+: regs')
    (hwd : ∀ ℓ, P.sub (.wd ℓ) = [] ∧ P.post (.wd ℓ) = [])
    (hct : P.sub .ct = [] ∧ P.post .ct = []) (hcs : P.sub .cs = [] ∧ P.post .cs = [])
    {cuts : Fin k → Chart n × Chart n} {b : Fin n} {tv : ℝ}
    (hcuts : ∀ ℓ, CropOK regs V B (P.pre (.wd ℓ)) b tv (cuts ℓ) regs')
    {isoT : Option (Chart n × Chart n × Chart n)}
    (hisoT : ∀ t, isoT = some t → ∃ lo hi, IsoOK regs V B (P.pre .ct) lo hi t regs')
    {isoS : Chart n × Chart n × Chart n} {lo₂ hi₂ : ChartPos}
    (hisoS : IsoOK regs V B (P.pre .cs) lo₂ hi₂ isoS regs') :
    PhysValid regs' V B (refineP P cuts isoT isoS) ∧
      ∀ p, (refineP P cuts isoT isoS).parSet regs' p = P.parSet regs p := by
  have hpar : ∀ p, (refineP P cuts isoT isoS).parSet regs' p = P.parSet regs p ∧
      ChartValid regs' V B ((refineP P cuts isoT isoS).pre p) ∧
      ChartValid regs' V B ((refineP P cuts isoT isoS).sub p) ∧
      ChartValid regs' V B ((refineP P cuts isoT isoS).post p) ∧
      Disjoint (chartSet regs' ((refineP P cuts isoT isoS).pre p))
        (chartSet regs' ((refineP P cuts isoT isoS).sub p)) ∧
      Disjoint (chartSet regs' ((refineP P cuts isoT isoS).pre p))
        (chartSet regs' ((refineP P cuts isoT isoS).post p)) ∧
      Disjoint (chartSet regs' ((refineP P cuts isoT isoS).sub p))
        (chartSet regs' ((refineP P cuts isoT isoS).post p)) := by
    intro p
    cases p with
    | wd ℓ =>
      obtain ⟨c1, c2, c3, c4, c5, -, -⟩ := hcuts ℓ
      refine ⟨?_, ChartValid.nil, c1, c2, by simp [refineP, chartSet_nil],
        by simp [refineP, chartSet_nil], c3⟩
      simp only [Phys.parSet, refineP, chartSet_nil, Set.empty_union, (hwd ℓ).1, (hwd ℓ).2,
        Set.union_empty]
      exact c4
    | ct =>
      rcases hiso : isoT with _ | t
      · obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := h.same_parts hp .ct
        simp only [refineP, Option.map_none, Option.getD_none]
        exact ⟨a4, a1, a2, a3, a5, a6, a7⟩
      · obtain ⟨lo, hi, hI⟩ := hisoT t hiso
        obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := iso_parts hI
        simp only [refineP, Option.map_some, Option.getD_some]
        refine ⟨?_, a1, a2, a3, a5, a6, a7⟩
        simp only [Phys.parSet, hct.1, hct.2, chartSet_nil, Set.union_empty]
        exact a4
    | cs =>
      obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := iso_parts hisoS
      refine ⟨?_, a1, a2, a3, a5, a6, a7⟩
      simp only [Phys.parSet, refineP, hcs.1, hcs.2, chartSet_nil, Set.union_empty]
      exact a4
    | pc j =>
      obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := h.same_parts hp (.pc j)
      exact ⟨a4, a1, a2, a3, a5, a6, a7⟩
    | bc j =>
      obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := h.same_parts hp (.bc j)
      exact ⟨a4, a1, a2, a3, a5, a6, a7⟩
    | fa ℓ =>
      obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := h.same_parts hp (.fa ℓ)
      exact ⟨a4, a1, a2, a3, a5, a6, a7⟩
    | fb ℓ =>
      obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := h.same_parts hp (.fb ℓ)
      exact ⟨a4, a1, a2, a3, a5, a6, a7⟩
  exact ⟨h.refine hp rfl rfl (fun p => (hpar p).2.1) (fun p => (hpar p).2.2.1)
    (fun p => (hpar p).2.2.2.1) (fun p => (hpar p).1) (fun p => (hpar p).2.2.2.2),
    fun p => (hpar p).1⟩

/-- **The refined state comes from the entry state.** The crops cut every withdrawal parent once,
and the isolations cut the template and the spare twice each, so the parts gain at most `k + 4`
segments. -/
theorem refLink_mk (h : PhysValid regs V B P) (hp : regs <+: regs')
    (hwd : ∀ ℓ, P.sub (.wd ℓ) = [] ∧ P.post (.wd ℓ) = [])
    (hct : P.sub .ct = [] ∧ P.post .ct = []) (hcs : P.sub .cs = [] ∧ P.post .cs = [])
    {cuts : Fin k → Chart n × Chart n} {b : Fin n} {tv : ℝ}
    (hcuts : ∀ ℓ, CropOK regs V B (P.pre (.wd ℓ)) b tv (cuts ℓ) regs')
    {isoT : Option (Chart n × Chart n × Chart n)}
    (hisoT : ∀ t, isoT = some t → ∃ lo hi, IsoOK regs V B (P.pre .ct) lo hi t regs')
    {isoS : Chart n × Chart n × Chart n} {lo₂ hi₂ : ChartPos}
    (hisoS : IsoOK regs V B (P.pre .cs) lo₂ hi₂ isoS regs') :
    RefLink regs regs' P (refineP P cuts isoT isoS) := by
  refine ⟨rfl, rfl, (refineP_valid h hp hwd hct hcs hcuts hisoT hisoS).2, ?_⟩
  have hwdl : ∑ ℓ, (refineP P cuts isoT isoS).parLen (.wd ℓ) ≤ ∑ ℓ, P.parLen (.wd ℓ) + k := by
    have hl : ∀ ℓ, (refineP P cuts isoT isoS).parLen (.wd ℓ) ≤ P.parLen (.wd ℓ) + 1 := fun ℓ => by
      have := (hcuts ℓ).length_le
      simp only [Phys.parLen, refineP, (hwd ℓ).1, (hwd ℓ).2, List.length_nil]
      omega
    calc ∑ ℓ, (refineP P cuts isoT isoS).parLen (.wd ℓ) ≤ ∑ ℓ, (P.parLen (.wd ℓ) + 1) :=
          Finset.sum_le_sum fun ℓ _ => hl ℓ
      _ = ∑ ℓ, P.parLen (.wd ℓ) + k := by simp [Finset.sum_add_distrib]
  have hctl : (refineP P cuts isoT isoS).parLen .ct ≤ P.parLen .ct + 2 := by
    rcases hiso : isoT with _ | t
    · simp only [Phys.parLen, refineP, Option.map_none, Option.getD_none]
      omega
    · obtain ⟨lo, hi, hI⟩ := hisoT t hiso
      have := hI.length_le
      simp only [Phys.parLen, refineP, Option.map_some, Option.getD_some, hct.1, hct.2,
        List.length_nil]
      omega
  have hcsl : (refineP P cuts isoT isoS).parLen .cs ≤ P.parLen .cs + 2 := by
    have := hisoS.length_le
    simp only [Phys.parLen, refineP, hcs.1, hcs.2, List.length_nil]
    omega
  have e1 : ∀ j, (refineP P cuts isoT isoS).parLen (.pc j) = P.parLen (.pc j) := fun _ => rfl
  have e2 : ∀ j, (refineP P cuts isoT isoS).parLen (.bc j) = P.parLen (.bc j) := fun _ => rfl
  have e3 : ∀ ℓ, (refineP P cuts isoT isoS).parLen (.fa ℓ) = P.parLen (.fa ℓ) := fun _ => rfl
  have e4 : ∀ ℓ, (refineP P cuts isoT isoS).parLen (.fb ℓ) = P.parLen (.fb ℓ) := fun _ => rfl
  unfold Phys.partSegs
  rw [sum_PId, sum_PId]
  simp only [e1, e2, e3, e4]
  show P.bank.length + _ ≤ _
  omega

end Refine

section Refine2

variable {regs regs' : List ℝ} {B : Finset (Fin n)} {P P' : Phys n k}

/-- Refining parents that a layout holds whole keeps the value of every label. -/
theorem val_bundle_refine (h : PhysValid regs V B P) (h' : PhysValid regs' V B P')
    (hp : regs <+: regs') (hstat : P'.stat = P.stat) (L : Lay k)
    (hpar : ∀ p, (P'.pre p = P.pre p ∧ P'.sub p = P.sub p ∧ P'.post p = P.post p) ∨
      (L.sh p = some (L.ph p) ∧ P'.parSet regs' p = P.parSet regs p))
    (v : CakeValuation) (x : Fin k) :
    v.val (evalBundle regs' (P'.bundle L x)) = v.val (evalBundle regs (P.bundle L x)) := by
  rw [Phys.val_bundle' h', Phys.val_bundle' h]
  congr 1
  · rw [hstat, (h.stat_valid x).chartSet_of_isPrefix hp]
  · refine Finset.sum_congr rfl fun p _ => ?_
    rcases hpar p with ⟨e1, e2, e3⟩ | ⟨hsh, hps⟩
    · unfold Phys.contrib Phys.sv
      rw [e1, e2, e3, (h.pre_valid p).chartSet_of_isPrefix hp,
        (h.sub_valid p).chartSet_of_isPrefix hp, (h.post_valid p).chartSet_of_isPrefix hp]
    · rw [Phys.contrib_whole rfl hsh, Phys.contrib_whole rfl hsh, h'.pv_eq, h.pv_eq, hps]

end Refine2

/-- `K = N^{600}` as a rational. -/
def KQ (k : ℕ) : ℚ := (1000 * (k : ℚ)) ^ 600

theorem KQ_cast (k : ℕ) : ((KQ k : ℚ) : ℝ) = Finance.K_scale k := by
  rw [Finance.K_scale_def, KQ, Finance.N_slots]
  push_cast
  rfl

/-- The paid table, with payment `j` switched to its backup when `sw = some j` (lines 659–661). -/
def switchedTableM (inp : FinIn n k) (res : CapOk n k) :
    Option (Fin k) → ProgM n (Fin k → Fin k → Reg)
  | some j => backupSwitchM inp.TBaseR inp.payN res.bN j
  | none => pure inp.paidR

/-- Isolate the first witness piece in the template, if it is a template piece. -/
def isoTM (inp : FinIn n k) (B : Finset (Fin n)) :
    WLoc k → ProgM n (Option (Chart n × Chart n × Chart n))
  | .tmpl lo hi => some <$> isolateM (inp.P₀.pre .ct) B lo hi
  | _ => pure none

/-- **Preparing the exchange** (lines 648–661): the anchor and its last marker, the companions, the
selected witness of the last marker with the backup switch that keeps its parent whole, the
isolated witness pieces, and the values of the crops. -/
def finHeadM (buyer : Fin k → Fin n) (inp : FinIn n k) (res : CapOk n k) :
    ProgM n (Option (FinCtx n k)) := do
  let zeroR ← emitConst 0
  let KR ← emitConst (KQ k)
  let bR ← tabulateM k fun i => totalChartValM inp.P₀.bank (buyer i)
  let best ← anchorMarksM (inp.P₀.pre (.wd inp.a₀)) buyer inp.tR KR bR inp.uR res.D
  match best with
  | none => pure none
  | some (bp, i₀) => do
    let sA ← splitChartAtPosM (inp.P₀.pre (.wd inp.a₀)) (grpSet buyer) bp
    let tA ← totalChartValM sA.1 (buyer i₀)
    let cuts ← cropsM (fun ℓ => inp.P₀.pre (.wd ℓ)) (grpSet buyer) inp.a₀ (buyer i₀) tA sA
    let ds ← CurrencyProg.discRegsM zeroR (inp.W i₀ ++ [res.newWit i₀])
    let f ← CurrencyProg.findFirstM (fun d => emitLe (res.D i₀) d.2) ds
    match f with
    | none => pure none
    | some d =>
      match classify inp.P₀ d.1.p₁, d.1.p₂ with
      | some loc, .spare lo₂ hi₂ => do
        let TR ← switchedTableM inp res loc.sw
        let isoS ← isolateM (inp.P₀.pre .cs) (grpSet buyer) lo₂ hi₂
        let isoT ← isoTM inp (grpSet buyer) loc
        let cR ← tabulateM k fun ℓ => tabulateM k fun i =>
          totalChartValM ((refineP inp.P₀ cuts isoT isoS).sub (.wd ℓ)) (buyer i)
        pure (some ⟨refineP inp.P₀ cuts isoT isoS, i₀, loc, zeroR, bR, cR, TR⟩)
      | _, _ => pure none

/-- **Financing a single exchange** (Section 4.4, lines 639–711). -/
def financeSingleExchangeM (buyer : Fin k ↪ Fin n) (inp : FinIn n k) (res : CapOk n k) :
    ProgM n (FinResult n k) := do
  let c ← finHeadM buyer inp res
  match c with
  | none => pure .fail
  | some ctx => finTailM buyer inp ctx

/-! ## The hypotheses of the financing step -/

/-- **The entry hypotheses** (lines 640–646 and Section 4.3). The currency state is the outcome of
`checkWitnessCapAndBackupM` (`CapOkPost`), whose registers hold the caps `D_i`, the backup prefixes
and their values. The entry physical state `P₀` has the payment prefixes `P_j` and backup prefixes
`B_j` as the `sub` parts of their parents, and every other parent in its `pre` part. The base table
holds the labels with every parent whole, in `U` units, and the paid table realizes the payments.
The parameters satisfy `0 < t ≤ N^{-1200}`, `t ≥ N^{-3056}`, `0 ≤ e ≤ t N^{-16}` and
`0 ≤ σ ≤ N^{-510}`, some row has `D_i > t b_i`, and the tested matching `M` has shortfall at most
`16 N D_i + σ b_i` before the backup switch. Every parent is near stock (row diameter `e b_i`), and
`F N^{-50} = N^{-51}` fits in every withdrawal parent. A witness of positive discrepancy has the
shapes of Section 4.3 (`WShape`), and every recorded witness differs by at most `D_i` in row `i`,
since the chosen pairs are read for everyone. -/
structure FinHyps (regs₀ regs : List ℝ) (V : Fin n → CakeValuation) (buyer : Fin k → Fin n)
    (inp : FinIn n k) (res : CapOk n k) (CT CS : Chart n) (y : Fin k → ℝ)
    (pay BC : Fin k → Chart n) (u : Fin k → ℝ) (t e sigma : ℝ) (m : ℕ) : Prop where
  two_le : 2 ≤ k
  kn : k ≤ n
  cap : CapOkPost regs₀ V (grpSet buyer) CT CS buyer inp.r u inp.W y pay BC res regs
  phys : PhysValid regs V (grpSet buyer) inp.P₀
  wd_shape : ∀ ℓ, inp.P₀.sub (.wd ℓ) = [] ∧ inp.P₀.post (.wd ℓ) = [] ∧ inp.P₀.pre (.wd ℓ) ≠ []
  ct_shape : inp.P₀.pre .ct = CT ∧ inp.P₀.sub .ct = [] ∧ inp.P₀.post .ct = []
  cs_shape : inp.P₀.pre .cs = CS ∧ inp.P₀.sub .cs = [] ∧ inp.P₀.post .cs = []
  pay_eq : ∀ j, inp.P₀.sub (.pc j) = pay j
  bk_eq : ∀ j, inp.P₀.sub (.bc j) = res.backup j
  lengths : inp.P₀.bank.length ≤ m ∧ ∀ p, (inp.P₀.pre p).length ≤ m ∧
    (inp.P₀.sub p).length ≤ m ∧ (inp.P₀.post p).length ≤ m
  wit_len : ∀ i, (inp.W i).length + 1 ≤ m
  t_reg : RegHolds regs inp.tR t
  u_reg : ∀ i, RegHolds regs (inp.uR i) (u i)
  u_pos : ∀ i, 0 < u i
  base_reg : ∀ i x, RegHolds regs (inp.TBaseR i x)
    ((V (buyer i)).val (evalBundle regs (inp.P₀.bundle (baseLay inp.labT inp.labS) x)) / u i)
  paid_reg : ∀ i x, RegHolds regs (inp.paidR i x)
    (Currency.payRow (fun x => evalReg regs (inp.TBaseR i x))
      (fun j => (V (buyer i)).val (chartSet regs (pay j)) / u i) x)
  payN_reg : ∀ i j, RegHolds regs (inp.payN i j)
    ((V (buyer i)).val (chartSet regs (pay j)) / u i)
  t_pos : 0 < t
  t_le : t ≤ Finance.NinvPow k 1200
  t_ge : Finance.NinvPow k 3056 ≤ t
  e_nonneg : 0 ≤ e
  e_le : e ≤ t * Finance.NinvPow k 16
  sigma_nonneg : 0 ≤ sigma
  sigma_le : sigma ≤ Finance.NinvPow k 510
  marked : ∃ i, t * ((V (buyer i)).val (chartSet regs inp.P₀.bank) / u i) < evalReg regs (res.D i)
  short : ∀ i j, (i, j) ∈ inp.G →
    evalReg regs (inp.paidR i j) - evalReg regs (inp.paidR i (inp.M i)) ≤
      16 * (Finance.N_slots k : ℝ) * evalReg regs (res.D i) +
        sigma * ((V (buyer i)).val (chartSet regs inp.P₀.bank) / u i)
  matched : ∀ i, (i, inp.M i) ∈ inp.G
  diam : ∀ i p q, |inp.P₀.pv regs (V (buyer i)) p - inp.P₀.pv regs (V (buyer i)) q| ≤
    e * (V (buyer i)).val (chartSet regs inp.P₀.bank)
  fit : ∀ ℓ i, Finance.NinvPow k 51 * u i ≤
    (V (buyer i)).val (chartSet regs (inp.P₀.pre (.wd ℓ)))
  wit_shape : ∀ i, ∀ w ∈ inp.W i ++ [res.newWit i], 0 < (w.toW regs).disc → WShape inp.P₀ w
  wit_all : ∀ i', ∀ w ∈ inp.W i' ++ [res.newWit i'], ∀ i,
    |(V (buyer i)).val (w.p₁.set regs CT CS) - (V (buyer i)).val (w.p₂.set regs CT CS)| ≤
      evalReg regs (res.D i) * u i
  tIds_inj : Function.Injective inp.tIds
  tIds_range : ∀ ℓ, 1 ≤ inp.tIds ℓ ∧ inp.tIds ℓ ≤ n
  elem : Section3.IsElementary k inp.G

section HypFacts

variable {regs₀ regs : List ℝ} {buyer : Fin k → Fin n} {inp : FinIn n k} {res : CapOk n k}
  {CT CS : Chart n} {y : Fin k → ℝ} {pay BC : Fin k → Chart n} {u : Fin k → ℝ} {t e sigma : ℝ}
  {m : ℕ}

theorem F_N50 (k : ℕ) :
    Currency.F_cap k * (Currency.N_slots k : ℝ)⁻¹ ^ 50 = Finance.NinvPow k 51 := by
  rw [Finance.NinvPow_def, Currency.F_cap, pow_succ' _ 50, one_div]
  rfl

/-- `K D_i u_i` fits in every withdrawal parent (line 652). -/
theorem FinHyps.fitK (h : FinHyps regs₀ regs V buyer inp res CT CS y pay BC u t e sigma m)
    (ℓ i : Fin k) :
    0 ≤ Finance.K_scale k * (evalReg regs (res.D i) * u i) ∧
      Finance.K_scale k * (evalReg regs (res.D i) * u i) ≤
        (V (buyer i)).val (chartSet regs (inp.P₀.pre (.wd ℓ))) := by
  have hk := h.two_le
  have hs := h.cap.scaled hk i
  rw [K_eq_fin, F_N50 k] at hs
  have hD : 0 ≤ evalReg regs (res.D i) := by
    rw [(h.cap.D_reg i).2]; exact Currency.discCap_nonneg _
  have hK := Finance.K_pos hk
  have hu := h.u_pos i
  refine ⟨by positivity, ?_⟩
  calc Finance.K_scale k * (evalReg regs (res.D i) * u i)
      = (Finance.K_scale k * evalReg regs (res.D i)) * u i := by ring
    _ ≤ Finance.NinvPow k 51 * u i := mul_le_mul_of_nonneg_right hs hu.le
    _ ≤ _ := h.fit ℓ i

end HypFacts


section CtxMk

variable {regs₀ regs regsC regsF : List ℝ} {B : Finset (Fin n)}

theorem CropOK.base {C : Chart n} {b : Fin n} {tv : ℝ} {out : Chart n × Chart n}
    (hC : ChartValid regs V B C) (hp : regs <+: regsC) (h : CropOK regsC V B C b tv out regsF) :
    CropOK regs V B C b tv out regsF := by
  refine ⟨h.left_valid, h.right_valid, h.disjoint, ?_, h.length_le, h.val_left⟩
  rw [h.union_eq, hC.chartSet_of_isPrefix hp]

theorem IsoOK.base {C : Chart n} {lo hi : ChartPos} {out : Chart n × Chart n × Chart n}
    (hC : ChartValid regs V B C) (hI : IntervalValid regs C lo hi) (hp : regs <+: regsC)
    (h : IsoOK regsC V B C lo hi out regsF) : IsoOK regs V B C lo hi out regsF := by
  refine ⟨h.pre_valid, h.sub_valid, h.post_valid, h.pre_sub, h.pre_post, h.sub_post, ?_, ?_,
    h.length_le⟩
  · rw [h.union_eq, hC.chartSet_of_isPrefix hp]
  · rw [h.sub_eq, CurrencyProg.intervalSet_of_isPrefix hC hI hp]

end CtxMk

section CtxMk2

variable {regs₀ regs regsF : List ℝ} {buyer : Fin k → Fin n} {inp : FinIn n k}
  {res : CapOk n k} {CT CS : Chart n} {y : Fin k → ℝ} {pay BC : Fin k → Chart n}
  {u : Fin k → ℝ} {t e sigma : ℝ} {m : ℕ}

theorem refineP_parts (P : Phys n k) (cuts : Fin k → Chart n × Chart n)
    (isoT : Option (Chart n × Chart n × Chart n)) (isoS : Chart n × Chart n × Chart n)
    {p : PId k} (hp : (∀ ℓ, p ≠ .wd ℓ) ∧ p ≠ .ct ∧ p ≠ .cs) :
    (refineP P cuts isoT isoS).pre p = P.pre p ∧ (refineP P cuts isoT isoS).sub p = P.sub p ∧
      (refineP P cuts isoT isoS).post p = P.post p := by
  obtain ⟨h1, h2, h3⟩ := hp
  cases p
  case wd ℓ => exact absurd rfl (h1 ℓ)
  case ct => exact absurd rfl h2
  case cs => exact absurd rfl h3
  all_goals exact ⟨rfl, rfl, rfl⟩

/-- **The context of the crop tests.** The facts gathered while preparing the exchange give
`CtxOK` on the refined state, with charts of length at most `m + 2`. -/
theorem ctxOK_mk (h : FinHyps regs₀ regs V buyer inp res CT CS y pay BC u t e sigma m)
    (hp : regs <+: regsF) {cuts : Fin k → Chart n × Chart n}
    {isoT : Option (Chart n × Chart n × Chart n)} {isoS : Chart n × Chart n × Chart n}
    {i₀ : Fin k} {loc : WLoc k} {w : WitRec n} {zeroR : Reg} {bR : Fin k → Reg}
    {cR : Fin k → Fin k → Reg} {TR : Fin k → Fin k → Reg}
    (hcuts : ∀ ℓ, CropOK regs V (grpSet buyer) (inp.P₀.pre (.wd ℓ)) (buyer i₀)
      (Finance.K_scale k * (evalReg regs (res.D i₀) * u i₀)) (cuts ℓ) regsF)
    (hisoT : ∀ t', isoT = some t' → ∃ lo hi, loc = .tmpl lo hi ∧
      IsoOK regs V (grpSet buyer) (inp.P₀.pre .ct) lo hi t' regsF)
    (hisoT' : ∀ lo hi, loc = .tmpl lo hi → ∃ t', isoT = some t')
    {lo₂ hi₂ : ChartPos} (hisoS : IsoOK regs V (grpSet buyer) (inp.P₀.pre .cs) lo₂ hi₂ isoS regsF)
    (hwmem : w ∈ inp.W i₀ ++ [res.newWit i₀])
    (hdisc : (w.toW regs).disc = evalReg regs (res.D i₀))
    (hloc : classify inp.P₀ w.p₁ = some loc) (hp₂s : w.p₂ = .spare lo₂ hi₂)
    (hmark : t * (V (buyer i₀)).val (chartSet regs inp.P₀.bank) <
      evalReg regs (res.D i₀) * u i₀)
    (hvalm : ∀ i, t * (V (buyer i)).val (chartSet regs inp.P₀.bank) <
      evalReg regs (res.D i) * u i →
      Finance.K_scale k * (evalReg regs (res.D i) * u i) ≤
        (V (buyer i)).val (chartSet regsF (cuts inp.a₀).1))
    (hz : RegHolds regsF zeroR 0)
    (hbR : ∀ i, RegHolds regsF (bR i) ((V (buyer i)).val (chartSet regs inp.P₀.bank)))
    (hcR : ∀ ℓ i, RegHolds regsF (cR ℓ i) ((V (buyer i)).val (chartSet regsF (cuts ℓ).1)))
    (hTR : ∀ i x, RegHolds regsF (TR i x) (Currency.payRow (fun x => evalReg regs (inp.TBaseR i x))
      (fun j => payVal inp.P₀ regs (V (buyer i)) loc.sw j / u i) x))
    (hTshort : ∀ i j, (i, j) ∈ inp.G →
      evalReg regsF (TR i j) - evalReg regsF (TR i (inp.M i)) ≤
        16 * (Finance.N_slots k : ℝ) * evalReg regs (res.D i) +
          sigma * ((V (buyer i)).val (chartSet regs inp.P₀.bank) / u i) +
          4 * evalReg regs (res.D i)) :
    CtxOK regsF V buyer inp ⟨refineP inp.P₀ cuts isoT isoS, i₀, loc, zeroR, bR, cR, TR⟩ u
      (fun i => evalReg regs (res.D i)) t e sigma (m + 2) := by
  have hk := h.two_le
  have hP := h.phys
  obtain ⟨hPV, hparS⟩ := refineP_valid hP hp (fun ℓ => ⟨(h.wd_shape ℓ).1, (h.wd_shape ℓ).2.1⟩)
    ⟨h.ct_shape.2.1, h.ct_shape.2.2⟩ ⟨h.cs_shape.2.1, h.cs_shape.2.2⟩ hcuts
    (fun t' ht' => let ⟨lo, hi, _, hI⟩ := hisoT t' ht'; ⟨lo, hi, hI⟩) hisoS
  set P := refineP inp.P₀ cuts isoT isoS with hPdef
  have hbank : chartSet regsF P.bank = chartSet regs inp.P₀.bank :=
    hP.bank_valid.chartSet_of_isPrefix hp
  have hbv : ∀ i, (FinCtx.bv regsF V buyer ⟨P, i₀, loc, zeroR, bR, cR, TR⟩ i) =
      (V (buyer i)).val (chartSet regs inp.P₀.bank) := fun i => by
    show (V (buyer i)).val (chartSet regsF P.bank) = _
    rw [hbank]
  have hcv : ∀ ℓ i, FinCtx.cv regsF V buyer ⟨P, i₀, loc, zeroR, bR, cR, TR⟩ ℓ i =
      (V (buyer i)).val (chartSet regsF (cuts ℓ).1) := fun _ _ => rfl
  have hDnn : ∀ i, 0 ≤ evalReg regs (res.D i) := fun i => by
    rw [(h.cap.D_reg i).2]; exact Currency.discCap_nonneg _
  have hwok := h.cap.wit_ok i₀ w hwmem
  -- the cake of the two witness pieces
  have hset1 : chartSet regsF (P.sub loc.pid) = w.p₁.set regs CT CS := by
    rcases classify_some hloc with ⟨lo, hi, rfl, hw1⟩ | ⟨j, rfl, hw1⟩ | ⟨j, rfl, hw1⟩
    · obtain ⟨t', ht'⟩ := hisoT' lo hi rfl
      obtain ⟨lo', hi', hl, hI⟩ := hisoT t' ht'
      cases hl
      have e : P.sub (WLoc.tmpl lo hi).pid = t'.2.1 := by
        simp [hPdef, refineP, WLoc.pid, ht']
      rw [e, hI.sub_eq, hw1, h.ct_shape.1]
      rfl
    · rw [hw1]
      show chartSet regsF (inp.P₀.sub (.pc j)) = chartSet regs (inp.P₀.sub (.pc j))
      exact (hP.sub_valid _).chartSet_of_isPrefix hp
    · rw [hw1]
      show chartSet regsF (inp.P₀.sub (.bc j)) = chartSet regs (inp.P₀.sub (.bc j))
      exact (hP.sub_valid _).chartSet_of_isPrefix hp
  have hset2 : chartSet regsF (P.sub .cs) = w.p₂.set regs CT CS := by
    show chartSet regsF isoS.2.1 = _
    rw [hisoS.sub_eq, hp₂s, h.cs_shape.1]
    rfl
  have hsv1 : ∀ v : CakeValuation, P.sv regsF v loc.pid = v.val (w.p₁.set regs CT CS) :=
    fun v => by unfold Phys.sv; rw [hset1]
  have hsv2 : ∀ v : CakeValuation, P.sv regsF v .cs = v.val (w.p₂.set regs CT CS) :=
    fun v => by unfold Phys.sv; rw [hset2]
  have hpv : ∀ (v : CakeValuation) p, P.pv regsF v p = inp.P₀.pv regs v p := fun v p => by
    rw [hPV.pv_eq, hP.pv_eq, hparS]
  have hpar : ∀ p, (P.pre p = inp.P₀.pre p ∧ P.sub p = inp.P₀.sub p ∧ P.post p = inp.P₀.post p) ∨
      ((swLay inp.labT inp.labS loc.sw).sh p = some ((swLay inp.labT inp.labS loc.sw).ph p) ∧
        P.parSet regsF p = inp.P₀.parSet regs p) := by
    intro p
    cases p
    case wd ℓ => exact Or.inr ⟨rfl, hparS _⟩
    case ct => exact Or.inr ⟨rfl, hparS _⟩
    case cs => exact Or.inr ⟨rfl, hparS _⟩
    all_goals exact Or.inl ⟨rfl, rfl, rfl⟩
  have hcuts0 : ∀ ℓ, (V (buyer i₀)).val (chartSet regsF (cuts ℓ).1) =
      Finance.K_scale k * (evalReg regs (res.D i₀) * u i₀) := fun ℓ => (hcuts ℓ).val_left
  refine ⟨hk, hPV, fun _ => rfl, ⟨?_, fun p => ?_⟩, hz, h.t_reg.mono hp,
    fun i => (h.u_reg i).mono hp, h.u_pos, fun i => by rw [hbv]; exact hbR i,
    fun ℓ i => by rw [hcv]; exact hcR ℓ i, fun i x => ⟨(hTR i x).1, ?_⟩, ?_, ?_,
    fun ℓ => by rw [hcv, hcv, hcuts0, hcuts0], fun i j hij => by rw [hbv]; exact hTshort i j hij,
    h.matched, fun i p q => by rw [hpv, hpv, hbv]; exact h.diam i p q,
    fun i => by rw [hsv1, hsv2]; exact h.wit_all i₀ w hwmem i, ?_, ?_⟩
  · show inp.P₀.bank.length ≤ m + 2
    have := h.lengths.1; omega
  · have hl := h.lengths.2 p
    cases p
    case wd ℓ =>
      have := (hcuts ℓ).length_le
      have := (h.lengths.2 (.wd ℓ)).1
      exact ⟨by simp [hPdef, refineP], by simp only [hPdef, refineP]; omega,
        by simp only [hPdef, refineP]; omega⟩
    case ct =>
      rcases hiso : isoT with _ | t'
      · simp only [hPdef, refineP, hiso, Option.map_none, Option.getD_none]
        exact ⟨by omega, by omega, by omega⟩
      · obtain ⟨lo, hi, -, hI⟩ := hisoT t' hiso
        have := hI.length_le
        simp only [hPdef, refineP, hiso, Option.map_some, Option.getD_some]
        exact ⟨by omega, by omega, by omega⟩
    case cs =>
      have := hisoS.length_le
      have := (h.lengths.2 .cs).1
      exact ⟨by simp only [hPdef, refineP]; omega, by simp only [hPdef, refineP]; omega,
        by simp only [hPdef, refineP]; omega⟩
    all_goals exact ⟨by simp only [hPdef, refineP]; omega, by simp only [hPdef, refineP]; omega,
      by simp only [hPdef, refineP]; omega⟩
  · -- the switched table holds the labels
    have e1 := val_bundle_refine hP hPV hp rfl (swLay inp.labT inp.labS loc.sw) hpar (V (buyer i)) x
    have e2 := val_swLay hP (V (buyer i)) inp.labT inp.labS loc.sw x
    show u i * evalReg regsF (TR i x) =
      (V (buyer i)).val (evalBundle regsF (P.bundle (swLay inp.labT inp.labS loc.sw) x))
    rw [e1, e2, (hTR i x).2]
    simp only [Currency.payRow, (h.base_reg i x).2]
    have := h.u_pos i
    field_simp
  · -- the hypotheses of Section 4.4
    refine ⟨hk, h.t_pos, h.t_le, h.e_nonneg, h.e_le, h.sigma_nonneg, h.sigma_le, fun i => ?_,
      hDnn, ?_, fun i => le_rfl, fun i hD hb => ?_⟩
    · rw [hbv]; exact div_nonneg ((V _).val_nonneg _) (h.u_pos i).le
    · simp only [hbv]; exact h.marked
    · simp only [hD, hb]; ring
  · -- the anchor
    refine ⟨?_, ?_, fun i hi => ?_, fun i => div_nonneg ((V _).val_nonneg _) (h.u_pos i).le⟩
    · simp only [hbv]
      have hu := h.u_pos i₀
      rw [mul_div_assoc', div_lt_iff₀ hu]
      exact hmark
    · simp only [hcv, hcuts0]
      have hu := h.u_pos i₀
      field_simp
    · simp only [hbv] at hi
      have hu := h.u_pos i
      rw [mul_div_assoc', div_lt_iff₀ hu] at hi
      have := hvalm i hi
      simp only [hcv]
      rw [le_div_iff₀ hu]
      linarith
  · -- the reference row
    rw [hsv1, hsv2]
    exact hwok.ref_eq.symm
  · -- the last marker's witness
    show |P.sv regsF (V (buyer i₀)) loc.pid - P.sv regsF (V (buyer i₀)) .cs| =
      evalReg regs (res.D i₀) * u i₀
    rw [hsv1, hsv2]
    have hd := hdisc
    simp only [WitRec.toW, Currency.Witness.disc, hwok.v₁_reg.2, hwok.v₂_reg.2] at hd
    have hu := h.u_pos i₀
    rw [← hd, div_sub_div_same, abs_div, abs_of_pos hu, div_mul_cancel₀ _ hu.ne']

end CtxMk2

section HeadHelpers

variable {regs₀ regs regsC : List ℝ} {buyer : Fin k → Fin n} {inp : FinIn n k} {res : CapOk n k}
  {CT CS : Chart n} {y : Fin k → ℝ} {pay BC : Fin k → Chart n} {u : Fin k → ℝ} {t e sigma : ℝ}
  {m : ℕ}

theorem switchedTableM_spec (h : FinHyps regs₀ regs V buyer inp res CT CS y pay BC u t e sigma m)
    (hpC : regs <+: regsC) (sw : Option (Fin k)) :
    ProgSpec (switchedTableM inp res sw) V regsC 0 (k * (k * 2)) fun TR regs' =>
      (∀ i x, RegHolds regs' (TR i x) (Currency.payRow (fun x => evalReg regs (inp.TBaseR i x))
        (fun j => payVal inp.P₀ regs (V (buyer i)) sw j / u i) x)) ∧
      ∀ i j, (i, j) ∈ inp.G → evalReg regs' (TR i j) - evalReg regs' (TR i (inp.M i)) ≤
        16 * (Finance.N_slots k : ℝ) * evalReg regs (res.D i) +
          sigma * ((V (buyer i)).val (chartSet regs inp.P₀.bank) / u i) +
          4 * evalReg regs (res.D i) := by
  have hk := h.two_le
  have hpayV : ∀ i j, (V (buyer i)).val (chartSet regs (pay j)) / u i =
      inp.P₀.sv regs (V (buyer i)) (.pc j) / u i := fun i j => by
    rw [Phys.sv, h.pay_eq]
  have hDnn : ∀ i, 0 ≤ evalReg regs (res.D i) := fun i => by
    rw [(h.cap.D_reg i).2]; exact Currency.discCap_nonneg _
  cases sw with
  | none =>
    refine ProgSpec.pure_le ⟨fun i x => ?_, fun i j hij => ?_⟩
    · have := (h.paid_reg i x).mono hpC
      have e : (fun j => payVal inp.P₀ regs (V (buyer i)) none j / u i) =
          fun j => (V (buyer i)).val (chartSet regs (pay j)) / u i := by
        funext j; rw [hpayV]; simp [payVal]
      rw [e]; exact this
    · rw [evalReg_of_isPrefix hpC (h.paid_reg i j).1,
        evalReg_of_isPrefix hpC (h.paid_reg i (inp.M i)).1]
      have := h.short i j hij
      linarith [hDnn i]
  | some j₀ =>
    have hold : ∀ {r : Reg} {a : ℝ}, RegHolds regs r a → RegHolds regsC r a :=
      fun hr => hr.mono hpC
    refine (backupSwitchM_spec (base := fun i x => evalReg regs (inp.TBaseR i x))
      (payV := fun i j => (V (buyer i)).val (chartSet regs (pay j)) / u i)
      (bV := fun i j => (V (buyer i)).val (chartSet regs (res.backup j)) / u i)
      (fun i ℓ => hold ⟨(h.base_reg i ℓ).1, rfl⟩) (fun i ℓ => hold (h.payN_reg i ℓ))
      (fun i ℓ => hold (h.cap.bN_reg i ℓ)) j₀).weaken fun TR regs' _ hTR => ⟨fun i x => ?_, ?_⟩
    · have e : Function.update (fun j => (V (buyer i)).val (chartSet regs (pay j)) / u i) j₀
          ((V (buyer i)).val (chartSet regs (res.backup j₀)) / u i) =
          fun j => payVal inp.P₀ regs (V (buyer i)) (some j₀) j / u i := by
        funext j
        by_cases hj : j = j₀
        · subst hj; simp [payVal, Phys.sv, h.bk_eq]
        · rw [Function.update_of_ne hj, hpayV]
          simp [payVal, Ne.symm hj]
      rw [← e]; exact hTR i x
    · intro i j hij
      obtain ⟨-, hcmp, -⟩ := h.cap.backup_switch hk (fun i x => evalReg regs (inp.TBaseR i x)) i j₀
      have hc := abs_le.mp (hcmp j (inp.M i))
      rw [(hTR i j).2, (hTR i (inp.M i)).2]
      have hp1 := (h.paid_reg i j).2
      have hp2 := (h.paid_reg i (inp.M i)).2
      have hb : evalReg regs (res.bN i j₀) =
          (V (buyer i)).val (chartSet regs (res.backup j₀)) / u i := (h.cap.bN_reg i j₀).2
      simp only [hb] at hc
      have := h.short i j hij
      linarith [hc.2]

theorem isoTM_spec (h : FinHyps regs₀ regs V buyer inp res CT CS y pay BC u t e sigma m)
    (hpC : regs <+: regsC) {i₀ : Fin k} {w : WitRec n}
    (hwok : WitOK regs V (grpSet buyer) CT CS buyer inp.r u i₀ w) {loc : WLoc k}
    (hloc : classify inp.P₀ w.p₁ = some loc) :
    ProgSpec (isoTM inp (grpSet buyer) loc) V regsC (2 * (grpSet buyer).card)
      (4 * (grpSet buyer).card + 21) fun isoT regs' =>
      (∀ t', isoT = some t' → ∃ lo hi, loc = .tmpl lo hi ∧
        IsoOK regs V (grpSet buyer) (inp.P₀.pre .ct) lo hi t' regs') ∧
      (∀ lo hi, loc = .tmpl lo hi → ∃ t', isoT = some t') := by
  cases loc with
  | tmpl lo hi =>
    rcases classify_some hloc with ⟨lo', hi', hl, hw1⟩ | ⟨j, hl, _⟩ | ⟨j, hl, _⟩
    · cases hl
      have hCT : ChartValid regs V (grpSet buyer) (inp.P₀.pre .ct) := h.phys.pre_valid .ct
      have hI : IntervalValid regs (inp.P₀.pre .ct) lo hi := by
        have := hwok.p₁_valid
        rw [hw1] at this
        rw [h.ct_shape.1]; exact this
      exact ProgSpec.map (isolateM_spec (hCT.of_isPrefix hpC) (CurrencyProg.IntervalValid.mono hCT hI hpC))
        fun out regs' _ hout => ⟨fun t' ht' => ⟨lo, hi, rfl, by
          cases ht'; exact IsoOK.base hCT hI hpC hout⟩, fun _ _ _ => ⟨out, rfl⟩⟩
    · cases hl
    · cases hl
  | pay j => exact ProgSpec.pure_le ⟨(fun _ h' => by cases h'), fun _ _ h' => by cases h'⟩
  | bk j => exact ProgSpec.pure_le ⟨(fun _ h' => by cases h'), fun _ _ h' => by cases h'⟩

end HeadHelpers

/-- The query budget of the preparation. -/
def headQ (k : ℕ) : ℕ := k + k + k * (1 + k) + 2 * k + 2 * k

/-- The operation budget of the preparation on charts and witness lists of length at most `m`. -/
def headOps (k m : ℕ) : ℕ :=
  1 + 1 + k * (m + 1) + k * (6 * m + 15) + (2 * k + 10) + (m + 2) + k * (6 * m + 2 * k + 20) +
    3 * m + m * 1 + k * (k * 2) + (4 * k + 21) + (4 * k + 21) + k * (k * (m + 3))

section Head

variable {regs₀ regs : List ℝ} {buyer : Fin k → Fin n} {inp : FinIn n k} {res : CapOk n k}
  {CT CS : Chart n} {y : Fin k → ℝ} {pay BC : Fin k → Chart n} {u : Fin k → ℝ} {t e sigma : ℝ}
  {m : ℕ}

theorem finHeadM_spec (h : FinHyps regs₀ regs V buyer inp res CT CS y pay BC u t e sigma m) :
    ProgSpec (finHeadM buyer inp res) V regs (headQ k) (headOps k m) fun c regs' =>
      ∃ ctx, c = some ctx ∧
        CtxOK regs' V buyer inp ctx u (fun i => evalReg regs (res.D i)) t e sigma (m + 2) ∧
        RefLink regs regs' inp.P₀ ctx.P := by
  have hk := h.two_le
  have hBk := card_grpSet_le buyer
  have hbuy : ∀ i, buyer i ∈ grpSet buyer := mem_grpSet buyer
  have hP := h.phys
  have hlen := h.lengths
  have hCwlen : (inp.P₀.pre (.wd inp.a₀)).length ≤ m := (hlen.2 _).1
  have hA1 := Nat.mul_le_mul_left k
    (show 6 * (inp.P₀.pre (.wd inp.a₀)).length + 15 ≤ 6 * m + 15 by omega)
  have hC1 := Nat.mul_le_mul_left k
    (show 6 * m + 2 * (grpSet buyer).card + 20 ≤ 6 * m + 2 * k + 20 by omega)
  have hC2 := Nat.mul_le_mul_left k (show 1 + (grpSet buyer).card ≤ 1 + k by omega)
  unfold finHeadM
  refine ProgSpec.bind_sub (emitConst_spec 0) (Nat.zero_le _) (by unfold headOps; omega)
    fun zeroR r₁ hp₁ hz => ?_
  have hz' : RegHolds r₁ zeroR 0 := ⟨hz.1, by rw [hz.2]; simp⟩
  refine ProgSpec.bind_sub (emitConst_spec (KQ k)) (Nat.zero_le _) (by unfold headOps; omega)
    fun KR r₂ hp₂ hK => ?_
  have hK' : RegHolds r₂ KR (Finance.K_scale k) := ⟨hK.1, by rw [hK.2, KQ_cast]⟩
  have hp₂' := hp₁.trans hp₂
  refine ProgSpec.bind_sub (tabulateM_spec (op := m + 1)
      (fun i r regs' => RegHolds regs' r ((V (buyer i)).val (chartSet regs inp.P₀.bank)))
      (fun _ _ _ _ hp h' => h'.mono hp) fun i regsC hpC => ?_) (Nat.zero_le _)
      (by unfold headOps; omega) fun bR r₃ hp₃ hbR => ?_
  · refine ((totalChartValM_spec (hP.bank_valid.of_isPrefix (hp₂'.trans hpC)) (hbuy i)).mono le_rfl
      (by omega) fun _ _ _ h' => h').weaken fun out regs' _ ho => ⟨ho.1, ?_⟩
    rw [ho.2, hP.bank_valid.chartSet_of_isPrefix (hp₂'.trans hpC)]
  have hp₃' := hp₂'.trans hp₃
  -- the anchor marks
  have hCw := (hP.pre_valid (.wd inp.a₀)).of_isPrefix hp₃'
  have hDreg : ∀ i, RegHolds regs (res.D i) (evalReg regs (res.D i)) := fun i =>
    ⟨(h.cap.D_reg i).1, rfl⟩
  refine ProgSpec.bind_sub (anchorMarksM_spec (Kv := Finance.K_scale k) hCw (h.wd_shape inp.a₀).2.2
      hbuy (h.t_reg.mono hp₃') (hK'.mono hp₃) hbR (fun i => (h.u_reg i).mono hp₃')
      (fun i => (hDreg i).mono hp₃') (fun i _ => by
        rw [(hP.pre_valid _).chartSet_of_isPrefix hp₃']; exact h.fitK inp.a₀ i))
    (by unfold headQ; omega) (by unfold headOps; omega)
    fun best r₄ hp₄ hanc => ?_
  have hp₄' := hp₃'.trans hp₄
  match best, hanc with
  | none, hanc =>
    exfalso
    obtain ⟨i, hi⟩ := h.marked
    have hu := h.u_pos i
    refine hanc i i.2 ?_
    have := mul_lt_mul_of_pos_right hi hu
    rw [mul_assoc, div_mul_cancel₀ _ hu.ne'] at this
    exact this
  | some (bp, i₀), ⟨_, hmark₀, hbpv, hval₀, hvalm⟩ =>
  dsimp only
  have hCw₄ := hCw.of_isPrefix hp₄
  refine ProgSpec.bind_sub (splitChartAtPosM_spec hCw₄ hbpv) (by unfold headQ; omega)
    (by unfold headOps; omega) fun sA r₅ hp₅ hsA => ?_
  have hsAl := hsA.length_le
  have hb₅ := hbuy i₀
  refine ProgSpec.bind_sub (totalChartValM_spec hsA.left_valid hb₅) (Nat.zero_le _)
    (by have := hsA.length_le; unfold headOps; omega) fun tA r₆ hp₆ htA => ?_
  have hp₆' := hp₄'.trans (hp₅.trans hp₆)
  -- the value of the anchor to the last marker
  have hAval : (V (buyer i₀)).val (chartSet r₅ sA.1) =
      Finance.K_scale k * (evalReg regs (res.D i₀) * u i₀) := by
    rw [hsA.left_eq, hval₀]
  have htA' : RegHolds r₆ tA (Finance.K_scale k * (evalReg regs (res.D i₀) * u i₀)) :=
    ⟨htA.1, by rw [htA.2, hAval]⟩
  have hsA' : CropOK r₆ V (grpSet buyer) (inp.P₀.pre (.wd inp.a₀)) (buyer i₀)
      (Finance.K_scale k * (evalReg regs (res.D i₀) * u i₀)) sA r₆ := by
    have e1 := hsA.left_valid.chartSet_of_isPrefix hp₆
    have e2 := hsA.right_valid.chartSet_of_isPrefix hp₆
    refine ⟨hsA.left_valid.of_isPrefix hp₆, hsA.right_valid.of_isPrefix hp₆,
      by rw [e1, e2]; exact hsA.disjoint, ?_, by have := hsA.length_le; omega,
      by rw [e1, hAval]⟩
    rw [e1, e2, hsA.union_eq, hCw₄.chartSet_of_isPrefix (hp₅.trans hp₆)]
  have hfitc : ∀ ℓ, Finance.K_scale k * (evalReg regs (res.D i₀) * u i₀) ≤
      (V (buyer i₀)).val (chartSet r₆ (inp.P₀.pre (.wd ℓ))) := fun ℓ => by
    rw [(hP.pre_valid _).chartSet_of_isPrefix hp₆']; exact (h.fitK ℓ i₀).2
  refine ProgSpec.bind_sub (cropsM_spec (fun ℓ => (hP.pre_valid (.wd ℓ)).of_isPrefix hp₆')
      (fun ℓ => (h.wd_shape ℓ).2.2) hb₅ htA' (h.fitK inp.a₀ i₀).1 hfitc hsA'
      (fun ℓ => (hlen.2 (.wd ℓ)).1)) (by unfold headQ; omega)
    (by have := hsA.length_le; unfold headOps; omega) fun cuts r₇ hp₇ hcuts => ?_
  have hp₇' := hp₆'.trans hp₇
  have hr17 : r₁ <+: r₇ := hp₂.trans (hp₃.trans (hp₄.trans (hp₅.trans (hp₆.trans hp₇))))
  have hwok := h.cap.wit_ok i₀
  have hwl : (inp.W i₀ ++ [res.newWit i₀]).length ≤ m := by simpa using h.wit_len i₀
  have hwl3 : 3 * (inp.W i₀ ++ [res.newWit i₀]).length ≤ 3 * m := by omega
  -- the witness of the last marker
  refine ProgSpec.bind_sub (CurrencyProg.discRegsM_spec (V := V) hz' (inp.W i₀ ++ [res.newWit i₀])
      r₇ hr17 (fun w hw => ⟨lt_length_of_isPrefix hp₁ (hwok w hw).v₁_reg.1,
        lt_length_of_isPrefix hp₁ (hwok w hw).v₂_reg.1⟩))
    (Nat.zero_le _) (by unfold headOps; omega) fun ds r₈ hp₈ ⟨hdsmap, hdsv⟩ => ?_
  have hdmem : ∀ d ∈ ds, d.1 ∈ inp.W i₀ ++ [res.newWit i₀] := fun d hd => by
    rw [← hdsmap]; exact List.mem_map_of_mem hd
  have hdv : ∀ d ∈ ds, RegHolds r₈ d.2 (d.1.toW regs).disc := fun d hd => by
    have := hdsv d hd
    rwa [(hwok d.1 (hdmem d hd)).toW_of_isPrefix hp₁] at this
  have hD₈ : RegHolds r₈ (res.D i₀) (evalReg regs (res.D i₀)) :=
    (hDreg i₀).mono (hp₇'.trans hp₈)
  have hdsl : ds.length = (inp.W i₀ ++ [res.newWit i₀]).length := by
    rw [← hdsmap, List.length_map]
  refine ProgSpec.bind_sub (CurrencyProg.findFirstM_spec (V := V)
      (P := fun d : WitRec n × Reg => evalReg regs (res.D i₀) ≤ (d.1.toW regs).disc) ds
      fun d hd => (emitLe_spec hD₈.1 (hdv d hd).1).weaken fun b regs' _ ⟨hr, hb, _⟩ =>
        ⟨hr, by rw [hb, hD₈.2, (hdv d hd).2]⟩) (Nat.zero_le _) (by unfold headOps; omega)
    fun f r₉ _ ⟨hr₉, hnone, hsome⟩ => ?_
  subst hr₉
  -- `D_{i₀}` is the largest discrepancy, and it is positive
  have hDdef := (h.cap.D_reg i₀).2
  have hDpos : 0 < evalReg regs (res.D i₀) := by
    have hu := h.u_pos i₀
    have : 0 ≤ t * (V (buyer i₀)).val (chartSet regs inp.P₀.bank) :=
      mul_nonneg h.t_pos.le ((V _).val_nonneg _)
    have := lt_of_le_of_lt this hmark₀
    exact (pos_iff_pos_of_mul_pos this).mpr hu
  have hDmax : ∀ w ∈ inp.W i₀ ++ [res.newWit i₀], (w.toW regs).disc ≤ evalReg regs (res.D i₀) :=
    fun w hw => by
      rw [hDdef, Currency.discCap]
      exact CurrencyProg.le_foldr_max (List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨w, hw, rfl⟩, rfl⟩)
  match f, hnone, hsome with
  | none, hnone, _ =>
    exfalso
    have hmem := CurrencyProg.foldr_max_mem (l := ((inp.W i₀ ++ [res.newWit i₀]).map
      (WitRec.toW regs)).map Currency.Witness.disc) (by simp)
      (fun x hx => by
        obtain ⟨z, -, rfl⟩ := List.mem_map.mp hx
        exact abs_nonneg _)
    rw [← Currency.discCap, ← hDdef] at hmem
    obtain ⟨z, hz1, hz2⟩ := List.mem_map.mp hmem
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hz1
    rw [← hdsmap] at hw
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hw
    exact hnone rfl d hd (le_of_eq hz2.symm)
  | some d, _, hsome =>
  obtain ⟨hd, hPd⟩ := hsome d rfl
  have hw := hdmem d hd
  have hdisc : (d.1.toW regs).disc = evalReg regs (res.D i₀) := le_antisymm (hDmax d.1 hw) hPd
  have hshape := h.wit_shape i₀ d.1 hw (by rw [hdisc]; exact hDpos)
  obtain ⟨loc, hloc⟩ := classify_isSome hshape
  obtain ⟨lo₂, hi₂, hp2⟩ := hshape.1
  dsimp only
  rw [hloc, hp2]
  dsimp only
  have hp₈' := hp₇'.trans hp₈
  refine ProgSpec.bind_sub (switchedTableM_spec h hp₈' loc.sw) (Nat.zero_le _)
    (by unfold headOps; omega) fun TR r₁₀ hp₁₀ ⟨hTR, hTshort⟩ => ?_
  have hp₁₀' := hp₈'.trans hp₁₀
  have hCS : ChartValid regs V (grpSet buyer) (inp.P₀.pre .cs) := hP.pre_valid .cs
  have hIS : IntervalValid regs (inp.P₀.pre .cs) lo₂ hi₂ := by
    have := (hwok d.1 hw).p₂_valid
    rw [hp2] at this
    rw [h.cs_shape.1]; exact this
  refine ProgSpec.bind_sub (isolateM_spec (hCS.of_isPrefix hp₁₀')
      (CurrencyProg.IntervalValid.mono hCS hIS hp₁₀')) (by unfold headQ; omega)
    (by unfold headOps; omega) fun isoS r₁₁ hp₁₁ hisoS => ?_
  have hp₁₁' := hp₁₀'.trans hp₁₁
  refine ProgSpec.bind_sub (isoTM_spec h hp₁₁' (hwok d.1 hw) hloc) (by unfold headQ; omega)
    (by unfold headOps; omega) fun isoT r₁₂ hp₁₂ ⟨hisoT, hisoT'⟩ => ?_
  have hp₁₂' := hp₁₁'.trans hp₁₂
  -- the values of the crops
  have hcutsB : ∀ ℓ, CropOK regs V (grpSet buyer) (inp.P₀.pre (.wd ℓ)) (buyer i₀)
      (Finance.K_scale k * (evalReg regs (res.D i₀) * u i₀)) (cuts ℓ) r₁₂ := fun ℓ =>
    ((hcuts ℓ).1.base (hP.pre_valid _) hp₆').mono
      (hp₈.trans (hp₁₀.trans (hp₁₁.trans hp₁₂)))
  have hsubl : ∀ ℓ, (cuts ℓ).1.length ≤ m + 1 := fun ℓ => by
    have := (hcuts ℓ).1.length_le
    have := (hlen.2 (.wd ℓ)).1
    omega
  have hcR1 := Nat.mul_le_mul_left k (Nat.mul_le_mul_left k (show m + 2 ≤ m + 3 by omega))
  refine ProgSpec.bind_sub (tabulateM_spec (op := k * (m + 2))
      (fun ℓ (f : Fin k → Reg) regs' => ∀ i, RegHolds regs' (f i)
        ((V (buyer i)).val (chartSet r₁₂ (cuts ℓ).1)))
      (fun _ _ _ _ hpr h' i => (h' i).mono hpr) fun ℓ regsC hpC => ?_) (Nat.zero_le _)
      (by unfold headOps; omega) fun cR r₁₃ hp₁₃ hcR => ?_
  · refine tabulateM_spec (fun i r regs' => RegHolds regs' r
      ((V (buyer i)).val (chartSet r₁₂ (cuts ℓ).1))) (fun _ _ _ _ hpr h' => h'.mono hpr)
      fun i regsD hpD => ?_
    refine ((totalChartValM_spec ((hcutsB ℓ).left_valid.of_isPrefix (hpC.trans hpD))
      (hbuy i)).mono le_rfl (by have := hsubl ℓ; omega) fun _ _ _ h' => h').weaken
      fun out regs' _ ho => ⟨ho.1, ?_⟩
    rw [ho.2, (hcutsB ℓ).left_valid.chartSet_of_isPrefix (hpC.trans hpD)]
  have hpF := hp₁₂'.trans hp₁₃
  have hq := hp₁₂.trans hp₁₃
  have hisoTB : ∀ t', isoT = some t' → ∃ lo hi, loc = .tmpl lo hi ∧
      IsoOK regs V (grpSet buyer) (inp.P₀.pre .ct) lo hi t' r₁₃ :=
    fun t' ht' => let ⟨lo, hi, hl, hI⟩ := hisoT t' ht'; ⟨lo, hi, hl,
      (IsoOK.base (hP.pre_valid .ct) (by
        rcases classify_some hloc with ⟨lo', hi', hl', hw1⟩ | ⟨_, hl', _⟩ | ⟨_, hl', _⟩
        · rw [hl] at hl'; cases hl'
          have := (hwok d.1 hw).p₁_valid
          rw [hw1] at this
          rw [h.ct_shape.1]; exact this
        · rw [hl] at hl'; cases hl'
        · rw [hl] at hl'; cases hl') (List.prefix_refl _) hI).mono hp₁₃⟩
  have hisoSB := (hisoS.base hCS hIS hp₁₀').mono hq
  refine ProgSpec.pure_le ⟨_, rfl, ctxOK_mk h hpF (fun ℓ => (hcutsB ℓ).mono hp₁₃)
    hisoTB hisoT' hisoSB hw hdisc hloc hp2 hmark₀ (fun i hi => ?_)
    (hz'.mono (hr17.trans (hp₈.trans (hp₁₀.trans (hp₁₁.trans (hp₁₂.trans hp₁₃))))))
    (fun i => (hbR i).mono
      (hp₄.trans (hp₅.trans (hp₆.trans (hp₇.trans (hp₈.trans (hp₁₀.trans (hp₁₁.trans
        (hp₁₂.trans hp₁₃))))))))) (fun ℓ i => ?_) (fun i x => (hTR i x).mono
        (hp₁₁.trans (hp₁₂.trans hp₁₃))) (fun i j hij => ?_), ?_⟩
  · rw [(hcuts inp.a₀).2 rfl, hsA.left_valid.chartSet_of_isPrefix
      (hp₆.trans (hp₇.trans (hp₈.trans (hp₁₀.trans (hp₁₁.trans (hp₁₂.trans hp₁₃)))))),
      hsA.left_eq]
    exact hvalm i i.2 hi
  · rw [(hcutsB ℓ).left_valid.chartSet_of_isPrefix hp₁₃]
    exact hcR ℓ i
  · have hq₁ := hp₁₁.trans (hp₁₂.trans hp₁₃)
    rw [evalReg_of_isPrefix hq₁ (hTR i j).1, evalReg_of_isPrefix hq₁ (hTR i (inp.M i)).1]
    exact hTshort i j hij
  · exact refLink_mk hP hpF (fun ℓ => ⟨(h.wd_shape ℓ).1, (h.wd_shape ℓ).2.1⟩)
      ⟨h.ct_shape.2.1, h.ct_shape.2.2⟩ ⟨h.cs_shape.2.1, h.cs_shape.2.2⟩
      (fun ℓ => (hcutsB ℓ).mono hp₁₃)
      (fun t' ht' => let ⟨lo, hi, _, hI⟩ := hisoTB t' ht'; ⟨lo, hi, hI⟩) hisoSB

end Head

/-! ## Budgets -/

/-- The constant of the query bound `C_fin_q k²`. -/
def C_fin_q : ℕ := 6

/-- The constant of the operation bound `C_fin_a (k + m + 1)^d_fin`. -/
def C_fin_a : ℕ := 100000

/-- The degree of the operation bound. -/
def d_fin : ℕ := 6

theorem finQ_le (hk : 2 ≤ k) : headQ k + k * (k + 1) ≤ C_fin_q * k ^ 2 := by
  unfold headQ C_fin_q
  nlinarith

theorem finOps_le (k m : ℕ) (hk : 2 ≤ k) :
    headOps k m + tailOps k (m + 2) ≤ C_fin_a * (k + m + 1) ^ d_fin := by
  have hp := payOps_le k ((k + 1) * (m + 2 + 1))
  unfold headOps tailOps planOps splitPlanOps exchOps exOps C_fin_a d_fin Section3.C_onePairPhys
  set X := k + m + 1 with hXdef
  have hkX : k ≤ X := by omega
  have hmX : m ≤ X := by omega
  have hX1 : 1 ≤ X := by omega
  have hk1 : k + 1 ≤ 2 * X := by omega
  have p2 : X ^ 2 ≤ X ^ 6 := Nat.pow_le_pow_right hX1 (by norm_num)
  have p3 : X ^ 3 ≤ X ^ 6 := Nat.pow_le_pow_right hX1 (by norm_num)
  have p4 : X ^ 4 ≤ X ^ 6 := Nat.pow_le_pow_right hX1 (by norm_num)
  have p1 : X ≤ X ^ 6 := by
    calc X = X ^ 1 := (pow_one X).symm
      _ ≤ X ^ 6 := Nat.pow_le_pow_right hX1 (by norm_num)
  have l2 : ∀ (c b : ℕ), b ≤ c * X → k * b ≤ c * X ^ 2 := fun c b hb => by
    calc k * b ≤ X * (c * X) := Nat.mul_le_mul hkX hb
      _ = c * X ^ 2 := by ring
  have l3 : ∀ (c b : ℕ), b ≤ c * X → k * (k * b) ≤ c * X ^ 3 := fun c b hb => by
    calc k * (k * b) ≤ X * (X * (c * X)) := Nat.mul_le_mul hkX (Nat.mul_le_mul hkX hb)
      _ = c * X ^ 3 := by ring
  have a1 : k * (m + 1) ≤ 1 * X ^ 2 := l2 1 _ (by omega)
  have a2 : k * (6 * m + 15) ≤ 21 * X ^ 2 := l2 21 _ (by omega)
  have a3 : k * (6 * m + 2 * k + 20) ≤ 28 * X ^ 2 := l2 28 _ (by omega)
  have a4 : k * (k * 2) ≤ 2 * X ^ 2 := l2 2 _ (by omega)
  have a5 : k * (k * (m + 3)) ≤ 4 * X ^ 3 := l3 4 _ (by omega)
  have a6 : k * (5 * k + 2) ≤ 7 * X ^ 2 := l2 7 _ (by omega)
  have a7 : k * (2 * (m + 2) + 2 * (m + 2) + 4) ≤ 16 * X ^ 2 := l2 16 _ (by omega)
  have a8 : k ^ 2 ≤ X ^ 2 := Nat.pow_le_pow_left hkX 2
  have a9 : k * k ≤ 1 * X ^ 2 := l2 1 _ (by omega)
  have a10 : k * (k * (3 * (m + 2) + 5)) ≤ 14 * X ^ 3 := l3 14 _ (by omega)
  have a11 : k * (3 * (m + 2) + 5) ≤ 14 * X ^ 2 := l2 14 _ (by omega)
  have a12 : k * (m + 2 + 1) ≤ 4 * X ^ 2 := l2 4 _ (by omega)
  have a13 : k * (k * 6) ≤ 6 * X ^ 2 := l2 6 _ (by omega)
  have a14 : k * (k * 1) ≤ 1 * X ^ 2 := l2 1 _ (by omega)
  have a15 : 234 * (k + 1) ^ 6 ≤ 14976 * X ^ 6 := by
    calc 234 * (k + 1) ^ 6 ≤ 234 * (2 * X) ^ 6 :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hk1 6)
      _ = 14976 * X ^ 6 := by ring
  have a16 : payOps k ((k + 1) * (m + 2 + 1)) ≤ 4000 * X ^ 4 := by
    have b1 : (k + 1) * (m + 2 + 1) ≤ 8 * X ^ 2 := by
      calc (k + 1) * (m + 2 + 1) ≤ (2 * X) * (4 * X) :=
            Nat.mul_le_mul hk1 (show m + 2 + 1 ≤ 4 * X by omega)
        _ = 8 * X ^ 2 := by ring
    have b2 : k + (k + 1) * (m + 2 + 1) + 1 ≤ 10 * X ^ 2 := by
      have : X ≤ X ^ 2 := by
        calc X = X * 1 := (mul_one X).symm
          _ ≤ X * X := Nat.mul_le_mul_left _ hX1
          _ = X ^ 2 := by ring
      omega
    refine hp.trans ?_
    calc 100 * (k + 1) ^ 2 * (k + (k + 1) * (m + 2 + 1) + 1) ≤ 100 * (2 * X) ^ 2 * (10 * X ^ 2) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hk1 2)) b2
      _ = 4000 * X ^ 4 := by ring
  omega

/-! ## What the financing step returns

The stage that follows the financing step reads the labels and the bank as charts, and it repeats
over many stages. So, we compare every returned state with the entry state `P₀`, and we count its
segments additively: the parts gain at most `k + 4` segments while we prepare the exchange, and
paying the slacks adds at most `2 k` more. -/

/-- The charts of the outcome of paying the slacks: a split whose cells have at most
`P₀.partSegs + 3 k + 10` segments, or a retirement whose new state is a chart state
(`ChartStOK`). -/
def PaidCharts (regs regs' : List ℝ) (V : Fin n → CakeValuation) (B : Finset (Fin n))
    (P₀ : Phys n k) : PayChartResult n k → Prop
  | .split plan => ∑ a, (plan.cells a).length ≤ P₀.partSegs + 3 * k + 10
  | .retired st' => ChartStOK regs regs' V B P₀ (3 * k + 10) st'

/-- **What the financing step returns**, compared with the entry state `inp.P₀` in `regs`. Every
returned state is a chart state (`ChartStOK`): its labels are valid charts that are pairwise
disjoint and disjoint from the bank, every label starts with its static part, the labels and the
bank cover exactly the cake of `P₀`, and the charts have at most `P₀.totalSegs + 3 k + 10`
segments. A split of the new bank is a valid plan of Section 2 with `β ≥ N^{-5100}` whose cells
have at most `P₀.partSegs + 3 k + 10` segments, and on a separation of the null buyers, every
buyer null on the new bank holds an open favorite in raw values. Paying the slacks is described by
`PayChartPost` and `PaidCharts`, and the matching of the state whose slacks we pay is open in
`inp.G`. -/
def FinPost (regs regs' : List ℝ) (V : Fin n → CakeValuation) (buyer : Fin k → Fin n)
    (inp : FinIn n k) : FinResult n k → Prop
  | .split2 plan st => ChartStOK regs regs' V (grpSet buyer) inp.P₀ (3 * k + 10) st ∧
      st.G = inp.G ∧ st.M = inp.M ∧
      ∑ a, (plan.cells a).length ≤ inp.P₀.partSegs + 3 * k + 10 ∧
      plan.M = inp.M ∧ plan.pos = Finset.univ ∧
      ∃ S β : ℝ, Finance.NinvPow k 5100 ≤ β ∧
        plan.Valid regs' V buyer (chartSet regs' st.bank) (fun i j => (i, j) ∈ inp.G)
          (bankTable regs' V buyer st.toStageState) S β
  | .split1 plan st => ChartStOK regs regs' V (grpSet buyer) inp.P₀ (3 * k + 10) st ∧
      st.G = inp.G ∧ st.M = inp.M ∧
      ∑ a, (plan.cells a).length ≤ inp.P₀.partSegs + 3 * k + 10 ∧ plan.M = inp.M ∧
      plan.pos = Finset.univ.filter (fun i => 0 < (V (buyer i)).val (chartSet regs' st.bank)) ∧
      0 < plan.pos.card ∧ plan.pos.card < k ∧
      (∀ a ∉ plan.pos, ∀ b, (a, b) ∈ inp.G →
        (V (buyer a)).val (chartSet regs' (st.labCh b)) ≤
          (V (buyer a)).val (chartSet regs' (st.labCh (plan.M a)))) ∧
      ∃ S β : ℝ, Finance.NinvPow k 5100 ≤ β ∧
        plan.Valid regs' V buyer (chartSet regs' st.bank) (fun i j => (i, j) ∈ inp.G)
          (bankTable regs' V buyer st.toStageState) S β
  | .paid res st => ∃ (regs₁ : List ℝ) (marks : Finset (Fin k × Fin k)) (pR : Fin k → Reg),
      regs₁ <+: regs' ∧ ChartStOK regs regs₁ V (grpSet buyer) inp.P₀ (3 * k + 10) st ∧
      st.G = inp.G ∧ (∀ i, (i, st.M i) ∈ inp.G) ∧ marks ⊆ inp.G ∧ marks.Nonempty ∧
      PayChartPost regs₁ regs' V buyer st marks pR n inp.tIds res ∧
      PaidCharts regs regs' V (grpSet buyer) inp.P₀ res
  | .fail => False

/-- **From the refined state to the entry state.** What the tests return on the refined state `P`
gives `FinPost`, since `P` comes from `P₀` (`RefLink`). -/
theorem TailPost.toFinPost {regs regsT regs' : List ℝ} {buyer : Fin k → Fin n}
    {inp : FinIn n k} {P : Phys n k} {res : FinResult n k}
    (h : TailPost regsT regs' V buyer inp P res)
    (hP₀ : PhysValid regs V (grpSet buyer) inp.P₀) (hP : PhysValid regsT V (grpSet buyer) P)
    (hl : RefLink regs regsT inp.P₀ P) (hpT : regs <+: regsT) (hp : regsT <+: regs') :
    FinPost regs regs' V buyer inp res := by
  have hpl := hl.part_le
  match res, h with
  | .split2 plan _, ⟨⟨L, hst⟩, hcells, hM, hpos, S, β, hβ, hv⟩ =>
    subst hst
    exact ⟨(layState_ok hP₀ hP hl hpT hp L inp.G inp.M).weaken (by omega), rfl, rfl,
      by omega, hM, hpos, S, β, hβ, hv⟩
  | .split1 plan _, ⟨⟨L, hst⟩, hcells, hM, hpos, hc1, hc2, hnull, S, β, hβ, hv⟩ =>
    subst hst
    exact ⟨(layState_ok hP₀ hP hl hpT hp L inp.G inp.M).weaken (by omega), rfl, rfl,
      by omega, hM, hpos, hc1, hc2, hnull, S, β, hβ, hv⟩
  | .paid r _, ⟨regs₁, marks, pR, L, M, hp₁, hp₂, hst, hopen, hms, hmne, hpay⟩ =>
    subst hst
    have hok := layState_ok hP₀ hP hl hpT hp₁ L inp.G M
    refine ⟨regs₁, marks, pR, hp₂, hok.weaken (by omega), rfl, hopen, hms, hmne, hpay, ?_⟩
    cases r with
    | split plan =>
      have h1 := hpay.2
      have h2 := hok.bank_len
      show ∑ a, (plan.cells a).length ≤ inp.P₀.partSegs + 3 * k + 10
      omega
    | retired st' =>
      obtain ⟨-, -, -, -, hbv, hbsub, -⟩ := hpay.1
      exact (hok.retire hpay.2 hbv hbsub).weaken (by omega)

/-! ## The main theorem -/

section Main

variable {regs₀ regs : List ℝ} {buyer : Fin k ↪ Fin n} {inp : FinIn n k} {res : CapOk n k}
  {CT CS : Chart n} {y : Fin k → ℝ} {pay BC : Fin k → Chart n} {u : Fin k → ℝ} {t e sigma : ℝ}
  {m : ℕ}

/-- **Financing a single exchange** (Section 4.4, lines 639–711). Under the entry hypotheses
(`FinHyps`), `financeSingleExchangeM` uses at most `C_fin_q k² = 6 k²` queries and
`C_fin_a (k + m + 1)^d_fin` operations, where `m` bounds the lengths of the input charts and
witness lists. It returns a measured split or a separation of the null buyers on the enlarged bank,
each a valid plan of Section 2 with `β ≥ N^{-5100}` (one crop, two crops, or all crops with null
buyers), or the outcome of paying the slacks after the exchange of Proposition 1
(`PayChartPost`), on a state whose matching is open in `inp.G`. Every returned state holds its labels as charts, and compared with the entry
state `inp.P₀` it has at most `3 k + 10` more segments, as do the cells of every plan
(`FinPost`). -/
theorem financeSingleExchangeM_spec
    (h : FinHyps regs₀ regs V buyer inp res CT CS y pay BC u t e sigma m) :
    ProgSpec (financeSingleExchangeM buyer inp res) V regs (C_fin_q * k ^ 2)
      (C_fin_a * (k + m + 1) ^ d_fin) fun out regs' => FinPost regs regs' V buyer inp out := by
  have hq := finQ_le (k := k) h.two_le
  have hop := finOps_le k m h.two_le
  unfold financeSingleExchangeM
  refine ProgSpec.bind_sub (finHeadM_spec h) (by omega) (by omega)
    fun c regs₁ hp₁ ⟨ctx, hc, hctx, hl⟩ => ?_
  subst hc
  exact (finTailM_spec hctx h.kn h.tIds_inj h.tIds_range h.elem h.t_ge).mono (by omega)
    (by omega) fun _ _ hp h' => h'.toFinPost h.phys hctx.phys hl hp₁ hp

end Main

end LeanAlmostCubic.Section4.FinanceProg
