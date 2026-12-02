import Cake.Cubic.CertificateSampleQueries
import Cake.Cubic.DialogueBorel
import Mathlib.MeasureTheory.MeasurableSpace.Prod

/-! # Measurable chart records

A list of recorded components is a finite array together with its public
length. The measurable structure is the disjoint union of the finite-array
product spaces. Interval order proofs carry no observations. -/
namespace Cake.Cubic

open Cake.NearCubic Cake.NearCubic.Physical MeasureTheory Set
open scoped Classical
noncomputable section

variable {A B X : Type*}

private theorem measurable_sigmaInclusion {F : ℕ → Type*}
    [∀ k, MeasurableSpace (F k)] (k : ℕ) :
    Measurable (Sigma.mk k : F k → Sigma F) :=
  Measurable.of_le_map (iInf_le _ k)

private theorem measurable_from_sigma {F : ℕ → Type*}
    [∀ k, MeasurableSpace (F k)] [MeasurableSpace X] {f : Sigma F → X}
    (sections : ∀ k, Measurable (fun x : F k => f ⟨k, x⟩)) :
    Measurable f := by
  apply Measurable.of_comap_le
  change _ ≤ ⨅ k, MeasurableSpace.map (Sigma.mk k) _
  refine le_iInf fun k => MeasurableSpace.comap_le_iff_le_map.mp ?_
  rw [MeasurableSpace.comap_comp]
  exact (sections k).comap_le

private theorem measurableEmbedding_sigmaInclusion {F : ℕ → Type*}
    [∀ k, MeasurableSpace (F k)] (k : ℕ) :
    MeasurableEmbedding (Sigma.mk k : F k → Sigma F) := by
  have injective : Function.Injective (Sigma.mk k : F k → Sigma F) := fun _ _ eq =>
    eq_of_heq (Sigma.mk.inj_iff.mp eq).2
  refine ⟨injective, measurable_sigmaInclusion k, ?_⟩
  intro s hs
  change @MeasurableSet (Sigma F) (⨅ j, MeasurableSpace.map (Sigma.mk j) _) _
  apply MeasurableSpace.measurableSet_iInf.mpr
  intro j
  change MeasurableSet (Sigma.mk j ⁻¹' (Sigma.mk k '' s))
  by_cases same : j = k
  · subst j
    rwa [Set.preimage_image_eq _ injective]
  · have empty : Sigma.mk j ⁻¹' (Sigma.mk k '' s) = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      rintro x ⟨_, _, h⟩
      exact same (congrArg Sigma.fst h).symm
    rw [empty]
    exact MeasurableSet.empty

private theorem measurable_from_sigma_prod {F : ℕ → Type*}
    [∀ k, MeasurableSpace (F k)] [MeasurableSpace B] [MeasurableSpace X]
    {f : Sigma F × B → X}
    (sections : ∀ k, Measurable (fun x : F k × B => f (⟨k, x.1⟩, x.2))) :
    Measurable f := by
  intro s hs
  have eq : f ⁻¹' s =
      ⋃ k, (Prod.map (Sigma.mk k) id) '' ((fun x : F k × B => f (⟨k, x.1⟩, x.2)) ⁻¹' s) := by
    ext y
    constructor
    · intro h
      obtain ⟨⟨k, x⟩, b⟩ := y
      exact Set.mem_iUnion.mpr ⟨k, ⟨(x, b), h, rfl⟩⟩
    · intro h
      obtain ⟨k, x, hx, rfl⟩ := Set.mem_iUnion.mp h
      exact hx
  rw [eq]
  refine MeasurableSet.iUnion fun k => ?_
  have emb := (measurableEmbedding_sigmaInclusion (F := F) k).prodMap
    (MeasurableEmbedding.id : MeasurableEmbedding (id : B → B))
  exact emb.measurableSet_image.mpr (sections k hs)

instance recordedListMeasurableSpace [MeasurableSpace A] : MeasurableSpace (List A) :=
  MeasurableSpace.comap (List.equivSigmaTuple (α := A)) inferInstance

theorem measurable_list_ofFn [MeasurableSpace A] (k : ℕ) : Measurable (@List.ofFn A k) := by
  apply measurable_comap_iff.mpr
  convert measurable_sigmaInclusion (F := fun k => Fin k → A) k using 1
  funext f
  exact List.equivSigmaTuple.apply_symm_apply (⟨k, f⟩ : Σ k, Fin k → A)

/-- A chart operation is Borel when it is Borel on each fixed-length array. -/
theorem measurable_from_list [MeasurableSpace A] [MeasurableSpace X] {f : List A → X}
    (sections : ∀ k, Measurable (fun x : Fin k → A => f (List.ofFn x))) :
    Measurable f := by
  have h := (measurable_from_sigma (f := f ∘ List.equivSigmaTuple.symm) sections).comp
    (comap_measurable (List.equivSigmaTuple (α := A)))
  have eq : ((f ∘ List.equivSigmaTuple.symm) ∘ List.equivSigmaTuple) = f := by
    funext xs
    simp only [Function.comp_apply, Equiv.symm_apply_apply]
  rwa [eq] at h

theorem measurable_from_list_prod [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace X]
    {f : List A × B → X}
    (sections : ∀ k, Measurable (fun x : (Fin k → A) × B => f (List.ofFn x.1, x.2))) :
    Measurable f := by
  have h := (measurable_from_sigma_prod
    (f := fun y : (Σ k, Fin k → A) × B => f (List.equivSigmaTuple.symm y.1, y.2)) sections).comp
      (((comap_measurable (List.equivSigmaTuple (α := A))).comp measurable_fst).prodMk measurable_snd)
  convert h using 1
  funext y
  exact congrArg (fun xs => f (xs, y.2)) (List.equivSigmaTuple.symm_apply_apply y.1).symm

theorem measurable_list_length [MeasurableSpace A] : Measurable (List.length : List A → ℕ) :=
  measurable_from_list fun k => by simpa only [List.length_ofFn] using
    (measurable_const : Measurable fun _ : Fin k → A => k)

theorem measurable_list_cons [MeasurableSpace A] :
    Measurable (fun p : A × List A => p.1 :: p.2) := by
  have core : Measurable (fun p : List A × A => p.2 :: p.1) := by
    apply measurable_from_list_prod
    intro k
    have array : Measurable (fun p : (Fin k → A) × A =>
        @Fin.cons k (fun _ => A) p.2 p.1) := by
      apply measurable_pi_lambda
      intro j
      refine Fin.cases ?_ (fun i => ?_) j
      · simpa only [Fin.cons_zero] using measurable_snd
      · simpa only [Fin.cons_succ, Function.comp_def] using (measurable_pi_apply i).comp measurable_fst
    simpa only [List.ofFn_succ, Fin.cons_zero, Fin.cons_succ, Function.comp_def] using
      (measurable_list_ofFn (A := A) (k + 1)).comp array
  exact core.comp (measurable_snd.prodMk measurable_fst)

theorem measurable_list_append [MeasurableSpace A] :
    Measurable (fun p : List A × List A => p.1 ++ p.2) := by
  apply measurable_from_list_prod
  intro k
  induction k with
  | zero => simpa only [List.ofFn_zero, List.nil_append] using measurable_snd
  | succ k ih =>
    have head : Measurable (fun p : (Fin (k + 1) → A) × List A => p.1 0) :=
      (measurable_pi_apply (0 : Fin (k + 1))).comp measurable_fst
    have tail : Measurable (fun p : (Fin (k + 1) → A) × List A => fun j : Fin k => p.1 j.succ) :=
      measurable_pi_lambda _ fun j => (measurable_pi_apply j.succ).comp measurable_fst
    simpa only [List.ofFn_succ, List.cons_append, Function.comp_def] using measurable_list_cons.comp
      (head.prodMk (ih.comp (tail.prodMk measurable_snd)))

theorem measurable_list_map [MeasurableSpace A] [MeasurableSpace B] {f : A → B}
    (hf : Measurable f) : Measurable (List.map f) := by
  apply measurable_from_list
  intro k
  simpa only [List.map_ofFn, Function.comp_def] using
    (measurable_list_ofFn (A := B) k).comp
      (measurable_pi_lambda _ fun j => hf.comp (measurable_pi_apply j))

private def componentCoordinates (c : Component) : UnitPoint × UnitPoint := (c.left, c.right)

instance : MeasurableSpace Component :=
  MeasurableSpace.comap componentCoordinates inferInstance

theorem measurable_component_left : Measurable Component.left :=
  measurable_fst.comp (comap_measurable componentCoordinates)

theorem measurable_component_right : Measurable Component.right :=
  measurable_snd.comp (comap_measurable componentCoordinates)

theorem measurable_component_mk [MeasurableSpace X] {left right : X → UnitPoint}
    (hleft : Measurable left) (hright : Measurable right)
    (ordered : ∀ x, (left x : ℝ) ≤ right x) :
    Measurable (fun x => Component.mk (left x) (right x) (ordered x)) :=
  measurable_comap_iff.mpr (hleft.prodMk hright)

variable {n : ℕ}

private def cellCoordinates (c : Cell n) : Component × (Fin n → ℝ) := (c.interval, c.mass)

instance : MeasurableSpace (Cell n) :=
  MeasurableSpace.comap cellCoordinates inferInstance

theorem measurable_cell_interval : Measurable (Cell.interval : Cell n → Component) :=
  measurable_fst.comp (comap_measurable cellCoordinates)

theorem measurable_cell_masses : Measurable (Cell.mass : Cell n → Fin n → ℝ) :=
  measurable_snd.comp (comap_measurable cellCoordinates)

theorem measurable_cell_mass (i : Fin n) : Measurable (fun c : Cell n => c.mass i) :=
  (measurable_pi_apply i).comp measurable_cell_masses

theorem measurable_cell_mk [MeasurableSpace X] {interval : X → Component} {mass : X → Fin n → ℝ}
    (hi : Measurable interval) (hm : Measurable mass) :
    Measurable (fun x => Cell.mk (interval x) (mass x)) :=
  measurable_comap_iff.mpr (hi.prodMk hm)

private def sampleCoordinates (s : PricedChartSample n) : ℝ × (List (Cell n) × List (Cell n)) :=
  (s.point, s.pieces)

instance : MeasurableSpace (PricedChartSample n) :=
  MeasurableSpace.comap sampleCoordinates inferInstance

theorem measurable_sample_point : Measurable (PricedChartSample.point : PricedChartSample n → ℝ) :=
  measurable_fst.comp (comap_measurable sampleCoordinates)

theorem measurable_sample_pieces :
    Measurable (PricedChartSample.pieces : PricedChartSample n → List (Cell n) × List (Cell n)) :=
  measurable_snd.comp (comap_measurable sampleCoordinates)

theorem measurable_sample_mk [MeasurableSpace X] {point : X → ℝ}
    {pieces : X → List (Cell n) × List (Cell n)} (hp : Measurable point) (hq : Measurable pieces) :
    Measurable (fun x => PricedChartSample.mk (point x) (pieces x)) :=
  measurable_comap_iff.mpr (hp.prodMk hq)

theorem measurable_chart_total (i : Fin n) : Measurable (total i) := by
  apply measurable_from_list
  intro k
  simpa only [total, List.map_ofFn, Function.comp_def, Fin.sum_ofFn] using
    Finset.measurable_sum Finset.univ
      (fun j _ => (measurable_cell_mass i).comp (measurable_pi_apply (j : Fin k)))

theorem measurable_boundedPoint : Measurable (fun p : Component × ℝ => boundedPoint p.1 p.2) := by
  have left : Measurable (fun p : Component × ℝ => p.1.left.val) :=
    measurable_subtype_coe.comp (measurable_component_left.comp measurable_fst)
  have right : Measurable (fun p : Component × ℝ => p.1.right.val) :=
    measurable_subtype_coe.comp (measurable_component_right.comp measurable_fst)
  exact (left.max (measurable_snd.min right)).subtype_mk

/-- A chart mark either lies at a cached seam or needs one ordinary Cut.
The real offset translates an ordinary physical reply to the virtual axis. -/
abbrev ChartMarkPlan (n : ℕ) := ℝ ⊕ (ℝ × Request (Fin n))

private def shiftChartMark (amount : ℝ) : ChartMarkPlan n → ChartMarkPlan n
  | .inl x => .inl (amount + x)
  | .inr (offset, q) => .inr (amount + offset, q)

private theorem measurable_shiftChartMark (amount : ℝ) : Measurable (shiftChartMark (n := n) amount) :=
  (measurable_inl.comp (measurable_const.add measurable_id)).sumElim
    (measurable_inr.comp ((measurable_const.add measurable_fst).prodMk measurable_snd))

private def cutAtCell (i : Fin n) (c : Cell n) (a : ℝ) : Request (Fin n) :=
  .inr (i, c.interval.left, ⟨max a 0, le_max_right ..⟩)

private theorem measurable_cutAtCell (i : Fin n) :
    Measurable (fun p : Cell n × ℝ => cutAtCell i p.1 p.2) := by
  have left := measurable_component_left.comp (measurable_cell_interval.comp
    (measurable_fst : Measurable (Prod.fst : Cell n × ℝ → Cell n)))
  have amount : Measurable (fun p : Cell n × ℝ =>
      (⟨max p.2 0, le_max_right ..⟩ : IntervalRW.RequestedValue)) :=
    (measurable_snd.max measurable_const).subtype_mk
  exact measurable_inr.comp (measurable_const.prodMk (left.prodMk amount))

def chartMarkPlan (i : Fin n) : List (Cell n) → ℝ → ChartMarkPlan n
  | [], _ => .inl 0
  | c :: tail, a =>
    if a ≤ 0 then .inl 0
    else if c.mass i ≤ a then shiftChartMark 2 (chartMarkPlan i tail (a - c.mass i))
    else .inr (0, cutAtCell i c a)

theorem measurable_chartMarkPlan (i : Fin n) :
    Measurable (fun p : List (Cell n) × ℝ => chartMarkPlan i p.1 p.2) := by
  classical
  apply measurable_from_list_prod
  intro k
  induction k with
  | zero => simpa only [List.ofFn_zero, chartMarkPlan] using measurable_const
  | succ k ih =>
    have head : Measurable (fun p : (Fin (k + 1) → Cell n) × ℝ => p.1 0) :=
      (measurable_pi_apply (0 : Fin (k + 1))).comp measurable_fst
    have tail : Measurable (fun p : (Fin (k + 1) → Cell n) × ℝ => fun j : Fin k => p.1 j.succ) :=
      measurable_pi_lambda _ fun j => (measurable_pi_apply j.succ).comp measurable_fst
    have ownerMass := (measurable_cell_mass i).comp head
    have next := (measurable_shiftChartMark (n := n) 2).comp
      (ih.comp (tail.prodMk (measurable_snd.sub ownerMass)))
    have thisCut : Measurable (fun p : (Fin (k + 1) → Cell n) × ℝ =>
        (.inr (0, cutAtCell i (p.1 0) p.2) : ChartMarkPlan n)) :=
      measurable_inr.comp ((measurable_const (a := (0 : ℝ))).prodMk
        ((measurable_cutAtCell i).comp (head.prodMk measurable_snd)))
    have zero : MeasurableSet {p : (Fin (k + 1) → Cell n) × ℝ | p.2 ≤ 0} :=
      measurableSet_le measurable_snd measurable_const
    have skip : MeasurableSet {p : (Fin (k + 1) → Cell n) × ℝ | (p.1 0).mass i ≤ p.2} :=
      measurableSet_le ownerMass measurable_snd
    have skipOrCut := @Measurable.ite _ _ _ _ _ _
      (fun p : (Fin (k + 1) → Cell n) × ℝ => (p.1 0).mass i ≤ p.2)
      (fun _ => inferInstance) skip next thisCut
    simpa only [List.ofFn_succ, chartMarkPlan, Function.comp_def, Pi.sub_apply] using
      (@Measurable.ite _ _ _ _ _ _
        (fun p : (Fin (k + 1) → Cell n) × ℝ => p.2 ≤ 0)
        (fun _ => inferInstance) zero
        (measurable_const (a := (Sum.inl 0 : ChartMarkPlan n))) skipOrCut)

def cutReplyCoordinate : IntervalRW.Reply → ℝ
  | .cut (some x) => x
  | _ => 0

theorem measurable_cutReplyCoordinate : Measurable (cutReplyCoordinate ∘ Answer.reply) :=
  measurable_const.sumElim (measurable_const.sumElim measurable_id)

def ChartMarkPlan.run : ChartMarkPlan n → Dialogue (Fin n) ℝ
  | .inl x => .ret x
  | .inr (offset, q) => .ask q.query (fun r => .ret (offset + cutReplyCoordinate r))

private theorem shiftChartMark_run (a : ℝ) (plan : ChartMarkPlan n) :
    (shiftChartMark a plan).run = plan.run.bind (fun x => .ret (a + x)) := by
  rcases plan with x | ⟨offset, q⟩
  · rfl
  · simp only [shiftChartMark, ChartMarkPlan.run, Dialogue.bind, add_assoc]

theorem chartMarkPlan_run (i : Fin n) (C : List (Cell n)) (a : ℝ) :
    (chartMarkPlan i C a).run = mark i C a := by
  induction C generalizing a with
  | nil => rfl
  | cons c tail ih =>
    simp only [chartMarkPlan, mark]
    split
    · rfl
    split
    · rw [shiftChartMark_run, ih]
    · dsimp [ChartMarkPlan.run, cutAtCell, Request.query]
      congr 1
      funext r
      rcases r with val | (_ | x) <;> simp [cutReplyCoordinate]

/-- The only component that needs new readings when a known chart
coordinate is separated. Everything before and after it is cached. -/
structure ChartBoundaryFrame (n : ℕ) where
  before : List (Cell n)
  cell : Cell n
  localPoint : ℝ
  after : List (Cell n)

private def frameCoordinates (f : ChartBoundaryFrame n) :
    List (Cell n) × Cell n × ℝ × List (Cell n) :=
  (f.before, f.cell, f.localPoint, f.after)

instance : MeasurableSpace (ChartBoundaryFrame n) :=
  MeasurableSpace.comap frameCoordinates inferInstance

theorem measurable_boundary_before : Measurable (ChartBoundaryFrame.before : ChartBoundaryFrame n → _) :=
  measurable_fst.comp (comap_measurable frameCoordinates)

theorem measurable_boundary_cell : Measurable (ChartBoundaryFrame.cell : ChartBoundaryFrame n → _) :=
  measurable_fst.comp (measurable_snd.comp (comap_measurable frameCoordinates))

theorem measurable_boundary_local : Measurable (ChartBoundaryFrame.localPoint : ChartBoundaryFrame n → ℝ) :=
  measurable_fst.comp (measurable_snd.comp (measurable_snd.comp (comap_measurable frameCoordinates)))

theorem measurable_boundary_after : Measurable (ChartBoundaryFrame.after : ChartBoundaryFrame n → _) :=
  measurable_snd.comp (measurable_snd.comp (measurable_snd.comp (comap_measurable frameCoordinates)))

theorem measurable_boundary_mk [MeasurableSpace X] {before after : X → List (Cell n)}
    {c : X → Cell n} {localPoint : X → ℝ} (hb : Measurable before) (hc : Measurable c)
    (hx : Measurable localPoint) (ha : Measurable after) :
    Measurable (fun x => ChartBoundaryFrame.mk (before x) (c x) (localPoint x) (after x)) :=
  measurable_comap_iff.mpr (hb.prodMk (hc.prodMk (hx.prodMk ha)))

abbrev ChartBoundaryPlan (n : ℕ) :=
  (List (Cell n) × List (Cell n)) ⊕ ChartBoundaryFrame n

private def prependBoundaryPlan (c : Cell n) : ChartBoundaryPlan n → ChartBoundaryPlan n
  | .inl (l, r) => .inl (c :: l, r)
  | .inr f => .inr {f with before := c :: f.before}

private theorem measurable_prependBoundaryPlan :
    Measurable (fun p : Cell n × ChartBoundaryPlan n => prependBoundaryPlan p.1 p.2) := by
  have left : Measurable (fun p : Cell n × (List (Cell n) × List (Cell n)) =>
      (.inl (p.1 :: p.2.1, p.2.2) : ChartBoundaryPlan n)) :=
    measurable_inl.comp ((measurable_list_cons.comp (measurable_fst.prodMk measurable_snd.fst)).prodMk
      measurable_snd.snd)
  have right : Measurable (fun p : Cell n × ChartBoundaryFrame n =>
      (.inr {p.2 with before := p.1 :: p.2.before} : ChartBoundaryPlan n)) :=
    measurable_inr.comp (measurable_boundary_mk
      (measurable_list_cons.comp (measurable_fst.prodMk (measurable_boundary_before.comp measurable_snd)))
      (measurable_boundary_cell.comp measurable_snd)
      (measurable_boundary_local.comp measurable_snd) (measurable_boundary_after.comp measurable_snd))
  let move := MeasurableEquiv.prodSumDistrib (Cell n) (List (Cell n) × List (Cell n))
    (ChartBoundaryFrame n)
  have assembled := (left.sumElim right).comp move.measurable
  convert assembled using 1
  funext p
  rcases p with ⟨c, l | f⟩ <;> rfl

def chartBoundaryPlan : List (Cell n) → ℝ → ChartBoundaryPlan n
  | [], _ => .inl ([], [])
  | c :: tail, x =>
    if x < 2 then .inr ⟨[], c, x, tail⟩
    else prependBoundaryPlan c (chartBoundaryPlan tail (x - 2))

theorem measurable_chartBoundaryPlan :
    Measurable (fun p : List (Cell n) × ℝ => chartBoundaryPlan p.1 p.2) := by
  classical
  apply measurable_from_list_prod
  intro k
  induction k with
  | zero => simpa only [List.ofFn_zero, chartBoundaryPlan] using measurable_const
  | succ k ih =>
    have head : Measurable (fun p : (Fin (k + 1) → Cell n) × ℝ => p.1 0) :=
      (measurable_pi_apply (0 : Fin (k + 1))).comp measurable_fst
    have rawTail : Measurable (fun p : (Fin (k + 1) → Cell n) × ℝ => fun j : Fin k => p.1 j.succ) :=
      measurable_pi_lambda _ fun j => (measurable_pi_apply j.succ).comp measurable_fst
    have tail := (measurable_list_ofFn k).comp rawTail
    have shift : Measurable (fun p : (Fin (k + 1) → Cell n) × ℝ => p.2 - 2) :=
      measurable_snd.sub measurable_const
    have advance := measurable_prependBoundaryPlan.comp
      (head.prodMk (ih.comp (rawTail.prodMk shift)))
    have atHead : Measurable (fun p : (Fin (k + 1) → Cell n) × ℝ =>
        (.inr ⟨[], p.1 0, p.2, List.ofFn (fun j => p.1 j.succ)⟩ : ChartBoundaryPlan n)) :=
      measurable_inr.comp (measurable_boundary_mk measurable_const head measurable_snd tail)
    have test : MeasurableSet {p : (Fin (k + 1) → Cell n) × ℝ | p.2 < 2} :=
      measurableSet_lt measurable_snd measurable_const
    simpa only [List.ofFn_succ, chartBoundaryPlan, Function.comp_def, Set.mem_setOf_eq] using
      (@Measurable.ite _ _ _ _ _ _
        (fun p : (Fin (k + 1) → Cell n) × ℝ => p.2 < 2)
        (fun _ => inferInstance) test atHead advance)

def boundaryEvalRequest (i : Fin n) (c : Cell n) (x : ℝ) : Request (Fin n) :=
  .inl (i, ⟨(c.interval.left, boundedPoint c.interval x), le_max_left ..⟩)

theorem measurable_boundaryEvalRequest (i : Fin n) :
    Measurable (fun p : Cell n × ℝ => boundaryEvalRequest i p.1 p.2) := by
  have cell := measurable_cell_interval.comp (measurable_fst : Measurable (Prod.fst : Cell n × ℝ → Cell n))
  have bounded := measurable_boundedPoint.comp (cell.prodMk measurable_snd)
  exact measurable_inl.comp (measurable_const.prodMk
    ((measurable_component_left.comp cell).prodMk bounded).subtype_mk)

def evalReplyValue : IntervalRW.Reply → ℝ
  | .value x => x
  | _ => 0

theorem measurable_evalReplyValue : Measurable (evalReplyValue ∘ Answer.reply) :=
  measurable_id.sumElim (measurable_const.sumElim measurable_const)

theorem boundaryEvalRequest_readPrefix (i : Fin n) (c : Cell n) {x : ℝ} (here : x < 2) :
    readPrefix i [c] x = .ask (boundaryEvalRequest i c x).query (fun r => .ret (evalReplyValue r)) := by
  rw [readPrefix, if_pos here]
  dsimp [boundaryEvalRequest, Request.query]
  congr 1
  funext r
  cases r <;> rfl

def ChartBoundaryFrame.finish (f : ChartBoundaryFrame n) (v : Fin n → ℝ) :
    List (Cell n) × List (Cell n) :=
  let c := f.cell.interval
  let y := boundedPoint c f.localPoint
  let left : Component := ⟨c.left, y, le_max_left ..⟩
  let right : Component := ⟨y, c.right, max_le c.order (min_le_right ..)⟩
  (f.before ++ [⟨left, v⟩], ⟨right, fun i => f.cell.mass i - v i⟩ :: f.after)

theorem measurable_boundary_finish :
    Measurable (fun p : ChartBoundaryFrame n × (Fin n → ℝ) => p.1.finish p.2) := by
  have cell := measurable_boundary_cell.comp
    (measurable_fst : Measurable (Prod.fst : ChartBoundaryFrame n × (Fin n → ℝ) → ChartBoundaryFrame n))
  have int := measurable_cell_interval.comp cell
  have clamped := measurable_boundedPoint.comp (int.prodMk (measurable_boundary_local.comp measurable_fst))
  have leftInterval := measurable_component_mk (measurable_component_left.comp int) clamped
    (fun _ => le_max_left ..)
  have rightInterval := measurable_component_mk clamped (measurable_component_right.comp int)
    (fun p => max_le p.1.cell.interval.order (min_le_right ..))
  have leftCell := measurable_cell_mk leftInterval measurable_snd
  have rightMass : Measurable (fun p : ChartBoundaryFrame n × (Fin n → ℝ) =>
      fun i => p.1.cell.mass i - p.2 i) :=
    measurable_pi_lambda _ fun i => ((measurable_cell_mass i).comp cell).sub
      ((measurable_pi_apply i).comp measurable_snd)
  have rightCell := measurable_cell_mk rightInterval rightMass
  have singleton := measurable_list_cons.comp (leftCell.prodMk (measurable_const (a := ([] : List (Cell n)))))
  exact (measurable_list_append.comp
    ((measurable_boundary_before.comp measurable_fst).prodMk singleton)).prodMk
      (measurable_list_cons.comp (rightCell.prodMk (measurable_boundary_after.comp measurable_fst)))

def ChartBoundaryPlan.run : ChartBoundaryPlan n → Dialogue (Fin n) (List (Cell n) × List (Cell n))
  | .inl x => .ret x
  | .inr f => (Dialogue.gather n (fun i => readPrefix i [f.cell] f.localPoint)).bind fun reads =>
    .ret (f.finish reads)

private theorem bind_assoc {α β γ δ : Type*} (d : Dialogue α β)
    (f : β → Dialogue α γ) (g : γ → Dialogue α δ) :
    (d.bind f).bind g = d.bind (fun x => (f x).bind g) := by
  induction d with
  | ret => rfl
  | ask q next ih => simp [Dialogue.bind, ih]

private theorem prependBoundaryPlan_run (c : Cell n) (plan : ChartBoundaryPlan n) :
    (prependBoundaryPlan c plan).run = plan.run.bind (fun p => .ret (c :: p.1, p.2)) := by
  cases plan with
  | inl p =>
    cases p
    rfl
  | inr f =>
    simp only [prependBoundaryPlan, ChartBoundaryPlan.run, bind_assoc, Dialogue.bind]
    rfl

theorem chartBoundaryPlan_run (C : List (Cell n)) (x : ℝ) :
    (chartBoundaryPlan C x).run = separate C x := by
  induction C generalizing x with
  | nil => rfl
  | cons c tail ih =>
    simp only [chartBoundaryPlan, separate]
    split
    · rfl
    · rw [prependBoundaryPlan_run, ih]

/-! ## Measurable replay of the priced sample -/

open Cake.NearCubic.Dialogue

private theorem borel_sumElim {U V Y : Type*}
    [MeasurableSpace U] [MeasurableSpace V] [MeasurableSpace Y]
    {d : U → Dialogue (Fin n) Y} {e : V → Dialogue (Fin n) Y}
    (hd : BorelFamily d) (he : BorelFamily e) :
    BorelFamily (fun z : U ⊕ V => z.elim d e) := by
  intro s k
  let distribute := MeasurableEquiv.sumProdDistrib U V AnswerTape
  convert ((hd s k).sumElim (he s k)).comp distribute.measurable using 1
  ext p
  rcases p with ⟨a | b, tape⟩ <;> rfl

theorem borel_chartMarkPlan_run : BorelFamily (ChartMarkPlan.run (n := n)) := by
  have left : BorelFamily (fun x : ℝ => Dialogue.ret (ι := Fin n) x) :=
    BorelFamily.ret measurable_id
  have right : BorelFamily (fun p : ℝ × Request (Fin n) =>
      Dialogue.ask p.2.query (fun r => .ret (p.1 + cutReplyCoordinate r))) :=
    BorelFamily.ask measurable_snd (BorelFamily.ret
      (measurable_fst.fst.add (measurable_cutReplyCoordinate.comp measurable_snd)))
  have eq : ChartMarkPlan.run (n := n) = fun z =>
      z.elim (fun x => Dialogue.ret x)
        (fun p => Dialogue.ask p.2.query (fun r => .ret (p.1 + cutReplyCoordinate r))) := by
    funext z
    rcases z with _ | ⟨_, _⟩ <;> rfl
  rw [eq]
  exact borel_sumElim left right

theorem borel_chartMark (i : Fin n) : BorelFamily (fun p : List (Cell n) × ℝ => mark i p.1 p.2) := by
  simpa only [Function.comp_def, chartMarkPlan_run] using
    borel_chartMarkPlan_run.comp (measurable_chartMarkPlan i)

theorem borel_readPrefix_singleton (i : Fin n) :
    BorelFamily (fun p : Cell n × ℝ => readPrefix i [p.1] p.2) := by
  have here : BorelFamily (fun p : Cell n × ℝ =>
      Dialogue.ask (boundaryEvalRequest i p.1 p.2).query (fun r => .ret (evalReplyValue r))) :=
    BorelFamily.ask (measurable_boundaryEvalRequest i)
      (BorelFamily.ret (measurable_evalReplyValue.comp measurable_snd))
  have later : BorelFamily (fun p : Cell n × ℝ => Dialogue.ret (ι := Fin n) (p.1.mass i)) :=
    BorelFamily.ret ((measurable_cell_mass i).comp measurable_fst)
  have both := BorelFamily.ite (S := {p : Cell n × ℝ | p.2 < 2})
    (measurableSet_lt measurable_snd measurable_const) here later
  have eq : (fun p : Cell n × ℝ => readPrefix i [p.1] p.2) =
      (fun p => if p ∈ {p : Cell n × ℝ | p.2 < 2} then
        Dialogue.ask (boundaryEvalRequest i p.1 p.2).query (fun r => .ret (evalReplyValue r))
        else .ret (p.1.mass i)) := by
    funext p
    by_cases h : p.2 < 2
    · simp only [Set.mem_setOf_eq, if_pos h]
      exact boundaryEvalRequest_readPrefix i p.1 h
    · simp [readPrefix, h, Dialogue.bind]
  rw [eq]
  exact both

theorem borel_from_list_prod {ι Y : Type*} [MeasurableSpace ι] [MeasurableSpace A]
    [MeasurableSpace B] [MeasurableSpace Y] {d : List A × B → Dialogue ι Y}
    (sections : ∀ k, BorelFamily (fun p : (Fin k → A) × B => d (List.ofFn p.1, p.2))) :
    BorelFamily d := by
  intro s k
  have rearranged : Measurable (fun p : List A × (B × AnswerTape) =>
      ((d (p.1, p.2.1)).replay p.2.2 s k).observation) := by
    apply measurable_from_list_prod
    intro m
    exact (sections m s k).comp ((measurable_fst.prodMk measurable_snd.fst).prodMk measurable_snd.snd)
  exact rearranged.comp (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd))

theorem borel_chartReadPrefix (i : Fin n) :
    BorelFamily (fun p : List (Cell n) × ℝ => readPrefix i p.1 p.2) := by
  classical
  apply borel_from_list_prod
  intro k
  induction k with
  | zero => simpa only [List.ofFn_zero, readPrefix] using BorelFamily.ret measurable_const
  | succ k ih =>
    let Input := (Fin (k + 1) → Cell n) × ℝ
    have head : Measurable (fun p : Input => p.1 0) := (measurable_pi_apply _).comp measurable_fst
    have tail : Measurable (fun p : Input => fun j : Fin k => p.1 j.succ) :=
      measurable_pi_lambda _ fun j => (measurable_pi_apply j.succ).comp measurable_fst
    have shift : Measurable (fun p : Input => p.2 - 2) := measurable_snd.sub measurable_const
    have localRead : BorelFamily (fun p : Input =>
        Dialogue.ask (boundaryEvalRequest i (p.1 0) p.2).query (fun r => .ret (evalReplyValue r))) :=
      BorelFamily.ask ((measurable_boundaryEvalRequest i).comp (head.prodMk measurable_snd))
        (BorelFamily.ret (measurable_evalReplyValue.comp measurable_snd))
    have recurse : BorelFamily (fun p : Input => readPrefix i (List.ofFn (fun j => p.1 j.succ)) (p.2 - 2)) :=
      ih.comp (tail.prodMk shift)
    have liftedMass : Measurable (fun p : Input × ℝ => (p.1.1 0).mass i + p.2) :=
      ((measurable_cell_mass i).comp (head.comp measurable_fst)).add measurable_snd
    have later := recurse.bind (f := fun p x => Dialogue.ret ((p.1 0).mass i + x))
      (BorelFamily.ret liftedMass)
    have both := BorelFamily.ite (S := {p : Input | p.2 < 2})
      (measurableSet_lt measurable_snd measurable_const) localRead later
    have eq : (fun p : Input => readPrefix i (List.ofFn p.1) p.2) =
        (fun p => if p ∈ {p : Input | p.2 < 2} then
          Dialogue.ask (boundaryEvalRequest i (p.1 0) p.2).query (fun r => .ret (evalReplyValue r))
          else (readPrefix i (List.ofFn (fun j => p.1 j.succ)) (p.2 - 2)).bind
            (fun x => .ret ((p.1 0).mass i + x))) := by
      funext p
      by_cases h : p.2 < 2
      · simp only [List.ofFn_succ, Set.mem_setOf_eq, if_pos h, readPrefix]
        dsimp [boundaryEvalRequest, Request.query]
        congr 1
        funext r
        cases r <;> rfl
      · simp only [List.ofFn_succ, Set.mem_setOf_eq, if_neg h, readPrefix]
    rw [eq]
    exact both

theorem measurable_fin_cons [MeasurableSpace A] (k : ℕ) :
    Measurable (fun p : A × (Fin k → A) => @Fin.cons k (fun _ => A) p.1 p.2) := by
  apply measurable_pi_lambda
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · simpa only [Fin.cons_zero] using measurable_fst
  · simpa only [Fin.cons_succ, Function.comp_def] using (measurable_pi_apply j).comp measurable_snd

theorem borel_gather {Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    (m : ℕ) (f : X → Fin m → Dialogue (Fin n) Y)
    (each : ∀ i, BorelFamily (fun p => f p i)) :
    BorelFamily (fun p => Dialogue.gather m (f p)) := by
  induction m with
  | zero => exact BorelFamily.ret measurable_const
  | succ m ih =>
    have rest := ih (fun p j => f p j.succ) (fun j => each j.succ)
    have afterHead : BorelFamily (fun p : X × Y => Dialogue.gather m (fun j => f p.1 j.succ)) :=
      rest.comp measurable_fst
    have assemble : BorelFamily (fun q : (X × Y) × (Fin m → Y) =>
        Dialogue.ret (ι := Fin n) (@Fin.cons m (fun _ => Y) q.1.2 q.2)) :=
      BorelFamily.ret ((measurable_fin_cons m).comp (measurable_fst.snd.prodMk measurable_snd))
    exact (each 0).bind (afterHead.bind assemble)

theorem borel_chartBoundaryPlan_run : BorelFamily (ChartBoundaryPlan.run (n := n)) := by
  have left : BorelFamily (fun p : List (Cell n) × List (Cell n) => Dialogue.ret (ι := Fin n) p) :=
    BorelFamily.ret measurable_id
  have readings : BorelFamily (fun f : ChartBoundaryFrame n =>
      Dialogue.gather n (fun i => readPrefix i [f.cell] f.localPoint)) :=
    borel_gather n _ (fun i => (borel_readPrefix_singleton i).comp
      (measurable_boundary_cell.prodMk measurable_boundary_local))
  have combine : BorelFamily (fun p : ChartBoundaryFrame n × (Fin n → ℝ) =>
      Dialogue.ret (ι := Fin n) (p.1.finish p.2)) :=
    BorelFamily.ret measurable_boundary_finish
  have right := BorelFamily.bind (f := fun p x => Dialogue.ret (ι := Fin n) (p.finish x)) readings combine
  have eq : ChartBoundaryPlan.run (n := n) = fun z =>
      z.elim Dialogue.ret (fun f =>
        (Dialogue.gather n (fun i => readPrefix i [f.cell] f.localPoint)).bind fun reads => .ret (f.finish reads)) := by
    funext z
    cases z <;> rfl
  rw [eq]
  exact borel_sumElim left right

theorem borel_chartSeparate :
    BorelFamily (fun p : List (Cell n) × ℝ => separate p.1 p.2) := by
  simpa only [Function.comp_def, chartBoundaryPlan_run] using
    borel_chartBoundaryPlan_run.comp (measurable_chartBoundaryPlan (n := n))

theorem borel_pricedChartSample (i : Fin n) :
    BorelFamily (fun p : List (Cell n) × UnitPoint => pricedChartSample i p.1 p.2) := by
  let Input := List (Cell n) × UnitPoint
  let amount (p : Input) := p.2.val * total i p.1
  have ha : Measurable amount :=
    (measurable_subtype_coe.comp measurable_snd).mul ((measurable_chart_total i).comp measurable_fst)
  have markBorel : BorelFamily (fun p : Input => mark i p.1 (amount p)) :=
    (borel_chartMark i).comp (measurable_fst.prodMk ha)
  let point (p : Input × ℝ) := min p.2 (virtualChartLayout p.1.1).length
  have lengthMeas : Measurable (fun C : List (Cell n) => (virtualChartLayout C).length) :=
    (measurable_of_countable (fun k : ℕ => 2 * (k : ℝ))).comp measurable_list_length
  have pointMeas : Measurable point := measurable_snd.min (lengthMeas.comp measurable_fst.fst)
  have splitBorel : BorelFamily (fun p : Input × ℝ => separate p.1.1 (point p)) :=
    borel_chartSeparate.comp (measurable_fst.fst.prodMk pointMeas)
  have returnBorel : BorelFamily (fun p : (Input × ℝ) × (List (Cell n) × List (Cell n)) =>
      Dialogue.ret (ι := Fin n) (PricedChartSample.mk (point p.1) p.2)) :=
    BorelFamily.ret (measurable_sample_mk (pointMeas.comp measurable_fst) measurable_snd)
  exact markBorel.bind (splitBorel.bind returnBorel)

theorem borel_pricedChartSamples {m : ℕ} (i : Fin n) :
    BorelFamily (fun p : List (Cell n) × (Fin m → UnitPoint) => pricedChartSamples i p.1 p.2) :=
  borel_gather m _ (fun j => (borel_pricedChartSample i).comp
    (measurable_fst.prodMk ((measurable_pi_apply j).comp measurable_snd)))

end
end Cake.Cubic
