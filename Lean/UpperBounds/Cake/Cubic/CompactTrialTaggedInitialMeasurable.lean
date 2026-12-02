import Cake.Cubic.CompactTrialTaggedMeasurable
import Cake.Cubic.CompactTrialTaggedInitial
import Mathlib.Data.List.Indexes
import Batteries.Tactic.OpenPrivate

/-! The source-parent tags used in compact cut and retry phases are
obtained measurably from the cached coupon fragment ancestry. -/

namespace Cake.Cubic

open NearCubic NearCubic.Physical MeasureTheory
open scoped Classical
noncomputable section

open private tagParentFrom from Cake.Cubic.CompactTrialTaggedSplit

variable {k : ℕ}

private theorem measurable_tagParentFrom : Measurable (fun p : List (Cell k) × (List (Cell k) × List (Cell k)) =>
    tagParentFrom p.2.1 p.2.2 p.1) := by
  apply measurable_from_list_prod
  intro j
  induction j with
  | zero => simpa only [List.ofFn_zero, tagParentFrom] using measurable_const
  | succ j ih =>
    let Input := (Fin (j+1) → Cell k) × (List (Cell k) × List (Cell k))
    have head : Measurable (fun p : Input => p.1 0) := (measurable_pi_apply _).comp measurable_fst
    have rawTail : Measurable (fun p : Input => fun l : Fin j => p.1 l.succ) :=
      measurable_pi_lambda _ fun l => (measurable_pi_apply l.succ).comp measurable_fst
    have here : Measurable (fun p : Input => TaggedParentCell.mk (p.1 0) p.2.1 p.2.2.length
        (fun i => total i p.2.2)) := measurable_tag_mk head measurable_snd.fst
      (measurable_list_length.comp measurable_snd.snd)
      (measurable_pi_lambda _ fun i => (measurable_chart_total i).comp measurable_snd.snd)
    have one : Measurable (fun p : Input => [p.1 0]) :=
      measurable_list_cons.comp (head.prodMk (measurable_const (a := ([] : List (Cell k)))))
    have prefixNext : Measurable (fun p : Input => p.2.2 ++ [p.1 0]) :=
      measurable_list_append.comp (measurable_snd.snd.prodMk one)
    have rest := ih.comp (rawTail.prodMk (measurable_snd.fst.prodMk prefixNext))
    simpa only [List.ofFn_succ, tagParentFrom, Function.comp_def] using measurable_list_cons.comp (here.prodMk rest)

theorem measurable_tagWholeParent : Measurable (tagWholeParent (k := k)) :=
  measurable_tagParentFrom.comp (measurable_id.prodMk (measurable_id.prodMk measurable_const))

theorem measurable_list_indexOption {X : Type*} [MeasurableSpace X] :
    Measurable (fun p : List X × ℕ => p.1[p.2]?) := by
  apply measurable_from_prod_countable_left
  intro j
  change Measurable (fun xs : List X => xs[j]?)
  apply measurable_from_list
  intro k
  by_cases h : j < k
  · simpa only [List.getElem?_ofFn, dif_pos h, Function.comp_def] using
      measurable_option_some.comp (measurable_pi_apply (⟨j,h⟩ : Fin k))
  · simpa only [List.getElem?_ofFn, dif_neg h] using measurable_const

theorem measurable_list_mapIdx_with {P X Y : Type*} [MeasurableSpace P] [MeasurableSpace X] [MeasurableSpace Y]
    {f : ℕ → P × X → Y} (hf : ∀ j, Measurable (f j)) :
    Measurable (fun p : List X × P => p.1.mapIdx (fun j x => f j (p.2,x))) := by
  apply measurable_from_list_prod
  intro k
  have eq (p : (Fin k → X) × P) : (List.ofFn p.1).mapIdx (fun j x => f j (p.2,x)) =
      List.ofFn (fun j : Fin k => f j.val (p.2,p.1 j)) := by
    apply List.ext_getElem (by simp)
    intro j hj h'
    simp
  simp_rw [eq]
  exact (measurable_list_ofFn k).comp (measurable_pi_lambda _ fun j =>
    (hf j.val).comp (measurable_snd.prodMk ((measurable_pi_apply j).comp measurable_fst)))

instance : MeasurableSpace CompactParentPortion := ⊤
instance : MeasurableSingletonClass CompactParentPortion := ⟨fun _ => trivial⟩

private def fragmentCoordinates (f : CompactParentFragment k) : List (Cell k) × (List (Cell k) × CompactParentPortion) :=
  (f.original,f.piece,f.portion)

instance : MeasurableSpace (CompactParentFragment k) := MeasurableSpace.comap fragmentCoordinates inferInstance

theorem measurable_fragment_original : Measurable (CompactParentFragment.original : CompactParentFragment k → _) :=
  measurable_fst.comp (comap_measurable fragmentCoordinates)

theorem measurable_fragment_piece : Measurable (CompactParentFragment.piece : CompactParentFragment k → _) :=
  measurable_snd.fst.comp (comap_measurable fragmentCoordinates)

theorem measurable_fragment_portion : Measurable (CompactParentFragment.portion : CompactParentFragment k → _) :=
  measurable_snd.snd.comp (comap_measurable fragmentCoordinates)

theorem measurable_fragment_mk {P : Type*} [MeasurableSpace P] {original piece : P → List (Cell k)}
    {portion : P → CompactParentPortion} (ho : Measurable original) (hp : Measurable piece) (hr : Measurable portion) :
    Measurable (fun p => CompactParentFragment.mk (original p) (piece p) (portion p)) :=
  measurable_comap_iff.mpr (ho.prodMk (hp.prodMk hr))

theorem measurable_fragment_slot (j : ℕ) : Measurable (fun f : CompactParentFragment k => f.originalSlot j) := by
  classical
  have total : Measurable (fun f : CompactParentFragment k => f.original.length-f.piece.length+j) :=
    (measurable_of_countable (fun p : ℕ × ℕ => p.1-p.2+j)).comp
      ((measurable_list_length.comp measurable_fragment_original).prodMk
        (measurable_list_length.comp measurable_fragment_piece))
  have suffix : MeasurableSet {f : CompactParentFragment k | f.portion = .suffix} :=
    measurable_fragment_portion (measurableSet_singleton _)
  have both := @Measurable.ite _ _ _ _ _ _ (fun f : CompactParentFragment k => f.portion = .suffix)
    (fun _ => inferInstance) suffix total (measurable_const (a := j))
  convert both using 1
  funext f
  rcases f with ⟨_, _, side⟩
  cases side <;> simp [CompactParentFragment.originalSlot]

theorem measurable_fragment_tagged : Measurable (CompactParentFragment.tagged : CompactParentFragment k → _) := by
  classical
  let Input := CompactParentFragment k × Cell k
  let tags (j : ℕ) (p : Input) :=
    let old := (tagWholeParent p.1.original)[p.1.originalSlot j]?.getD ⟨p.2,p.1.original,0,fun _ => 0⟩
    match p.1.portion with
    | .whole | .prefix => old.leftChild p.2
    | .suffix => old.rightChild p.2
  have measured (j : ℕ) : Measurable (tags j) := by
    have fallback : Measurable (fun p : Input => (⟨p.2,p.1.original,0,fun _ => 0⟩ : TaggedParentCell k)) :=
      measurable_tag_mk measurable_snd (measurable_fragment_original.comp measurable_fst) measurable_const measurable_const
    have atSlot : Measurable (fun p : Input => (tagWholeParent p.1.original)[p.1.originalSlot j]?) :=
      measurable_list_indexOption.comp ((measurable_tagWholeParent.comp
        (measurable_fragment_original.comp measurable_fst)).prodMk ((measurable_fragment_slot j).comp measurable_fst))
    have picked : Measurable (fun p : Input =>
        (tagWholeParent p.1.original)[p.1.originalSlot j]?.getD ⟨p.2,p.1.original,0,fun _ => 0⟩) := by
      have casesM := (measurable_option_elim_with measurable_snd measurable_id).comp (fallback.prodMk atSlot)
      convert casesM using 1
      funext p
      simp only [Function.comp_apply, id_eq]
      cases (tagWholeParent p.1.original)[p.1.originalSlot j]? <;> rfl
    have yes := measurable_rightChild.comp (picked.prodMk measurable_snd)
    have no := measurable_leftChild.comp (picked.prodMk measurable_snd)
    have test : MeasurableSet {p : Input | p.1.portion = .suffix} :=
      (measurable_fragment_portion.comp measurable_fst) (measurableSet_singleton _)
    have both := @Measurable.ite _ _ _ _ _ _ (fun p : Input => p.1.portion = .suffix)
      (fun _ => inferInstance) test yes no
    convert both using 1
    funext p
    rcases p with ⟨⟨_, _, side⟩, _⟩
    cases side <;> simp [tags]
  exact (measurable_list_mapIdx_with measured).comp (measurable_fragment_piece.prodMk measurable_id)

end
end Cake.Cubic
