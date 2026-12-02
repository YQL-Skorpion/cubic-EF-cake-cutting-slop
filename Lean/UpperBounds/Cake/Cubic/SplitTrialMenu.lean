import Cake.Cubic.SplitTrialForcing
import Cake.Cubic.TrainMenusSelectionCompact

/-! Use the disjoint pieces of the disagreement scan as singleton groups
in a centered menu. A remaining group forces a positive utility and
therefore a bilateral split. -/

namespace Cake.Cubic

open NearCubic NearCubic.Physical Credits
open scoped BigOperators Classical
noncomputable section

variable {n : ℕ}

def forcingFeature (pieces : List (List (Cell n))) (g : Fin n) : List (Cell n) :=
  pieces.tail[g.val]?.getD []

theorem forcingFeature_mem (pieces : List (List (Cell n))) (len : pieces.length = n + 1)
    (g : Fin n) : forcingFeature pieces g ∈ pieces.tail := by
  have hb : g.val < pieces.tail.length := by
    rw [List.length_tail, len]
    omega
  simpa [forcingFeature, List.getElem?_eq_getElem hb] using List.getElem_mem hb

theorem forcingFeature_list (pieces : List (List (Cell n))) (len : pieces.length = n + 1) :
    List.ofFn (forcingFeature pieces) = pieces.tail := by
  have hl : pieces.tail.length = n := by rw [List.length_tail, len]; omega
  apply List.ext_getElem (by simp [hl])
  intro j hleft hright
  simp [forcingFeature, List.getElem?_eq_getElem hright]

def forcingOffer (g : Fin n) : Finset (Fin n) := {g}

def forcingTable (scale : Fin n → ℝ) (pieces : List (List (Cell n))) (i g : Fin n) : ℝ :=
  scale i * total i (forcingFeature pieces g)

structure ForcingAward (n : ℕ) where
  high : Finset (Fin n)
  feature : Fin n → Option (Fin n)
  credits : Fin n → ℝ

def chooseForcingAward (scale : Fin n → ℝ) (center : Fin n) (u : ℝ)
    (pieces : List (List (Cell n))) : Option (ForcingAward n) :=
  if h : 0 ≤ u ∧ ∀ i g, 0 ≤ forcingTable scale pieces i g ∧ forcingTable scale pieces i g ≤ u then
    let M := CenterRound.chooseRound (forcingTable scale pieces) forcingOffer center u Finset.univ
      h.1 (fun i _g f _ => h.2 i f)
    if hp : 0 < M.height then
      let threshold := selectedThreshold_spec (M.height, M.utility) center M.utility_center hp
      let T := M.thresholdAt M.height_attained threshold.1 threshold.2.1 threshold.2.2
      some ⟨T.high, fun i => if i ∈ T.high then M.feature i else none, T.credit⟩
    else none
  else none

namespace ForcingAward

def allocated (A : ForcingAward n) (pieces : List (List (Cell n))) (i : Fin n) : List (Cell n) :=
  (A.feature i).elim [] (forcingFeature pieces)

def selected (A : ForcingAward n) : Finset (Fin n) :=
  Finset.univ.biUnion fun i => (A.feature i).toFinset

def leftover (A : ForcingAward n) (pieces : List (List (Cell n))) : List (Cell n) :=
  pieces.headD [] ++ ((Finset.univ \ A.selected).toList.map (forcingFeature pieces)).flatten

def chartTable (A : ForcingAward n) (scale : Fin n → ℝ) (pieces : List (List (Cell n)))
    (i j : Fin n) : ℝ := scale i * total i (A.allocated pieces j)

theorem chartTable_eq (A : ForcingAward n) (scale : Fin n → ℝ) (pieces : List (List (Cell n)))
    (i j : Fin n) : A.chartTable scale pieces i j =
      featureValue (forcingTable scale pieces) i (A.feature j) := by
  cases h : A.feature j <;> simp [chartTable, allocated, featureValue, h, forcingTable, total]

end ForcingAward

structure ForcingAwardPost (v : Fin n → Valuation) (scale : Fin n → ℝ)
    (owner center : Fin n) (C : List (Cell n)) (u : ℝ)
    (pieces : List (List (Cell n))) (A : ForcingAward n) : Prop where
  high_nonempty : A.high.Nonempty
  center_low : center ∉ A.high
  distinct : ∀ i j g, A.feature i = some g → A.feature j = some g → i = j
  awards_sound : ∀ i, Sound v (A.allocated pieces i)
  leftover_sound : Sound v (A.leftover pieces)
  credit_bounds : ∀ i, 0 ≤ A.credits i ∧ A.credits i ≤ u
  comparison : Supports (A.chartTable scale pieces) A.credits
    (fun i j => if (i ∈ A.high ↔ j ∈ A.high) then 0
      else forcingGap scale owner center C / (2 * (n : ℝ)))
  conservation : ∀ (B : Type) [AddCommMonoid B] (w : Content B),
    (∑ i, w.cells (A.allocated pieces i)) + w.cells (A.leftover pieces) = w.cells C

private theorem cells_flatten_eq_sum {B : Type} [AddCommMonoid B] (w : Content B)
    (pieces : List (List (Cell n))) :
    w.cells pieces.flatten = (pieces.map w.cells).sum := by
  induction pieces with
  | nil => rfl
  | cons x xs ih => simp [List.flatten_cons, Content.cells_append, ih]

private theorem award_leftover_sound (v : Fin n → Valuation) (A : ForcingAward n)
    (pieces : List (List (Cell n))) (len : pieces.length = n + 1)
    (ledger : ∀ B ∈ pieces, Sound v B) : Sound v (A.leftover pieces) := by
  intro c hc i
  rw [ForcingAward.leftover, List.mem_append] at hc
  rcases hc with head | rest
  · cases pieces with
    | nil => simp at head
    | cons B Bs => exact ledger B (by simp) c head i
  · obtain ⟨B, hB, hc⟩ := List.mem_flatten.mp rest
    obtain ⟨p, _, rfl⟩ := List.mem_map.mp hB
    exact ledger _ (List.mem_of_mem_tail (forcingFeature_mem pieces len p)) c hc i

private theorem award_conservation (A : ForcingAward n) (pieces : List (List (Cell n)))
    (len : pieces.length = n + 1)
    (unique : ∀ i j g, A.feature i = some g → A.feature j = some g → i = j)
    {B : Type} [AddCommMonoid B] (w : Content B) :
    (∑ i, w.cells (A.allocated pieces i)) + w.cells (A.leftover pieces) = w.cells pieces.flatten := by
  classical
  let f := fun g : Fin n => w.cells (forcingFeature pieces g)
  have hd : Set.PairwiseDisjoint (Finset.univ : Finset (Fin n)) (fun i => (A.feature i).toFinset) := by
    intro i _ j _ hne
    apply Finset.disjoint_left.mpr
    intro g hi hj
    exact hne (unique i j g (by simpa using hi) (by simpa using hj))
  have picked : (∑ i, w.cells (A.allocated pieces i)) = ∑ g ∈ A.selected, f g := by
    rw [ForcingAward.selected, Finset.sum_biUnion hd]
    apply Finset.sum_congr rfl
    intro i _
    cases he : A.feature i <;> simp [f, ForcingAward.allocated, he]
  have left : w.cells (A.leftover pieces) =
      w.cells (pieces.headD []) + ∑ g ∈ Finset.univ \ A.selected, f g := by
    rw [ForcingAward.leftover, Content.cells_append, cells_flatten_eq_sum, List.map_map]
    simp [f, Function.comp_def, Finset.sum_map_toList]
  have tailTotal : (∑ g, f g) = w.cells pieces.tail.flatten := by
    rw [← forcingFeature_list pieces len, Content.cells_collect]
  have split : (∑ g ∈ A.selected, f g) + (∑ g ∈ Finset.univ \ A.selected, f g) = ∑ g, f g := by
    rw [add_comm, Finset.sum_sdiff (Finset.subset_univ _)]
  rw [picked, left, ← add_left_comm, split, tailTotal]
  cases pieces <;> simp [List.flatten_cons, Content.cells_append]

/-- Every agent is offered the singleton group corresponding to each
piece. There are as many groups as agents and the center cannot occupy
one, so one unmatched piece forces the advertised positive margin. -/
theorem chooseForcingAward_checked (v : Fin n → Valuation) (scale : Fin n → ℝ)
    (owner center : Fin n) (C : List (Cell n)) (u : ℝ) (pieces : List (List (Cell n)))
    (post : ForcingPiecesPost v scale owner center C u pieces)
    (pos : 0 < forcingGap scale owner center C) :
    ∃ A, chooseForcingAward scale center u pieces = some A ∧
      ForcingAwardPost v scale owner center C u pieces A := by
  let values := forcingTable scale pieces
  have hb (i g : Fin n) : 0 ≤ values i g ∧ values i g ≤ u :=
    post.small i _ (List.mem_of_mem_tail (forcingFeature_mem pieces post.count g))
  have hu := (hb owner center).1.trans (hb owner center).2
  unfold chooseForcingAward
  rw [dif_pos (show 0 ≤ u ∧ ∀ i g, 0 ≤ values i g ∧ values i g ≤ u from ⟨hu, hb⟩)]
  let M : CenterRound values forcingOffer center u Finset.univ :=
    CenterRound.chooseRound values forcingOffer center u Finset.univ hu (fun i g f _ => hb i f)
  have remaining : M.remaining.Nonempty := by
    apply Finset.card_pos.mp
    have hs := @Finset.card_sdiff_add_card_eq_card (Fin n) _ _ (Classical.decEq _) M.retired_subset
    change M.remaining.card + M.retired.card = (Finset.univ : Finset (Fin n)).card at hs
    have bounds := M.retire_count
    rw [Fintype.card_fin] at bounds
    rw [Finset.card_univ, Fintype.card_fin] at hs
    have hn := Nat.zero_lt_of_lt center.isLt
    omega
  obtain ⟨g, survive⟩ := remaining
  have hdiff := post.signed _ (forcingFeature_mem pieces post.count g)
  have hutil : forcingGap scale owner center C ≤ M.utility owner :=
    hdiff.trans (M.survivor_feature_le survive owner (by simp [forcingOffer]))
  have hp : 0 < M.height := pos.trans_le (hutil.trans (M.utility_le_height owner))
  change (∃ A, (if hh : 0 < M.height then _ else none) = some A ∧ _) -- expose the finite positive-height branch
  rw [dif_pos hp]
  let cert := selectedThreshold_spec (M.height, M.utility) center M.utility_center hp
  let Q := M.thresholdAt M.height_attained cert.1 cert.2.1 cert.2.2
  let A : ForcingAward n := ⟨Q.high, fun i => if i ∈ Q.high then M.feature i else none, Q.credit⟩
  have assigned (i : Fin n) (g : Fin n) (hi : A.feature i = some g) : M.assignedGroup i = some g := by
    by_cases h : i ∈ Q.high
    · change (if i ∈ Q.high then M.feature i else none) = some g at hi
      rw [if_pos h] at hi
      obtain ⟨j, hj, hg⟩ := M.offered i g hi
      have he : j.val = g := by simpa [forcingOffer, eq_comm] using hg
      simp [CenterRound.assignedGroup, hj, he]
    · simp [A, h] at hi
  have unique (i j g : Fin n) (hi : A.feature i = some g) (hj : A.feature j = some g) : i = j := by
    have get (j : Fin n) (hj : M.assignedGroup j = some g) :
        M.group j = some ⟨g, Finset.mem_univ g⟩ := by
      cases he : M.group j with
      | none => simp [CenterRound.assignedGroup, he] at hj
      | some g' =>
        have heq : g'.val = g := by simpa [CenterRound.assignedGroup, he] using hj
        congr
        exact Subtype.ext heq
    exact M.group_unique i j _ (get i (assigned i g hi)) (get j (assigned j g hj))
  refine ⟨A, rfl, ⟨Q.high_nonempty, Q.center_low, unique, ?_, award_leftover_sound v A pieces post.count post.sound,
    Q.bounded, ?_, ?_⟩⟩
  · intro i
    cases hs : A.feature i with
    | none => simp [ForcingAward.allocated, hs, Sound]
    | some g =>
      simpa [ForcingAward.allocated, hs] using
        post.sound _ (List.mem_of_mem_tail (forcingFeature_mem pieces post.count g))
  · intro i j
    have hcomp := thresholdMenu_supports Q i j
    have height := hutil.trans (M.utility_le_height owner)
    have hsize : (Fintype.card (Fin n) : ℝ) = (n : ℝ) := by simp
    have diminish : forcingGap scale owner center C / (2 * (n : ℝ)) ≤
        M.height / (2 * (Fintype.card (Fin n) : ℝ)) := by
      rw [hsize]
      exact div_le_div_of_nonneg_right height (by positivity)
    rw [hsize] at diminish
    simp only [ForcingAward.chartTable_eq]
    change Q.credit j - Q.credit i +
        (if (i ∈ Q.high ↔ j ∈ Q.high) then 0 else forcingGap scale owner center C / (2 * (n : ℝ))) ≤ _
    by_cases hi : i ∈ Q.high <;> by_cases hj : j ∈ Q.high <;>
      simp [A, values, hi, hj] at hcomp ⊢
    · exact hcomp
    · exact (add_le_add_right diminish _).trans hcomp
    · exact (add_le_add_right diminish _).trans hcomp
    · exact hcomp
  · intro B _ w
    exact (award_conservation A pieces post.count unique w).trans (post.conserves B w)

def forcingMenuDialogue (scale : Fin n → ℝ) (owner center : Fin n) (C : List (Cell n)) (u : ℝ) :
    Dialogue (Fin n) (List (List (Cell n)) × Option (ForcingAward n)) :=
  (forcingPiecesDialogue scale owner center C).bind fun pieces =>
    .ret (pieces, chooseForcingAward scale center u pieces)

theorem forcingMenuDialogue_checked (v : Fin n → Valuation) (scale : Fin n → ℝ)
    (owner center : Fin n) (C : List (Cell n)) (ledger : Sound v C) (u : ℝ)
    (positive : ∀ i, 0 < scale i) (gap : 0 < scale owner * total owner C - scale center * total center C)
    (cap : ∀ i, scale i * total i C ≤ u) :
    Dialogue.Checked v
      (fun out : List (List (Cell n)) × Option (ForcingAward n) =>
        ∃ A, out.2 = some A ∧ ForcingAwardPost v scale owner center C u out.1 A)
      (forcingQueryCharge scale owner center C) (forcingMenuDialogue scale owner center C u) := by
  unfold forcingMenuDialogue
  simpa only [Nat.add_zero] using
    (forcingPiecesDialogue_checked v scale owner center C ledger u positive gap cap).bind
      (fun pieces => .ret (pieces, chooseForcingAward scale center u pieces))
      (p' := fun out => ∃ A, out.2 = some A ∧ ForcingAwardPost v scale owner center C u out.1 A) (n := 0)
      (fun pieces post => .ret (chooseForcingAward_checked v scale owner center C u pieces post
        (div_pos gap (mul_pos (by norm_num) (Nat.cast_pos.mpr (Nat.zero_lt_of_lt owner.isLt))))))

end
end Cake.Cubic
