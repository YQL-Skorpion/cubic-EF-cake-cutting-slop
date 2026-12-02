import Cake.Cubic.CertificateMenuBridge
import Cake.Cubic.TrainMenusSelection
import Mathlib.Data.Finset.Option

/-! A center repeatedly chooses a menu from its current stock. Every matched
group is retired, including a match whose chosen feature is empty. After the
last retirement, a finite maximum of the surviving offered discrepancies is
both a certificate for the samples and a simultaneous margin of every menu. -/

namespace Cake.Cubic

open Credits Finset
open scoped BigOperators Classical

noncomputable section

variable {I G F : Type*}

/-- A menu offered only the eligible groups, with all its group labels
interpreted as members of the entering stock. -/
abbrev CenterRound (v : I → F → ℝ) (offer : G → Finset F) (h : I) (b : ℝ) (live : Finset G) :=
  CenteredMenu v (fun g : live => offer g.val) h b

namespace CenterRound

variable {v : I → F → ℝ} {offer : G → Finset F} {h : I} {b : ℝ} {live : Finset G}

/-- The original physical group label, before restriction to eligible groups. -/
def assignedGroup (M : CenterRound v offer h b live) (i : I) : Option G :=
  (M.group i).map Subtype.val

variable [Fintype I]

def retired (M : CenterRound v offer h b live) : Finset G :=
  (Finset.univ.erase h).biUnion (fun i => (M.assignedGroup i).toFinset)

theorem mem_retired_iff (M : CenterRound v offer h b live) (g : G) :
    g ∈ M.retired ↔ ∃ i, M.assignedGroup i = some g := by
  classical
  constructor
  · intro hg
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hg
    exact ⟨i, by simpa [Option.mem_toFinset] using hi⟩
  · rintro ⟨i, hi⟩
    have hne : i ≠ h := by
      intro he
      subst i
      simp [assignedGroup, M.center_group] at hi
    exact Finset.mem_biUnion.mpr ⟨i, by simp [hne], by simp [hi]⟩

theorem retired_subset (M : CenterRound v offer h b live) : M.retired ⊆ live := by
  intro g hg
  obtain ⟨i, hi⟩ := (M.mem_retired_iff g).mp hg
  cases he : M.group i with
  | none => simp [assignedGroup, he] at hi
  | some j =>
    have hj : j.val = g := by simpa [assignedGroup, he] using hi
    exact hj ▸ j.property

theorem retire_count (M : CenterRound v offer h b live) : M.retired.card ≤ Fintype.card I - 1 := by
  calc
    _ ≤ ∑ i ∈ Finset.univ.erase h, (M.assignedGroup i).toFinset.card := Finset.card_biUnion_le
    _ ≤ ∑ _ ∈ Finset.univ.erase h, 1 := Finset.sum_le_sum fun i _ => by
      cases M.assignedGroup i <;> simp
    _ = _ := by simp [Finset.card_erase_of_mem (Finset.mem_univ h)]

def remaining (M : CenterRound v offer h b live) : Finset G := live \ M.retired

theorem remaining_subset (M : CenterRound v offer h b live) : M.remaining ⊆ live :=
  Finset.sdiff_subset

theorem unassigned (M : CenterRound v offer h b live) {g : G} (hg : g ∈ M.remaining) :
    ∀ i, M.assignedGroup i ≠ some g := by
  intro i hi
  exact (Finset.mem_sdiff.mp hg).2 ((M.mem_retired_iff g).mpr ⟨i, hi⟩)

/-- Any feature still offered in a surviving group is certified by this
round's own numerical utility over its center. -/
theorem survivor_feature_le (M : CenterRound v offer h b live) {g : G} (hg : g ∈ M.remaining)
    (i : I) {f : F} (hf : f ∈ offer g) : v i f - v h f ≤ M.utility i := by
  let g' : live := ⟨g, M.remaining_subset hg⟩
  refine M.unmatched g' (fun j hj => M.unassigned hg j ?_) i f hf
  simp [assignedGroup, hj, g']

/-- Choose a centered menu from the values of the currently eligible offers. -/
def chooseRound (v : I → F → ℝ) (offer : G → Finset F) (h : I) (b : ℝ) (live : Finset G)
    (hb : 0 ≤ b) (bounds : ∀ i g f, f ∈ offer g → 0 ≤ v i f ∧ v i f ≤ b) :
    CenterRound v offer h b live :=
  selectedCenteredMenu (fun g : live => offer g.val) h v hb
    (fun i g f hf => bounds i g.val f hf)

end CenterRound

/-- The maximum of zero and all recorded discrepancies in the surviving
offers. The initial zero keeps the certificate defined for empty stocks. -/
def learnedThreshold (v : I → F → ℝ) (offer : G → Finset F) (h : I) (live : Finset G) (i : I) : ℝ :=
  (insert 0 ((live.biUnion offer).image fun f => v i f - v h f)).max' (by simp)

theorem learnedThreshold_nonneg (v : I → F → ℝ) (offer : G → Finset F) (h : I)
    (live : Finset G) (i : I) : 0 ≤ learnedThreshold v offer h live i := by
  unfold learnedThreshold
  exact Finset.le_max' _ _ (by simp)

theorem learnedThreshold_pass {v : I → F → ℝ} {offer : G → Finset F} {h i : I}
    {live : Finset G} {g : G} (hg : g ∈ live) {f : F} (hf : f ∈ offer g) :
    v i f - v h f ≤ learnedThreshold v offer h live i := by
  unfold learnedThreshold
  apply Finset.le_max'
  exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨f, Finset.mem_biUnion.mpr ⟨g, hg, hf⟩, rfl⟩)

theorem learnedThreshold_le {v : I → F → ℝ} {offer : G → Finset F} {h i : I}
    {live : Finset G} {t : ℝ} (ht : 0 ≤ t)
    (bounds : ∀ g ∈ live, ∀ f ∈ offer g, v i f - v h f ≤ t) :
    learnedThreshold v offer h live i ≤ t := by
  unfold learnedThreshold
  apply Finset.max'_le
  intro z hz
  rcases Finset.mem_insert.mp hz with hzero | hz'
  · simpa [hzero] using ht
  · obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hz'
    obtain ⟨g, hg, hf⟩ := Finset.mem_biUnion.mp hf
    exact bounds g hg f hf

variable [Fintype I]

theorem CenterRound.learns {v : I → F → ℝ} {offer : G → Finset F} {h : I} {b : ℝ}
    {live : Finset G} (M : CenterRound v offer h b live) {survive : Finset G}
    (subset : survive ⊆ M.remaining) (i : I) : learnedThreshold v offer h survive i ≤ M.utility i :=
  learnedThreshold_le (M.utility_nonneg i) (fun _ hg _ hf => M.survivor_feature_le (subset hg) i hf)

/-- A sequence of menus where each round's input is exactly what remains
after retiring the preceding round's whole matched groups. -/
inductive TrainingRun (v : I → F → ℝ) (offer : G → Finset F) (h : I) (b : ℝ) :
    ℕ → Finset G → Type _
  | done (live : Finset G) : TrainingRun v offer h b 0 live
  | next {n : ℕ} {live : Finset G} (M : CenterRound v offer h b live)
      (tail : TrainingRun v offer h b n M.remaining) : TrainingRun v offer h b (n + 1) live

namespace TrainingRun

variable {v : I → F → ℝ} {offer : G → Finset F} {h : I} {b : ℝ} {n : ℕ} {live : Finset G}

def remaining : {k : ℕ} → {stock : Finset G} → TrainingRun v offer h b k stock → Finset G
  | _, _, .done stock => stock
  | _, _, .next _ tail => tail.remaining

def values : {k : ℕ} → {stock : Finset G} → TrainingRun v offer h b k stock → I → I → ℝ
  | _, _, .done _ => fun _ _ => 0
  | _, _, .next M tail => fun i j => featureValue v i (M.feature j) + tail.values i j

def credits : {k : ℕ} → {stock : Finset G} → TrainingRun v offer h b k stock → I → ℝ
  | _, _, .done _ => fun _ => 0
  | _, _, .next M tail => fun i => M.credit i + tail.credits i

theorem remaining_subset (run : TrainingRun v offer h b n live) : run.remaining ⊆ live := by
  induction run with
  | done _ => exact Subset.rfl
  | next M _ ih => exact ih.trans M.remaining_subset

/-- The deleted groups cannot exceed the number of noncentral buyers times
the number of menus, even if empty features were assigned. -/
theorem deletion_count (run : TrainingRun v offer h b n live) :
    (live \ run.remaining).card ≤ n * (Fintype.card I - 1) := by
  induction run with
  | done _ => simp [remaining]
  | @next n live M tail ih =>
    have card_step := Finset.card_sdiff_add_card_eq_card M.retired_subset
    have card_tail := Finset.card_sdiff_add_card_eq_card tail.remaining_subset
    have card_all := Finset.card_sdiff_add_card_eq_card
      (tail.remaining_subset.trans M.remaining_subset)
    have add_count : (live \ tail.remaining).card + tail.remaining.card =
        ((M.remaining \ tail.remaining).card + M.retired.card) + tail.remaining.card := by
      calc
        _ = live.card := card_all
        _ = M.remaining.card + M.retired.card := card_step.symm
        _ = _ := by rw [← card_tail]; ac_rfl
    change (live \ tail.remaining).card ≤ (n + 1) * (Fintype.card I - 1)
    rw [Nat.add_right_cancel add_count, Nat.succ_mul]
    exact Nat.add_le_add ih M.retire_count

theorem credit_bounds (run : TrainingRun v offer h b n live) (i : I) :
    0 ≤ run.credits i ∧ run.credits i ≤ (n : ℝ) * b := by
  induction run with
  | done _ => simp [credits]
  | next M tail ih =>
    simp only [credits, Nat.cast_succ]
    constructor <;> linarith [(M.bounded i).1, (M.bounded i).2, ih.1, ih.2]

/-- All ordinary rounds contribute the same certified margin for the final
surviving features (or for any further subset of those features' groups). -/
theorem comparison (run : TrainingRun v offer h b n live) {still : Finset G}
    (sub : still ⊆ run.remaining) :
    Supports run.values run.credits
      (fun i j => if j = h then (n : ℝ) * learnedThreshold v offer h still i else 0) := by
  induction run with
  | done _ => intro i j; simp [values, credits]
  | next M tail ih =>
    have hsub : still ⊆ tail.remaining := sub
    have hfirst : still ⊆ M.remaining := hsub.trans tail.remaining_subset
    have hm := (centeredMenu_learned M _ (M.learns hfirst)).add (ih hsub)
    intro i j
    have hc := hm i j
    by_cases hh : j = h <;> simp [hh, values, credits, Nat.cast_succ] at hc ⊢ <;> linarith

/-- Build the specified number of rounds from an entering recorded stock. -/
def choose (v : I → F → ℝ) (offer : G → Finset F) (h : I) (b : ℝ) (hb : 0 ≤ b)
    (bounds : ∀ i g f, f ∈ offer g → 0 ≤ v i f ∧ v i f ≤ b) :
    (n : ℕ) → (live : Finset G) → TrainingRun v offer h b n live
  | 0, live => .done live
  | n + 1, live =>
    let M := CenterRound.chooseRound v offer h b live hb bounds
    .next M (choose v offer h b hb bounds n M.remaining)

end TrainingRun

/-- The drain's two menus contribute `2*T` in every comparison toward this
center. Every offered feature in the surviving stock passes the same `T`. -/
theorem drain_two_menus (v : I → F → ℝ) (offer : G → Finset F) (h : I) (b : ℝ) (live : Finset G)
    (hb : 0 ≤ b) (bounds : ∀ i g f, f ∈ offer g → 0 ≤ v i f ∧ v i f ≤ b) :
    let run := TrainingRun.choose v offer h b hb bounds 2 live
    let T := learnedThreshold v offer h run.remaining
    (∀ i, 0 ≤ T i) ∧
    (∀ i g f, g ∈ run.remaining → f ∈ offer g → v i f - v h f ≤ T i) ∧
    Supports run.values run.credits (fun i j => if j = h then 2 * T i else 0) ∧
    (∀ i, 0 ≤ run.credits i ∧ run.credits i ≤ 2 * b) ∧
    (live \ run.remaining).card ≤ 2 * (Fintype.card I - 1) := by
  dsimp only
  exact ⟨fun _ => learnedThreshold_nonneg .., fun _ _ _ hg hf => learnedThreshold_pass hg hf,
    by simpa using (TrainingRun.choose v offer h b hb bounds 2 live).comparison (Subset.rfl),
    by simpa using (TrainingRun.choose v offer h b hb bounds 2 live).credit_bounds,
    (TrainingRun.choose v offer h b hb bounds 2 live).deletion_count⟩

end

end Cake.Cubic
