import Cake.Cubic.DrainTrialPlan

/-! A total selector for the two ordinary menus. These fields are functions
of the observed value table even on inputs that cannot be legal transcripts. -/

namespace Cake.Cubic

open Credits Finset MeasureTheory Set
open scoped BigOperators Classical

noncomputable section

namespace DrainMenuSnapshot

variable {I G F : Type*} [Fintype I]

def group (offer : G → Finset F) (h : I) (live : Finset G) (v : MenuTable I F) (i : I) : Option G :=
  (selectedMenuGroup (fun g : live => offer g.val) h v i).map Subtype.val

def feature (offer : G → Finset F) (h : I) (live : Finset G) (v : MenuTable I F) (i : I) : Option F :=
  selectedMenuFeature (fun g : live => offer g.val) h v i

def credit (offer : G → Finset F) (h : I) (live : Finset G) (b : ℝ) (v : MenuTable I F) (i : I) : ℝ :=
  selectedMenuCredit (fun g : live => offer g.val) h b v i

def award (offer : G → Finset F) (h : I) (live : Finset G) (v : MenuTable I F) (i : I) : Option (G × F) :=
  (group offer h live v i).bind fun g => (feature offer h live v i).map fun f => (g, f)

def remaining (offer : G → Finset F) (h : I) (live : Finset G) (v : MenuTable I F) : Finset G :=
  live.filter fun g => ∀ i, group offer h live v i ≠ some g

def survivors (offer : G → Finset F) (h : I) (live : Finset G) (v : MenuTable I F) : Finset G :=
  remaining offer h (remaining offer h live v) v

def credits (offer : G → Finset F) (h : I) (live : Finset G) (b : ℝ) (v : MenuTable I F) (i : I) : ℝ :=
  credit offer h live b v i + credit offer h (remaining offer h live v) b v i

def awards (offer : G → Finset F) (h : I) (live : Finset G) (v : MenuTable I F) (i : I) : List (G × F) :=
  (award offer h live v i).toList ++ (award offer h (remaining offer h live v) v i).toList

def threshold (offer : G → Finset F) (h : I) (live : Finset G) (v : MenuTable I F) (i : I) : ℝ :=
  learnedThreshold v offer h (survivors offer h live v) i

theorem remaining_eq (offer : G → Finset F) (h : I) (b : ℝ) (live : Finset G) (v : MenuTable I F)
    (hb : 0 ≤ b) (bounds : ∀ i g f, f ∈ offer g → 0 ≤ v i f ∧ v i f ≤ b) :
    (CenterRound.chooseRound v offer h b live hb bounds).remaining = remaining offer h live v := by
  ext g
  simp only [CenterRound.remaining, Finset.mem_sdiff, CenterRound.mem_retired_iff, not_exists,
    remaining, Finset.mem_filter]
  rfl

theorem ordinary_eq (offer : G → Finset F) (h : I) (b : ℝ) (live : Finset G) (v : MenuTable I F)
    (hb : 0 ≤ b) (bounds : ∀ i g f, f ∈ offer g → 0 ≤ v i f ∧ v i f ≤ b) :
    let run := TrainingRun.choose v offer h b hb bounds 2 live
    run.remaining = survivors offer h live v ∧
      (∀ i, run.credits i = credits offer h live b v i) ∧
      (∀ i, run.awards i = awards offer h live v i) := by
  dsimp only [TrainingRun.choose, TrainingRun.remaining, TrainingRun.credits, TrainingRun.awards]
  have eq := remaining_eq offer h b live v hb bounds
  refine ⟨(remaining_eq offer h b _ v hb bounds).trans (by rw [eq]; rfl), ?_, ?_⟩
  · intro i
    rw [add_zero]
    change credit offer h live b v i +
      credit offer h (CenterRound.chooseRound v offer h b live hb bounds).remaining b v i = _
    rw [eq]
    rfl
  · intro i
    rw [List.append_nil]
    change (award offer h live v i).toList ++
      (award offer h (CenterRound.chooseRound v offer h b live hb bounds).remaining v i).toList = _
    rw [eq]
    rfl

local instance optionSpace (X : Type*) : MeasurableSpace (Option X) := ⊤
local instance optionSingleton (X : Type*) : MeasurableSingletonClass (Option X) := ⟨fun _ => trivial⟩
local instance finsetSpace (X : Type*) : MeasurableSpace (Finset X) := ⊤
local instance finsetSingleton (X : Type*) : MeasurableSingletonClass (Finset X) := ⟨fun _ => trivial⟩
local instance listSpace (X : Type*) : MeasurableSpace (List X) := ⊤

private theorem dispatch {X J Y : Type*} [MeasurableSpace X] [MeasurableSpace J] [Countable J]
    [MeasurableSingletonClass J] [MeasurableSpace Y] {tag : X → J} (mt : Measurable tag)
    {data : J → X → Y} (md : ∀ j, Measurable (data j)) : Measurable (fun x => data (tag x) x) := by
  intro B hB
  have eq : (fun x => data (tag x) x) ⁻¹' B = ⋃ j, (tag ⁻¹' {j}) ∩ (data j ⁻¹' B) := by
    ext x
    simp
  rw [eq]
  exact MeasurableSet.iUnion fun j => (mt (measurableSet_singleton j)).inter (md j hB)

theorem measurable_group (offer : G → Finset F) (h : I) (live : Finset G) (i : I) :
    Measurable (fun v => group offer h live v i) :=
  (measurable_of_finite (fun g : Option live => g.map Subtype.val)).comp
    (measurable_selectedMenuGroup (fun g : live => offer g.val) h i)

theorem measurable_feature (offer : G → Finset F) (h : I) (live : Finset G) (i : I) :
    Measurable (fun v => feature offer h live v i) :=
  measurable_selectedMenuFeature (fun g : live => offer g.val) h i

theorem measurable_credit (offer : G → Finset F) (h : I) (live : Finset G) (b : ℝ) (i : I) :
    Measurable (fun v => credit offer h live b v i) :=
  measurable_selectedMenuCredit (fun g : live => offer g.val) h b i

variable [Fintype G] [Fintype F]

theorem measurable_award (offer : G → Finset F) (h : I) (live : Finset G) (i : I) :
    Measurable (fun v => award offer h live v i) := by
  let build (p : Option G × Option F) : Option (G × F) := p.1.bind fun g => p.2.map fun f => (g, f)
  exact (measurable_of_finite build).comp ((measurable_group offer h live i).prodMk
    (measurable_feature offer h live i))

omit [Fintype F] in
theorem measurable_remaining (offer : G → Finset F) (h : I) (live : Finset G) :
    Measurable (remaining offer h live) := by
  let f (p : I → Option G) : Finset G := live.filter fun g => ∀ i, p i ≠ some g
  exact (measurable_of_finite f).comp (measurable_pi_lambda _ (measurable_group offer h live))

omit [Fintype F] in
theorem measurable_survivors (offer : G → Finset F) (h : I) (live : Finset G) :
    Measurable (survivors offer h live) :=
  dispatch (measurable_remaining offer h live) (fun a => measurable_remaining offer h a)

omit [Fintype F] in
theorem measurable_credits (offer : G → Finset F) (h : I) (live : Finset G) (b : ℝ) (i : I) :
    Measurable (fun v => credits offer h live b v i) :=
  (measurable_credit offer h live b i).add
    (dispatch (measurable_remaining offer h live) (fun a => measurable_credit offer h a b i))

theorem measurable_awards (offer : G → Finset F) (h : I) (live : Finset G) (i : I) :
    Measurable (fun v => awards offer h live v i) := by
  let build (p : Option (G × F) × Option (G × F)) := p.1.toList ++ p.2.toList
  exact (measurable_of_finite build).comp ((measurable_award offer h live i).prodMk
    (dispatch (measurable_remaining offer h live) (fun a => measurable_award offer h a i)))

omit [Fintype I] [Fintype G] [Fintype F] in
private theorem measurable_learnedThreshold (offer : G → Finset F) (h : I) (live : Finset G) (i : I) :
    Measurable (fun v : MenuTable I F => learnedThreshold v offer h live i) := by
  let offers := insert none ((live.biUnion offer).image some)
  let value (f : Option F) (v : MenuTable I F) : ℝ := f.elim 0 (fun f => v i f - v h f)
  have has : offers.Nonempty := ⟨none, by simp [offers]⟩
  have eq (v : MenuTable I F) : learnedThreshold v offer h live i = offers.sup' has (fun f => value f v) := by
    apply le_antisymm
    · apply learnedThreshold_le
      · exact Finset.le_sup' (fun f => value f v) (by simp [offers] : none ∈ offers)
      · intro g hg f hf
        have hf' : some f ∈ offers :=
          Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨f, Finset.mem_biUnion.mpr ⟨g, hg, hf⟩, rfl⟩)
        exact Finset.le_sup' (fun a => value a v) hf'
    · apply Finset.sup'_le
      intro f hf
      rcases f with _ | f
      · exact learnedThreshold_nonneg .. 
      · obtain ⟨g, hg, hf⟩ : ∃ g ∈ live, f ∈ offer g := by simpa [offers] using hf
        exact learnedThreshold_pass hg hf
  have exactEq : (fun v : MenuTable I F => learnedThreshold v offer h live i) = offers.sup' has value := by
    funext v
    rw [eq, Finset.sup'_apply]
  rw [exactEq]
  apply Finset.measurable_sup'
  rintro (_ | f) _
  · exact measurable_const
  · have hi : Measurable (fun v : MenuTable I F => v i f) :=
      (measurable_pi_apply f).comp (measurable_pi_apply i)
    have hh : Measurable (fun v : MenuTable I F => v h f) :=
      (measurable_pi_apply f).comp (measurable_pi_apply h)
    exact hi.sub hh

omit [Fintype F] in
theorem measurable_threshold (offer : G → Finset F) (h : I) (live : Finset G) (i : I) :
    Measurable (fun v => threshold offer h live v i) :=
  dispatch (measurable_survivors offer h live) (fun a => measurable_learnedThreshold offer h a i)

end DrainMenuSnapshot

end

end Cake.Cubic
