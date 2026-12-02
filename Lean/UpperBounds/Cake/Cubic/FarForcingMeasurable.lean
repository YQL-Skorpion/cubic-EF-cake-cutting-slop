import Cake.Cubic.FarMeasuredInputs
import Cake.Cubic.ForcingMeasurable
import Cake.Cubic.DrainReserveBorel
import Batteries.Tactic.OpenPrivate

/-! The forcing menu is a Borel numerical function of the priced pieces.
The higher-utility side and each recorded award have discrete labels. -/

namespace Cake.Cubic

open NearCubic NearCubic.Physical NearCubic.Dialogue Market MeasureTheory Set Finset Credits
open scoped Classical BigOperators
noncomputable section

open private measurable_filter_finite from Cake.Cubic.DrainEntryMeasurable

variable {n : ℕ}

local instance forcingSetSpace : MeasurableSpace (Finset (Fin n)) := ⊤

def ForcingAward.coordinates (A : ForcingAward n) := (A.high,A.feature,A.credits)

instance : MeasurableSpace (ForcingAward n) :=
  MeasurableSpace.comap ForcingAward.coordinates inferInstance

theorem measurable_ForcingAward_high : Measurable (ForcingAward.high : ForcingAward n → _) :=
  measurable_fst.comp (comap_measurable ForcingAward.coordinates)

theorem measurable_ForcingAward_credits : Measurable (ForcingAward.credits : ForcingAward n → _) :=
  measurable_snd.snd.comp (comap_measurable ForcingAward.coordinates)

theorem measurable_ForcingAward_feature : Measurable (ForcingAward.feature : ForcingAward n → _) :=
  measurable_snd.fst.comp (comap_measurable ForcingAward.coordinates)

theorem measurable_forcingFeature (g : Fin n) :
    Measurable (fun p : List (List (Cell n)) => forcingFeature p g) :=
  (DrainReserve.measurable_list_getD_fixed [] g.val).comp DrainReserve.measurable_list_tail

theorem measurable_forcingTable :
    Measurable (fun z : (Fin n → ℝ) × List (List (Cell n)) => forcingTable z.1 z.2) :=
  measurable_pi_lambda _ fun i => measurable_pi_lambda _ fun g =>
    ((measurable_pi_apply i).comp measurable_fst).mul ((measurable_chart_total i).comp
      ((measurable_forcingFeature g).comp measurable_snd))

private abbrev FullForcing (n : ℕ) := (Finset.univ : Finset (Fin n))

private def forcingUtility (h : Fin n) (u : ℝ) (V : MenuTable (Fin n) (Fin n)) : Fin n → ℝ :=
  fun i => selectedMenuUtility (fun g : FullForcing n => forcingOffer g.val) h u V i

private def forcingAwardModel (h : Fin n) (u : ℝ) (V : MenuTable (Fin n) (Fin n)) :
    Option (ForcingAward n) :=
  let utilities := forcingUtility h u V
  let height := maximumUtility h utilities
  let τ := selectedThreshold (height,utilities)
  let high := Finset.univ.filter fun i => τ < utilities i
  if (0 ≤ u ∧ (∀ i g, 0 ≤ V i g ∧ V i g ≤ u)) ∧ 0 < height then
    some ⟨high,fun i => if i ∈ high then
      selectedMenuFeature (fun g : FullForcing n => forcingOffer g.val) h V i else none,
      fun i => if i ∈ high then selectedMenuCredit (fun g : FullForcing n => forcingOffer g.val) h u V i - τ else u⟩
  else none

set_option maxHeartbeats 1200000 in
theorem measurable_forcingAwardModel (center : Fin n) (u : ℝ) :
    Measurable (forcingAwardModel center u) := by
  let X := MenuTable (Fin n) (Fin n)
  let utilities := forcingUtility center u
  let height (V : X) := maximumUtility center (utilities V)
  let τ (V : X) := selectedThreshold (height V,utilities V)
  let high (V : X) := Finset.univ.filter (fun i => τ V < utilities V i)
  have table (i g : Fin n) : Measurable (fun V : X => V i g) :=
    (measurable_pi_apply g).comp (measurable_pi_apply i)
  have bounded : MeasurableSet {V : X | 0 ≤ u ∧ ∀ i g, 0 ≤ V i g ∧ V i g ≤ u} := by
    have eq : {V : X | 0 ≤ u ∧ ∀ i g, 0 ≤ V i g ∧ V i g ≤ u} =
        {V : X | 0 ≤ u} ∩ (⋂ i : Fin n, ⋂ g : Fin n, {V : X | 0 ≤ V i g ∧ V i g ≤ u}) := by
      ext V
      simp
    rw [eq]
    apply (MeasurableSet.const _).inter
    exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun g =>
      (measurableSet_le measurable_const (table i g)).inter (measurableSet_le (table i g) measurable_const)
  have util : Measurable utilities := measurable_pi_lambda _ fun i =>
    measurable_selectedMenuUtility (fun g : FullForcing n => forcingOffer g.val) center u i
  have heightM : Measurable height := (measurable_maximumUtility center).comp util
  have τM : Measurable τ := measurable_selectedThreshold.comp (heightM.prodMk util)
  have test (i : Fin n) : MeasurableSet {V : X | τ V < utilities V i} :=
    measurableSet_lt τM ((measurable_pi_apply i).comp util)
  have highM : Measurable high := by
    have filtered := measurable_filter_finite (test := fun i (V : X) => τ V < utilities V i) test
    exact filtered
  have hi (i : Fin n) : MeasurableSet {V : X | i ∈ high V} := by
    simpa only [high, Finset.mem_filter, Finset.mem_univ, true_and] using test i
  have selected (i : Fin n) : Measurable (fun V : X =>
      selectedMenuFeature (fun g : FullForcing n => forcingOffer g.val) center V i) := by
    intro s _
    exact (measurable_selectedMenuFeature (fun g : FullForcing n => forcingOffer g.val) center i)
      (t := s) (by trivial)
  have credit (i : Fin n) : Measurable (fun V : X =>
      selectedMenuCredit (fun g : FullForcing n => forcingOffer g.val) center u V i) :=
    measurable_selectedMenuCredit _ center u i
  have choices : Measurable (fun (V : X) i => if i ∈ high V then
      selectedMenuFeature (fun g : FullForcing n => forcingOffer g.val) center V i else none) :=
    measurable_pi_lambda _ fun i => (selected i).ite (hi i) measurable_const
  have debts : Measurable (fun (V : X) i => if i ∈ high V then
      selectedMenuCredit (fun g : FullForcing n => forcingOffer g.val) center u V i - τ V else u) :=
    measurable_pi_lambda _ fun i => ((credit i).sub τM).ite (hi i) measurable_const
  have picks : Measurable (fun V : X => (⟨high V,fun i => if i ∈ high V then
      selectedMenuFeature (fun g : FullForcing n => forcingOffer g.val) center V i else none,
      fun i => if i ∈ high V then
        selectedMenuCredit (fun g : FullForcing n => forcingOffer g.val) center u V i - τ V else u⟩ :
        ForcingAward n)) :=
    measurable_comap_iff.mpr (highM.prodMk (choices.prodMk debts))
  exact (measurable_option_some.comp picks).ite (bounded.inter (measurableSet_lt measurable_const heightM))
    measurable_const

private theorem chooseForcingAward_eq (h : Fin n) (u : ℝ) (scale : Fin n → ℝ) (pieces : List (List (Cell n))) :
    chooseForcingAward scale h u pieces = forcingAwardModel h u (forcingTable scale pieces) := by
  let V := forcingTable scale pieces
  unfold chooseForcingAward forcingAwardModel
  change (if good : 0 ≤ u ∧ ∀ i g, 0 ≤ V i g ∧ V i g ≤ u then _ else _) = _
  by_cases good : 0 ≤ u ∧ ∀ i g, 0 ≤ V i g ∧ V i g ≤ u
  · rw [dif_pos good]
    let M := CenterRound.chooseRound V forcingOffer h u Finset.univ good.1 (fun i _ f _ => good.2 i f)
    have utility : M.utility = forcingUtility h u V := rfl
    have height := M.height_eq_maximumUtility
    by_cases pos : 0 < M.height
    · have accept : (0 ≤ u ∧ (∀ i g, 0 ≤ V i g ∧ V i g ≤ u)) ∧
          0 < maximumUtility h (forcingUtility h u V) := ⟨good, by rwa [← utility, ← height]⟩
      rw [dif_pos pos, if_pos accept]
      rw [← utility, ← height]
      apply congrArg some
      simp only [CenteredMenu.thresholdAt, ForcingAward.mk.injEq]
      refine ⟨?_,?_,?_⟩
      · ext i
        simp [M,V]
      · funext i
        by_cases high : selectedThreshold (M.height,M.utility) < M.utility i
        · simp [M,V,high]
          rfl
        · simp [M,V,high]
      · funext i
        by_cases high : selectedThreshold (M.height,M.utility) < M.utility i
        · simp [M,V,high]
          rfl
        · simp [M,V,high]
    · have reject : ¬((0 ≤ u ∧ (∀ i g, 0 ≤ V i g ∧ V i g ≤ u)) ∧
          0 < maximumUtility h (forcingUtility h u V)) := by
        rw [← utility, ← height]
        exact fun q => pos q.2
      rw [dif_neg pos, if_neg reject]
  · rw [dif_neg good, if_neg (fun h => good h.1)]

theorem measurable_chooseForcingAward (center : Fin n) (u : ℝ) :
    Measurable (fun z : (Fin n → ℝ) × List (List (Cell n)) => chooseForcingAward z.1 center u z.2) := by
  simp_rw [chooseForcingAward_eq center u]
  exact (measurable_forcingAwardModel center u).comp measurable_forcingTable

theorem borel_forcingMenuDialogue (owner center : Fin n) (u : ℝ) :
    BorelFamily (fun z : (Fin n → ℝ) × List (Cell n) => forcingMenuDialogue z.1 owner center z.2 u) := by
  apply (borel_forcingPiecesDialogue owner center).bind
  exact BorelFamily.ret (measurable_snd.prodMk ((measurable_chooseForcingAward center u).comp
    (measurable_fst.fst.prodMk measurable_snd)))

end
end Cake.Cubic
