import Cake.Cubic.DrainCouponSetup
import Cake.Cubic.DrainTrainingMachine

/-! The fixed-input drain performs the measured training read, computes
the post-training reservation and payments, then runs the gated coupons. -/

namespace Cake.Cubic.DrainTrialInput

open Cake.NearCubic Cake.NearCubic.Physical Cake.NearCubic.Dialogue MeasureTheory
open scoped Classical
noncomputable section

variable {n t r m : ℕ} {D : DrainTrialInput n}

theorem measurable_observedTrainingTable (nonempty : ∀ h, 0 < (D.trainingStock h).length) (h : Fin n) :
    Measurable (fun out : Fin n → Fin t → IndexedSample n => (D.observedTraining nonempty out).table h) := by
  let label (j : ℕ) : D.Index h := if fits : j < (D.trainingStock h).length then ⟨j, fits⟩ else ⟨0, nonempty h⟩
  have picked (j : Fin t) : Measurable (fun out : Fin n → Fin t → IndexedSample n => out h j) :=
    (measurable_pi_apply j).comp (measurable_pi_apply h)
  exact TrainingFeatureTable.measurable_mk
    (measurable_pi_lambda _ fun j => (measurable_of_countable label).comp (picked j).fst)
    measurable_const
    (measurable_pi_lambda _ fun j => (measurable_sample_pieces.comp (picked j).snd).fst)
    (measurable_pi_lambda _ fun j => (measurable_sample_pieces.comp (picked j).snd).snd)
    (measurable_pi_lambda _ fun j => measurable_sample_point.comp (picked j).snd)

theorem observedTraining_valid_of_read {v : Fin n → Valuation} (V : D.Valid v)
    (seed : Fin (n*(t+t)) → UnitPoint) (out : Fin n → Fin t → IndexedSample n)
    (read : ∀ h j, ∃ g : D.Index h, (out h j).1 = g.val ∧
      g = weightedTag (stockWeights h (DrainStock.chart D.scale D.groups h))
        ⟨0,D.trainingStock_positive V h⟩ (trainingPair (unflattenSeeds seed h) j).1 ∧
      (out h j).2.Correct v h (DrainStock.chart D.scale D.groups h g)
        (trainingPair (unflattenSeeds seed h) j).2) :
    (D.observedTraining (D.trainingStock_positive V) out).Valid (v := v) := by
  refine ⟨fun h => ⟨D.trainingStock_sound V h, ?_⟩, fun _ _ => rfl⟩
  intro j
  obtain ⟨g, recorded, _, valid⟩ := read h j
  have fits : (out h j).1 < (D.trainingStock h).length := recorded.symm ▸ g.isLt
  have groupEq : ((D.observedTraining (D.trainingStock_positive V) out).table h).group j = g := by
    apply Fin.ext
    simpa only [observedTraining, dif_pos fits] using recorded
  rw [groupEq]
  exact valid.2.2

abbrev DrainTrialSeeds (n t r m : ℕ) :=
  (Fin (n*(t+t)) → UnitPoint) × (DrainReserve.ReserveSeeds n r × (Fin (n*m+n*m) → UnitPoint))

def fullDrainDialogue [NeZero r] (D : DrainTrialInput n) (nonempty : ∀ h, 0 < (D.trainingStock h).length)
    (pivot : Fin n) (normalization : (Fin n → ℝ) × ℝ) (seeds : DrainTrialSeeds n t r m) :
    Dialogue (Fin n) (Option (DrainOutput n)) :=
  (trainingRead D.trainingStock seeds.1).bind fun observations =>
    DrainCouponSetup.seededGuardedCoupon pivot m (D.pureBeforeReserve (D.observedTraining nonempty observations))
      seeds.2.1 normalization seeds.2.2

local instance observationFinsetSpace : MeasurableSpace (Finset ℕ) := ⊤

theorem borel_fullDrainDialogue_of [NeZero r] (D : DrainTrialInput n) (nonempty : ∀ h, 0 < (D.trainingStock h).length)
    (pivot : Fin n) (normalization : (Fin n → ℝ) × ℝ)
    (observed : Measurable (fun out : Fin n → Fin t → IndexedSample n =>
      D.pureBeforeReserve (D.observedTraining nonempty out))) :
    BorelFamily (fun seeds : DrainTrialSeeds n t r m => fullDrainDialogue D nonempty pivot normalization seeds) := by
  let Input := DrainTrialSeeds n t r m
  let Read := Fin n → Fin t → IndexedSample n
  have first : BorelFamily (fun p : Input => trainingRead D.trainingStock p.1) :=
    borel_trainingRead.comp (measurable_const.prodMk measurable_fst)
  have data : Measurable (fun p : Input × Read => D.pureBeforeReserve (D.observedTraining nonempty p.2)) :=
    observed.comp measurable_snd
  have last : BorelFamily (fun p : Input × Read => DrainCouponSetup.seededGuardedCoupon pivot m
      (D.pureBeforeReserve (D.observedTraining nonempty p.2)) p.1.2.1 normalization p.1.2.2) :=
    (DrainCouponSetup.borel_seededGuardedCoupon pivot m).comp
      ((data.prodMk ((measurable_const (a := normalization)).prodMk measurable_fst.snd.fst)).prodMk
        measurable_fst.snd.snd)
  exact first.bind last

def splitDrainSeeds (n t r m : ℕ) (seed : Fin (n*(t+t) + (n*r + (n*m+n*m))) → UnitPoint) :
    DrainTrialSeeds n t r m :=
  (fun j => seed (Fin.castAdd (n*r + (n*m+n*m)) j),
    (fun h j => seed (Fin.natAdd (n*(t+t)) (Fin.castAdd (n*m+n*m) (finProdFinEquiv (h,j)))),
      fun j => seed (Fin.natAdd (n*(t+t)) (Fin.natAdd (n*r) j))))

theorem measurable_splitDrainSeeds (n t r m : ℕ) : Measurable (splitDrainSeeds n t r m) :=
  (measurable_pi_lambda _ fun _ => measurable_pi_apply _).prodMk
    ((measurable_pi_lambda _ fun _ => measurable_pi_lambda _ fun _ => measurable_pi_apply _).prodMk
      (measurable_pi_lambda _ fun _ => measurable_pi_apply _))

theorem fullDrainDialogue_checked [NeZero r] {v : Fin n → Valuation} (V : D.Valid v)
    (normalize : Fin n → ℝ) (nonnegative : ∀ h, 0 ≤ normalize h) (cap : ℝ) (seeds : DrainTrialSeeds n t r m) :
    Checked v (fun result => ∀ out, result = some out →
      DrainOutputCertified (D := D) (v := v) out ∧ ∀ h, normalize h * total h out.2 ≤ cap)
      (n*(t*(n+1)) + n*(m*(2*(n+1))))
      (fullDrainDialogue D (D.trainingStock_positive V) (D.firstBuyer V) (normalize, cap) seeds) := by
  unfold fullDrainDialogue trainingRead
  apply (drainReadTraining_checked D.trainingStock (unflattenSeeds seeds.1) v (D.trainingStock_positive V)
    (D.trainingStock_sound V) (fun h g => total_nonneg v _ (D.trainingStock_sound V h g) h)).bind
      (n := n*(m*(2*(n+1))))
  intro out read
  have observed := observedTraining_valid_of_read V seeds.1 out read
  exact pureSeededGuardedCoupon_checked D (D.observedTraining (D.trainingStock_positive V) out)
    V observed m seeds.2.1 normalize nonnegative cap seeds.2.2

theorem fullDrainDialogue_feasible [NeZero r] {v : Fin n → Valuation} (V : D.Valid v)
    (normalization : (Fin n → ℝ) × ℝ) (seeds : DrainTrialSeeds n t r m) :
    Feasible v (fullDrainDialogue D (D.trainingStock_positive V) (D.firstBuyer V) normalization seeds) := by
  have safe : Feasible v (trainingRead D.trainingStock seeds.1) := by
    apply Feasible.gather
    intro h
    unfold groupedTrainingList
    rw [dif_pos (D.trainingStock_positive V h)]
    apply (Feasible.gather (fun j => groupedSample_feasible v h ⟨0,D.trainingStock_positive V h⟩
      (D.trainingStock h).get (D.trainingStock_sound V h)
      (fun g => total_nonneg v _ (D.trainingStock_sound V h g) h)
      (trainingPair (unflattenSeeds seeds.1 h) j))).bind_all
    intro
    exact .ret _
  unfold fullDrainDialogue
  apply safe.bind_checked
    (drainReadTraining_checked D.trainingStock (unflattenSeeds seeds.1) v (D.trainingStock_positive V)
      (D.trainingStock_sound V) (fun h g => total_nonneg v _ (D.trainingStock_sound V h g) h))
  intro out read
  have observed := observedTraining_valid_of_read V seeds.1 out read
  exact pureSeededGuardedCoupon_feasible D (D.observedTraining (D.trainingStock_positive V) out)
    V observed m seeds.2.1 normalization seeds.2.2

end
end Cake.Cubic.DrainTrialInput
