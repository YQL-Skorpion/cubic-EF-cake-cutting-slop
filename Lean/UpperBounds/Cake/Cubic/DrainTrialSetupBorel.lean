import Cake.Cubic.DrainCouponSetup
import Cake.Cubic.DrainTrialTableBorel
import Cake.Cubic.DrainTrialGroupBorel

/-! Assemble the actual coupon setup from measurable transcript fields.
The finite cohort sizes can be fixed by the entering stock charts, while
the group retirements, payments, and numerical balances vary with replies. -/

namespace Cake.Cubic.DrainTrialInput

open MeasureTheory NearCubic NearCubic.Physical Finset
open scoped Classical

noncomputable section

variable {n : ℕ} {A : Fin n → Type*} {X : Type*} [MeasurableSpace X]

local instance setupNatTags : MeasurableSpace (Finset ℕ) := ⊤

theorem measurable_pureBeforeReserve {D : X → DrainTrialInput n} {S : ∀ x, (D x).SampleInput A}
    (scale : Measurable (fun x => (D x).scale)) (unit : Measurable (fun x => (D x).u))
    (groups : Measurable (fun x => (D x).groups)) (base : Measurable (fun x => (D x).baseAwards))
    (baseCredit : Measurable (fun x => (D x).baseCredit)) (baseCleanup : Measurable (fun x => (D x).baseCleanup))
    (awards : Measurable (fun x => (D x).pureTrainingAwards (S x)))
    (trainingCredit : Measurable (fun x => (D x).pureTrainingCredits (S x)))
    (trainingCleanup : Measurable (fun x => (D x).pureTrainingCleanup (S x)))
    (threshold : Measurable (fun x => (D x).pureTrainingThreshold (S x)))
    (live : Measurable (fun x h => ((D x).pureSurvivors (S x) h).image Fin.val)) :
    Measurable (fun x => (D x).pureBeforeReserve (S x)) := by
  have split (h : Fin n) : Measurable (fun x =>
      DrainStock.split (D x).scale (D x).groups h) :=
    (measurable_reserveWholeGroups (fun scale chart => pricedRowValue scale h chart)
      (measurable_pricedRowValue h)).comp (((measurable_pi_apply h).comp groups).prodMk
        (scale.prodMk measurable_const))
  have credit (h : Fin n) : Measurable (fun x => (D x).pureCredit (S x) h) :=
    ((measurable_pi_apply h).comp baseCredit).add ((measurable_pi_apply h).comp trainingCredit)
  have pay (h : Fin n) : Measurable (fun x => DrainWholePay.selection
      (D x).scale ((D x).pureCredit (S x)) (DrainStock.payment (D x).scale (D x).groups) h) :=
    (measurable_payWholeGroups (fun scale chart => pricedRowValue scale h chart)
      (measurable_pricedRowValue h)).comp ((split h).snd.prodMk (scale.prodMk (credit h)))
  have payment (h : Fin n) : Measurable (fun x => DrainWholePay.paid
      (D x).scale ((D x).pureCredit (S x)) (DrainStock.payment (D x).scale (D x).groups) h) :=
    measurable_list_flatten.comp (pay h).fst
  have paid (h : Fin n) : Measurable (fun x => (D x).pureAfterWhole (S x) h) := by
    have entered := measurable_list_append.comp (((measurable_pi_apply h).comp base).prodMk
      ((measurable_pi_apply h).comp awards))
    exact measurable_list_append.comp (entered.prodMk (payment h))
  have unpaid (h : Fin n) : Measurable (fun x => (D x).pureUnpaid (S x) h) :=
    (credit h).sub ((measurable_pricedRowValue h).comp (scale.prodMk (payment h)))
  have leftover : Measurable (fun x => (List.ofFn ((D x).pureWholeCleanup (S x))).flatten) :=
    measurable_list_flatten.comp ((measurable_list_ofFn n).comp (measurable_pi_lambda _ fun h => (pay h).snd))
  have rest : Measurable (fun x =>
      (D x).baseCleanup ++ (D x).pureTrainingCleanup (S x) ++ (List.ofFn ((D x).pureWholeCleanup (S x))).flatten) :=
    measurable_list_append.comp ((measurable_list_append.comp (baseCleanup.prodMk trainingCleanup)).prodMk leftover)
  have setup : Measurable (fun x => (D x).pureCouponSetup (S x)) :=
    DrainCouponSetup.measurable_mk scale unit (measurable_pi_lambda _ paid) (measurable_pi_lambda _ unpaid)
      threshold rest
  exact setup.prodMk ((measurable_pi_lambda _ fun h => (split h).fst).prodMk live)


end

end Cake.Cubic.DrainTrialInput
