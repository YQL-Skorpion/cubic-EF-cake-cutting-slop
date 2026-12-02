import Cake.Cubic.CompactCouponSetupBorel
import Cake.Cubic.CompactCouponCaps
import Cake.Cubic.CompactTrialCouponBatch

/-! Each compact recipient runs a capped block using its entering stock.
A completed block commits only its own accepted coupon and passes the
untouched parents to the next recipient's fresh seed draw. -/

namespace Cake.Cubic

open NearCubic NearCubic.Physical NearCubic.Dialogue Market MeasureTheory DrainReserve
open scoped Classical
noncomputable section

variable {n q cap : ℕ}

abbrev CompactCouponCheckpoint (n q : ℕ) :=
  Option (CompactPreparedCoupons n q × (List (Fin n × CompactSelectedCoupon n) × List (PricedGroup n)))

def compactCouponCheckpoint (H : ChartTable n (Fin q)) (data : CompactPreparedCoupons n q) :
    CompactCouponCheckpoint n q := some (data, ([],data.live.toList.map H.cells))

theorem measurable_compactCouponCheckpoint (H : ChartTable n (Fin q)) :
    Measurable (compactCouponCheckpoint H) :=
  measurable_option_some.comp (measurable_id.prodMk (measurable_const.prodMk
    ((measurable_of_finite (fun s : Finset (Fin q) => s.toList.map H.cells)).comp measurable_compactPrepared_live)))

def compactCouponCheckpointOutput (p : CompactCouponCheckpoint n q) : Option (CompactCouponBatch n) :=
  p.map fun data => ⟨data.2.1.reverse,data.2.2⟩

def compactCouponCheckpointStep (h : Fin n) (B : ℕ)
    (p : CompactCouponCheckpoint n q × (Fin (cap+cap) → UnitPoint)) : Dialogue (Fin n) (CompactCouponCheckpoint n q) :=
  match p.1 with
  | none => .ret none
  | some x =>
    (compactCouponOwnerDialogue h B ((x.2.2,((x.1.scale,x.1.threshold h),x.1.target h)),p.2)).bind fun result =>
      .ret (result.map fun out => (x.1,((h,out) :: x.2.1,out.segment.trailing)))

theorem borel_compactCouponCheckpointStep (h : Fin n) (B : ℕ) :
    BorelFamily (compactCouponCheckpointStep (q := q) (cap := cap) h B) := by
  let R := CompactPreparedCoupons n q × (List (Fin n × CompactSelectedCoupon n) × List (PricedGroup n))
  let P := Fin (cap+cap) → UnitPoint
  let X := P × R
  have sd : Measurable (fun p : X => p.2.1.scale) := measurable_compactPrepared_scale.comp measurable_snd.fst
  have td : Measurable (fun p : X => p.2.1.threshold h) := (measurable_pi_apply h).comp
    (measurable_compactPrepared_threshold.comp measurable_snd.fst)
  have ad : Measurable (fun p : X => p.2.1.target h) := (measurable_pi_apply h).comp
    (measurable_compactPrepared_target.comp measurable_snd.fst)
  have input : Measurable (fun p : X => ((p.2.2.2,((p.2.1.scale,p.2.1.threshold h),p.2.1.target h)),p.1)) :=
    (measurable_snd.snd.snd.prodMk ((sd.prodMk td).prodMk ad)).prodMk measurable_fst
  have here := (borel_compactCouponOwnerDialogue h B).comp input
  have update : Measurable (fun p : X × CompactSelectedCoupon n =>
      (p.1.2.1,((h,p.2) :: p.1.2.2.1,p.2.segment.trailing))) :=
    measurable_fst.snd.fst.prodMk ((measurable_list_cons.comp
      ((measurable_const.prodMk measurable_snd).prodMk measurable_fst.snd.snd.fst)).prodMk
      (measurable_coupon_trailing.comp (measurable_compactSelected_segment.comp measurable_snd)))
  have someCase := here.bind (f := fun p result => Dialogue.ret (result.map fun x =>
    (p.2.1,((h,x) :: p.2.2.1,x.segment.trailing)))) (BorelFamily.ret (measurable_option_map_with update))
  have noneCase : BorelFamily (fun _ : P => Dialogue.ret (ι := Fin n) (none : CompactCouponCheckpoint n q)) :=
    BorelFamily.ret measurable_const
  have all := (borel_option_cases someCase noneCase).comp (measurable_snd.prodMk measurable_fst)
  convert all using 1
  funext p
  rcases p with ⟨_ | _,_⟩ <;> rfl

def compactCouponCheckpointMachine (h : Fin n) (B : ℕ) (p : CompactCouponCheckpoint n q) :
    TranscriptMachine (Fin n) (SeededState (cap+cap) (CompactCouponCheckpoint n q)) :=
  seededMachine (borel_compactCouponCheckpointStep h B) p (fun _ _ => ∅) (fun _ => ∅)

def compactCouponCheckpointRead (h : Fin n) (B : ℕ) (p : CompactCouponCheckpoint n q)
    (s : SeededState (cap+cap) (CompactCouponCheckpoint n q)) : CompactCouponCheckpoint n q :=
  SeededState.output (compactCouponCheckpointStep h B) p none s

theorem measurable_compactCouponCheckpointRead (h : Fin n) (B : ℕ) (p : CompactCouponCheckpoint n q) :
    Measurable (compactCouponCheckpointRead (cap := cap) h B p) :=
  ((measurable_id.sumElim measurable_const).comp (ReplayState.measurable_observation
    (borel_compactCouponCheckpointStep h B))).comp (SeededState.measurable_replay p)

end
end Cake.Cubic
