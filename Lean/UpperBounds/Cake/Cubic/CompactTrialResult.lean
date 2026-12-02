import Cake.Cubic.CompactTrialCleanup
import Cake.Cubic.CompactTrialCouponBatch

/-! Convert a successful set of compact coupons into an exact physical
allocation with its cross margin and conserved remaining bank. -/

namespace Cake.Cubic

open NearCubic NearCubic.Physical Market
open scoped BigOperators Classical
noncomputable section

variable {k : ℕ}

def CompactCouponBatch.award (out : CompactCouponBatch k) (i : Fin k) : PricedGroup k :=
  out.coupons[i.val]?.elim [] (fun c => c.2.segment.taken)

theorem CompactCouponBatch.award_indexed (out : CompactCouponBatch k)
    (order : out.coupons.map Prod.fst = List.finRange k) (i : Fin k) :
    ∃ c ∈ out.coupons, c.1 = i ∧ out.award i = c.2.segment.taken := by
  have count : out.coupons.length = k := by simpa using congrArg List.length order
  have fits : i.val < out.coupons.length := by omega
  let c := out.coupons[i.val]
  have same := congrArg (fun xs : List (Fin k) => xs[i.val]?) order
  have who : c.1 = i := by
    simpa only [List.getElem?_map, List.getElem?_eq_getElem fits, Option.map_some, List.finRange,
      List.getElem?_ofFn, dif_pos i.isLt, Option.some.injEq, Fin.eta] using same
  exact ⟨c, List.getElem_mem fits, who, by simp [CompactCouponBatch.award, List.getElem?_eq_getElem fits, c]⟩

theorem CompactCouponBatch.award_list (out : CompactCouponBatch k)
    (order : out.coupons.map Prod.fst = List.finRange k) :
    List.ofFn out.award = out.coupons.map (fun c => c.2.segment.taken) := by
  have count : out.coupons.length = k := by simpa using congrArg List.length order
  apply List.ext_getElem (by simp [count])
  intro i hi hj
  have fit : i < out.coupons.length := by simpa using hj
  simp [CompactCouponBatch.award, List.getElem?_eq_getElem fit]

theorem CompactCouponBatchPost.realize {v : Fin k → Valuation} {scale : Fin k → ℝ}
    {threshold : Fin k → Fin k → ℝ} {B : ℕ} {target : Fin k → ℝ} {stock : List (PricedGroup k)}
    {out : CompactCouponBatch k}
    (post : CompactCouponBatchPost v scale threshold B target (List.finRange k) stock out)
    (before : Fin k → PricedGroup k) (gap : Fin k → Fin k → ℝ)
    (support : Supports (fun i j => pricedRowValue scale i (before j)) target
      (fun i j => (B : ℝ) * threshold j i + gap i j)) :
    Supports (fun i j => pricedRowValue scale i (before j ++ out.award j)) (fun _ => 0) gap := by
  have own (i : Fin k) : pricedRowValue scale i (out.award i) = target i := by
    obtain ⟨c, present, hi, award⟩ := out.award_indexed post.order i
    simpa only [hi, award] using post.own c present
  have rival (i j : Fin k) : pricedRowValue scale i (out.award j) ≤ target j + (B : ℝ) * threshold j i := by
    obtain ⟨c, present, hj, award⟩ := out.award_indexed post.order j
    simpa only [hj, award] using post.rivals c present i
  intro i j
  simpa only [pricedRowValue_append] using (support.realize own rival) i j

theorem CompactCouponBatchPost.awards_conserve {v : Fin k → Valuation} {scale : Fin k → ℝ}
    {threshold : Fin k → Fin k → ℝ} {B : ℕ} {target : Fin k → ℝ} {stock : List (PricedGroup k)}
    {out : CompactCouponBatch k}
    (post : CompactCouponBatchPost v scale threshold B target (List.finRange k) stock out)
    {A : Type} [AddCommMonoid A] (w : Content A) :
    (∑ i, w.cells (out.award i)) + w.cells out.residue = w.cells stock.flatten := by
  have ordered := out.award_list post.order
  rw [← Content.cells_collect, ordered]
  have expand (xs : List (PricedGroup k)) : w.cells xs.flatten = (xs.map w.cells).sum := by
    induction xs with
    | nil => rfl
    | cons c cs ih => simp [ih]
  rw [expand, List.map_map]
  exact post.conservation A w

namespace CompactMenuRun

variable {q m rounds : ℕ} [NeZero k]
    {H : ChartTable k (Fin q)} {S : CompactStock H}
    (out : CompactMenuRun H S m rounds) (R : out.Run)

def couponThreshold (h i : Fin k) : ℝ :=
  ((R.snapshots.find? fun s => decide (s.center = h)).map fun s => s.training.threshold i).getD 0

theorem couponThreshold_checked (h i : Fin k) :
    0 ≤ out.couponThreshold R h i ∧
      (rounds : ℝ) * out.couponThreshold R h i ≤ R.learnedMargin i h := by
  unfold couponThreshold
  generalize test : (R.snapshots.find? fun s => decide (s.center = h)) = found
  cases found with
  | none => simpa using R.learnedMargin_nonneg i h
  | some current =>
    have available := List.mem_of_find?_eq_some test
    have equal : current.center = h := of_decide_eq_true
      (List.find?_some (p := fun s => decide (CenterSnapshot.center s = h)) test)
    have gain := R.snapshot_learned_margin available i
    exact ⟨current.training.threshold_nonneg i, equal ▸ gain⟩

theorem couponThreshold_budget {B : ℕ} (enough : B ≤ rounds) (h i : Fin k) :
    (B : ℝ) * out.couponThreshold R h i ≤ R.learnedMargin i h :=
  (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr enough) (out.couponThreshold_checked R h i).1).trans
    (out.couponThreshold_checked R h i).2

def couponStock : List (PricedGroup k) := R.remaining.toList.map H.cells

theorem couponStock_flatten : (out.couponStock R).flatten = TrainingFeatureTable.compactRetained R := by
  rw [couponStock, TrainingFeatureTable.compactRetained, List.flatMap_def]
  rfl

theorem couponStock_sound {v : Fin k → Valuation}
    (valid : (compactTrainingTable H out.samples).Valid v) :
    ∀ p ∈ out.couponStock R, Sound v p := by
  intro p hp
  obtain ⟨g, _, rfl⟩ := List.mem_map.mp hp
  exact valid.1 g

structure ProtectedCoupons (k : ℕ) where
  awards : Fin k → PricedGroup k
  physical : CompactCouponBatch k

def protectedCouponDialogue (irregular : List (PricedGroup k))
    (C : CleanupSelection S.physicalScale (out.cleanupItems R irregular) (4 / (q : ℝ)))
    (B : ℕ) {cap : ℕ} (seeds : Fin k → Fin cap → UnitPoint × UnitPoint) :
    Dialogue (Fin k) (Option (ProtectedCoupons k)) :=
  (compactCouponBatch S.physicalScale (out.couponThreshold R) B (out.compactCouponTarget R irregular C)
    seeds (List.finRange k) (out.couponStock R)).bind fun result =>
    .ret (result.map fun bought =>
      ⟨fun j => C.appendAwards (out.paidAwards R) j ++ bought.award j, bought⟩)

theorem protectedCouponDialogue_checked {v : Fin k → Valuation}
    (valid : (compactTrainingTable H out.samples).Valid v)
    (irregular : List (PricedGroup k))
    (irr : IrregularItemsPost v H (compactIrregular H).toList irregular)
    (C : CleanupSelection S.physicalScale (out.cleanupItems R irregular) (4 / (q : ℝ)))
    (B : ℕ) (enough : B ≤ rounds) {cap : ℕ} (seeds : Fin k → Fin cap → UnitPoint × UnitPoint)
    (hq : 0 < q) (fine : 1024 * ((rounds : ℝ) + 1) * (k : ℝ) ^ 2 ≤ (q : ℝ)) :
    Dialogue.Checked v (fun result => ∀ purchased, result = some purchased →
      (∀ j, Sound v (purchased.awards j)) ∧ Sound v purchased.physical.residue ∧
      Supports (fun i j => pricedRowValue S.physicalScale i (purchased.awards j))
        (fun _ => 0) R.crossGap ∧
      (out.couponStock R).length ≤ purchased.physical.untouched.length + B * k ∧
      CompactCouponBatchPost v S.physicalScale (out.couponThreshold R) B
        (out.compactCouponTarget R irregular C) (List.finRange k) (out.couponStock R) purchased.physical ∧
      ∀ (A : Type) [AddCommMonoid A] (w : Content A),
        (∑ i, w.cells (purchased.awards i)) + w.cells purchased.physical.residue =
          ∑ p, w.cells (H.cells p))
      (k * (cap * (2 * (k + 1)))) (out.protectedCouponDialogue R irregular C B seeds) := by
  have before := out.compactBeforeCoupon R irregular C valid irr hq fine
  have accepted := compactCouponBatch_checked v S.physicalScale (out.couponThreshold R)
    (fun h i => (out.couponThreshold_checked R h i).1) B (out.compactCouponTarget R irregular C)
    seeds (List.finRange k) (out.couponStock R) (out.couponStock_sound R valid)
  have safety : Supports (fun i j => pricedRowValue S.physicalScale i (C.appendAwards (out.paidAwards R) j))
      (out.compactCouponTarget R irregular C) (fun i j => (B : ℝ) * out.couponThreshold R j i + R.crossGap i j) := by
    intro i j
    have prior := before.2.2 i j
    dsimp only at prior ⊢
    linarith only [prior, out.couponThreshold_budget R enough j i]
  unfold protectedCouponDialogue
  rw [List.length_finRange] at accepted
  simpa only [Nat.add_zero] using accepted.bind (n := 0)
    (fun result => .ret (result.map fun bought =>
      ProtectedCoupons.mk (fun j => C.appendAwards (out.paidAwards R) j ++ bought.award j) bought))
    (p' := fun (result : Option (ProtectedCoupons k)) => ∀ purchased, result = some purchased →
      (∀ j, Sound v (purchased.awards j)) ∧ Sound v purchased.physical.residue ∧
      Supports (fun i j => pricedRowValue S.physicalScale i (purchased.awards j))
        (fun _ => 0) R.crossGap ∧
      (out.couponStock R).length ≤ purchased.physical.untouched.length + B * k ∧
      CompactCouponBatchPost v S.physicalScale (out.couponThreshold R) B
        (out.compactCouponTarget R irregular C) (List.finRange k) (out.couponStock R) purchased.physical ∧
      ∀ (A : Type) [AddCommMonoid A] (w : Content A),
        (∑ i, w.cells (purchased.awards i)) + w.cells purchased.physical.residue =
          ∑ p, w.cells (H.cells p))
    (fun result checked => .ret (by
      intro purchased he
      cases result with
      | none => simp at he
      | some bought =>
        simp only [Option.map_some, Option.some.injEq] at he
        subst purchased
        have cert := checked bought rfl
        refine ⟨?_, cert.residue_sound, cert.realize _ _ safety, by simpa using cert.touched, cert, ?_⟩
        · intro j c hc i
          rcases List.mem_append.mp hc with prev | paid
          · exact before.1 j c prev i
          · obtain ⟨segment, hit, _, awarded⟩ := bought.award_indexed cert.order j
            rw [awarded] at paid
            exact cert.awards_sound segment hit c paid i
        · intro A _ w
          have full := out.compactBeforeCoupon_content R irregular C valid irr hq fine w
          have settled := cert.awards_conserve w
          rw [out.couponStock_flatten R] at settled
          change (∑ i, w.cells (C.appendAwards (out.paidAwards R) i ++ bought.award i)) +
            w.cells bought.residue = _
          simp only [Content.cells_append, Finset.sum_add_distrib]
          rw [add_assoc, settled]
          exact full))

end CompactMenuRun

end
end Cake.Cubic
