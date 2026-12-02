import Cake.Cubic.DrainTrialPlan

/-! The last planning step accepts physically certified coupons, attaches
them to the cleanup awards, and returns the unspent part of the reservation. -/

namespace Cake.Cubic

open NearCubic NearCubic.Physical Finset
open scoped BigOperators Classical

noncomputable section

variable {n r : ℕ} {A : Fin n → Type*}

namespace DrainTrialInput

variable {D : DrainTrialInput n} {v : Fin n → Valuation} (V : D.Valid v)
  (S : D.SampleInput A) (sv : S.Valid (v := v))
  (start : ∀ h, Fin r → DrainReserve.Start (survivors V S sv) h)

theorem reserveChart_sound (h : Fin n) : Sound v (reserveChart V S sv start h) :=
  DrainReserve.reserved_sound _ _ _ (fun h g _ => (sv.priced h).1 g) h

theorem beforeCoupon_sound (h : Fin n) : Sound v (beforeCoupon V S sv start h) := by
  intro c hc i
  rcases List.mem_append.mp hc with hm | hm
  · exact afterWhole_sound V S sv h c hm i
  · exact (cleaned V S sv start).awards_sound
      (fun p => cleanupItems_sound V S sv start (List.get_mem _ p)) h c hm i

theorem beforeCoupon_support :
    Supports (fun i j => pricedRowValue D.scale i (beforeCoupon V S sv start j)) (target V S sv start)
      (fun i j => excess V S sv i j + D.baseMargin i j) :=
  (cleaned V S sv start).support_before_coupon
    (fun p => cleanupItems_sound V S sv start (List.get_mem _ p)) _ _ _ _ (afterWhole_support V S sv)

theorem beforeCoupon_conserves {B : Type*} [AddCommMonoid B] (w : Content B) :
    (∑ h, w.cells (beforeCoupon V S sv start h)) + w.cells (reserveBank V S sv start) =
      D.entryContent w := by
  let L := trained V S sv
  have trained := L.conserve w sv.priced
  have trainOriginal := training_content V S sv w
  change w.cells L.original = _ at trainOriginal
  rw [trainOriginal] at trained
  have payment := DrainWholePay.conserves D.scale (credit V S sv)
    (DrainStock.payment D.scale D.groups) w (fun i => (credit_bounds V S sv i).1) (beforeWhole V S sv)
  change (∑ i, w.cells (afterWhole V S sv i)) + (∑ i, w.cells (wholeCleanup V S sv i).flatten) = _ at payment
  have before : ∑ i, w.cells (beforeWhole V S sv i) = (∑ i, w.cells (D.baseAwards i)) + ∑ i, w.cells (L.awards i) := by
    simp [beforeWhole, L, Finset.sum_add_distrib]
  rw [before] at payment
  have stock (i : Fin n) : w.cells (DrainStock.training D.scale D.groups i).flatten +
      w.cells (DrainStock.payment D.scale D.groups i).flatten = w.cells (D.groups i).flatten := by
    rw [← Content.cells_append, ← List.flatten_append, DrainStock.order]
  have stocksum := Finset.sum_congr rfl (fun i (_ : i ∈ (Finset.univ : Finset (Fin n))) => stock i)
  rw [Finset.sum_add_distrib] at stocksum
  have flat (xs : List (List (PricedGroup n))) :
      xs.flatten.flatten = (xs.map List.flatten).flatten := by
    induction xs with
    | nil => rfl
    | cons a b ih => simp [ih]
  have wholeCleanupContent : w.cells (List.ofFn (wholeCleanup V S sv)).flatten.flatten =
      ∑ i, w.cells (wholeCleanup V S sv i).flatten := by
    rw [flat, List.map_ofFn, Content.cells_collect]
    rfl
  have reserveSplit : w.cells (DrainReserve.cleanup (survivors V S sv) (fun h => (S.table h).stock) start).flatten +
      w.cells (reserveBank V S sv start) = w.cells L.retained := by
    rw [DrainReserve.cleanup, flat, List.map_ofFn, reserveBank, Content.cells_collect, Content.cells_collect,
      ← Finset.sum_add_distrib, DrainTrainingLedger.retained, Content.cells_collect]
    apply Finset.sum_congr rfl
    intro h _
    exact DrainReserve.split_conserves _ _ _ w h
  have hcleanup := (cleaned V S sv start).conserve_appended w (afterWhole V S sv)
  change (∑ h, w.cells (beforeCoupon V S sv start h)) = _ at hcleanup
  rw [hcleanup, cleanupItems, entryContent]
  simp only [List.flatten_append, Content.cells_append, wholeCleanupContent]
  calc
    _ = ((∑ h, w.cells (afterWhole V S sv h)) + ∑ i, w.cells (wholeCleanup V S sv i).flatten) +
        w.cells D.baseCleanup.flatten + w.cells L.cleanup.flatten +
          (w.cells (DrainReserve.cleanup (survivors V S sv) (fun h => (S.table h).stock) start).flatten +
            w.cells (reserveBank V S sv start)) := by abel
    _ = (∑ h, w.cells (D.baseAwards h)) + w.cells D.baseCleanup.flatten +
        ((∑ h, w.cells (L.awards h)) + w.cells L.cleanup.flatten + w.cells L.retained) +
        ∑ i, w.cells (DrainStock.payment D.scale D.groups i).flatten := by rw [payment, reserveSplit]; abel
    _ = _ := by rw [trained, add_assoc, stocksum]

structure CouponResult (n : ℕ) where
  coupon : Fin n → PricedGroup n
  unspent : Fin n → PricedGroup n

/-- A successful set of proposals pays the recorded targets, passes the
rival-value test, and carves actual pieces out of the reserved charts. -/
structure CouponResult.Certified (P : CouponResult n) : Prop where
  own : ∀ i, pricedRowValue D.scale i (P.coupon i) = target V S sv start i
  rivals : ∀ i j, pricedRowValue D.scale i (P.coupon j) ≤ target V S sv start j + excess V S sv i j
  couponSound : ∀ i, Sound v (P.coupon i)
  restSound : ∀ i, Sound v (P.unspent i)
  carve : ∀ {B : Type} [AddCommMonoid B] (w : Content B) i,
    w.cells (P.coupon i) + w.cells (P.unspent i) = w.cells (reserveChart V S sv start i)

def finish (P : CouponResult n) (i : Fin n) : PricedGroup n := beforeCoupon V S sv start i ++ P.coupon i

def residue (P : CouponResult n) : PricedGroup n := (List.ofFn P.unspent).flatten

theorem finish_support (P : CouponResult n) (cert : P.Certified V S sv start) :
    Supports (fun i j => pricedRowValue D.scale i (finish V S sv start P j)) (fun _ => 0) D.baseMargin := by
  have h := (beforeCoupon_support V S sv start).realize cert.own cert.rivals
  intro i j
  simpa [finish, pricedRowValue_append] using h i j

theorem finish_sound (P : CouponResult n) (cert : P.Certified V S sv start) (h : Fin n) :
    Sound v (finish V S sv start P h) := by
  intro c hc i
  rcases List.mem_append.mp hc with hm | hm
  · exact beforeCoupon_sound V S sv start h c hm i
  · exact cert.couponSound h c hm i

theorem residue_sound (P : CouponResult n) (cert : P.Certified V S sv start) :
    Sound v (residue P) := by
  intro c mem i
  obtain ⟨part, hp, hc⟩ := List.mem_flatten.mp mem
  obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hp
  exact cert.restSound j c hc i

private theorem carve_value (P : CouponResult n) (cert : P.Certified V S sv start) (i j : Fin n) :
    total i (P.coupon j) + total i (P.unspent j) = total i (reserveChart V S sv start j) := by
  have eq := cert.carve (byValue (v i)) j
  simpa only [cells_actual (cert.couponSound j), cells_actual (cert.restSound j),
    cells_actual (reserveChart_sound V S sv start j)] using eq

theorem residue_positive (P : CouponResult n) (cert : P.Certified V S sv start) (nonempty : 0 < r) (i : Fin n) :
    0 < total i (residue P) := by
  have ownRest : 0 < total i (P.unspent i) := by
    have old := reserve_has_value V S sv start nonempty i
    have bound := (target_bounds V S sv start i).2
    have face := cert.own i
    have eq := carve_value V S sv start P cert i i
    dsimp only [pricedRowValue] at old face
    rw [← eq, mul_add, face] at old
    have pos : 0 < D.scale i * total i (P.unspent i) := by linarith [V.unitPositive]
    exact (mul_pos_iff_of_pos_left (V.scalePositive i)).mp pos
  have sum : total i (residue P) = ∑ j, total i (P.unspent j) := by
    rw [← cells_actual (residue_sound V S sv start P cert), residue, Content.cells_collect]
    simp_rw [cells_actual (cert.restSound _)]
  rw [sum]
  exact ownRest.trans_le (Finset.single_le_sum
    (fun j _ => total_nonneg v _ (cert.restSound j) i) (Finset.mem_univ i))

theorem residue_cap (P : CouponResult n) (cert : P.Certified V S sv start)
    (normalize : Fin n → ℝ) (nonneg : ∀ i, 0 ≤ normalize i) (cap : ℝ)
    (test : reserveAccept V S sv start normalize cap) (i : Fin n) : normalize i * total i (residue P) ≤ cap := by
  have c : total i (residue P) + ∑ j, total i (P.coupon j) = total i (reserveBank V S sv start) := by
    rw [← cells_actual (residue_sound V S sv start P cert), residue, Content.cells_collect, ← Finset.sum_add_distrib,
      ← cells_actual (by
        intro x hx j
        obtain ⟨part, hp, hm⟩ := List.mem_flatten.mp hx
        obtain ⟨h, rfl⟩ := List.mem_ofFn.mp hp
        exact reserveChart_sound V S sv start h x hm j),
      reserveBank, Content.cells_collect]
    apply Finset.sum_congr rfl
    intro j _
    rw [cells_actual (cert.restSound j), cells_actual (reserveChart_sound V S sv start j)]
    linarith [carve_value V S sv start P cert i j]
  have nonnegCoupon := Finset.sum_nonneg (s := (Finset.univ : Finset (Fin n)))
    (fun j _ => total_nonneg v _ (cert.couponSound j) i)
  exact (mul_le_mul_of_nonneg_left (by linarith only [c, nonnegCoupon]) (nonneg i)).trans (test i)

theorem finish_conserves (P : CouponResult n) (cert : P.Certified V S sv start)
    {B : Type} [AddCommMonoid B] (w : Content B) :
    (∑ i, w.cells (finish V S sv start P i)) + w.cells (residue P) = D.entryContent w := by
  rw [← beforeCoupon_conserves V S sv start w]
  simp only [finish, Content.cells_append, Finset.sum_add_distrib, residue, reserveBank, Content.cells_collect, add_assoc]
  congr 1
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => cert.carve w i

/-- At every physical point the result and residue count exactly the
input material, so an initially disjoint input remains disjoint. -/
theorem finish_points (P : CouponResult n) (cert : P.Certified V S sv start)
    (x : ℝ) (input : D.entryContent (atPoint x) ≤ 1) :
    (∑ i, (atPoint x).cells (finish V S sv start P i)) + (atPoint x).cells (residue P) ≤ 1 := by
  rw [finish_conserves V S sv start P cert]
  exact input

end DrainTrialInput

end

end Cake.Cubic
