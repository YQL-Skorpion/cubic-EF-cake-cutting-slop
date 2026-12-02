import Cake.Cubic.DrainCouponBatch
import Batteries.Tactic.OpenPrivate

/-! Every Cut in the coupon collection fits the remaining physical
interval, for each possible legal response history. -/

namespace Cake.Cubic

open NearCubic NearCubic.Physical NearCubic.Dialogue IntervalRW Set
open scoped Classical
noncomputable section

open private readings from Cake.NearCubic.PhysicalCut

variable {n : ℕ}

private theorem readings_feasible {X : Type} (v : Fin n → Valuation) (c : Component)
    (ids : List (Fin n)) (k : List ℝ → Dialogue (Fin n) X) (safe : ∀ x, Feasible v (k x)) :
    Feasible v (readings c ids k) := by
  induction ids generalizing k with
  | nil => simpa only [readings] using safe []
  | cons i ids ih =>
    rw [readings]
    apply Feasible.ask
    · trivial
    · intro reply _
      cases reply with
      | value t => exact ih _ (fun x => safe (t :: x))
      | cut _ => exact ih _ (fun x => safe (0 :: x))

theorem chartSplit_feasible (v : Fin n → Valuation) (i : Fin n) (C : List (Cell n))
    (cached : Sound v C) (a : ℝ) (lower : 0 ≤ a) (upper : a ≤ total i C) :
    Feasible v (split i a C) := by
  induction C generalizing a with
  | nil => exact .ret _
  | cons c cs ih =>
    have tail : Sound v cs := fun d hd => cached d (List.mem_cons_of_mem _ hd)
    simp only [split]
    split
    · exact .ret _
    next positive =>
      split
      next skip =>
        have rest : a - c.mass i ≤ total i cs := by
          change a ≤ c.mass i + total i cs at upper
          linarith
        exact (ih tail _ (sub_nonneg.mpr skip) rest).bind_all _ (fun _ => .ret _)
      next inside =>
        apply Feasible.ask
        · change max a 0 ≤ (v i).mass c.interval.left.val 1
          rw [max_eq_left lower]
          have cache := cached c (List.mem_cons_self ..) i
          have later := (v i).mass_add c.interval.order c.interval.right.property.2
          have nonnegative := (v i).mass_nonneg c.interval.right (⟨1, by constructor <;> norm_num⟩ : UnitPoint)
          change c.mass i = (v i).mass c.interval.left.val c.interval.right.val at cache
          linarith only [lt_of_not_ge inside, cache, later, nonnegative]
        · intro reply _
          cases reply with
          | value _ => exact .ret _
          | cut e =>
            cases e with
            | none => exact .ret _
            | some y =>
              by_cases point : y ∈ Icc c.interval.left.val c.interval.right.val
              · simp only [dif_pos point]
                exact readings_feasible v _ _ _ (fun _ => .ret _)
              · simp only [dif_neg point]
                exact .ret _

theorem segmentedCoupon_feasible (v : Fin n → Valuation) (owner : Fin n)
    (first : PricedGroup n) (rest : List (PricedGroup n)) (seed : UnitPoint) (target : ℝ)
    (firstSound : Sound v first) (restSound : ∀ g ∈ rest, Sound v g)
    (pastFirst : total owner first < target) :
    Feasible v (segmentedCoupon owner first rest seed target) := by
  have firstNonnegative := total_nonneg v first firstSound owner
  have startNonnegative := mul_nonneg seed.property.1 firstNonnegative
  have startUpper := mul_le_of_le_one_left firstNonnegative seed.property.2
  unfold segmentedCoupon
  apply (chartSplit_feasible v owner first firstSound _ startNonnegative startUpper).bind_checked
    (split_checked v owner _ _ firstSound startNonnegative startUpper)
  rintro ⟨L, R⟩ startOK
  have balance := startOK.2.2.2.2 owner
  have prefixValue := total_nonneg v L startOK.1 owner
  have positive : 0 < target - total owner R := by dsimp at balance; linarith
  cases eq : endGroup (total owner) (target - total owner R) rest with
  | none => exact .ret _
  | some hit =>
    have cert := endGroup_spec _ rest _ eq positive
    have sound : Sound v hit.group :=
      restSound hit.group (cert.1 ▸ List.mem_append_right _ (List.mem_cons_self ..))
    exact (chartSplit_feasible v owner _ sound _ cert.2.2.1.le cert.2.2.2).bind_all _ (fun _ => .ret _)

namespace DrainTrialInput

variable {r : ℕ} {A : Fin n → Type*} {D : DrainTrialInput n} {v : Fin n → Valuation}
  (V : D.Valid v) (S : D.SampleInput A) (sv : S.Valid (v := v))
  (start : ∀ h, Fin r → DrainReserve.Start (survivors V S sv) h)

theorem proposal_feasible (h : Fin n) (j : Fin r) (seed : UnitPoint) :
    Feasible v (proposal V S sv start h j seed) := by
  have first := candidate_group_bounds V S sv start h j (firstGroup_mem V S sv start h j)
  have scale := V.scalePositive h
  have low := (target_bounds V S sv start h).1
  have firstCap := first.2.2.1
  dsimp only [pricedRowValue] at firstCap
  apply segmentedCoupon_feasible _ _ _ _ _ _ first.1
    (fun g mem => (candidate_group_bounds V S sv start h j (nextGroups_mem V S sv start h j mem)).1)
  rw [lt_div_iff₀ scale, mul_comm]
  linarith [V.unitPositive]

theorem testedProposal_feasible (h : Fin n) (j : Fin r) (seed : UnitPoint) :
    Feasible v (testedProposal V S sv start h j seed) :=
  (proposal_feasible V S sv start h j seed).bind_all _ (fun _ => .ret _)

theorem firstTestedCoupon_feasible (h : Fin n) (seeds : List (CouponAttempt r)) :
    Feasible v (firstTestedCoupon V S sv start h seeds) := by
  induction seeds with
  | nil => exact .ret _
  | cons seed rest ih =>
    apply (testedProposal_feasible V S sv start h seed.1 seed.2).bind_all
    intro result
    cases result with
    | none => exact ih
    | some _ => exact .ret _

theorem couponBatchDialogue_feasible [NeZero r] (m : ℕ) (seed : Fin (n*m+n*m) → UnitPoint) :
    Feasible v (couponBatchDialogue V S sv start m seed) :=
  Feasible.gather (fun h => firstTestedCoupon_feasible V S sv start h (couponSeedLists n m r seed h))

theorem couponBatchMachine_cuts_feasible [NeZero r] (m : ℕ)
    (render : CouponCollection n r → Allocation (Fin n)) (fallback : Allocation (Fin n)) {h : History}
    (past : (couponBatchMachine V S sv start m render fallback).compile.LegalTrace v h)
    {i : Fin n} {x : UnitPoint} {a : RequestedValue}
    (tag : (couponBatchMachine V S sv start m render fallback).compile.command h = Instruction.ask (.inr (i,x,a))) :
    a.val ≤ (v i).mass x.val 1 :=
  seededMachine_cuts_feasible (borel_couponBatchDialogue V S sv start m) () render fallback
    (couponBatchDialogue_feasible V S sv start m) past tag

end DrainTrialInput
end
end Cake.Cubic
