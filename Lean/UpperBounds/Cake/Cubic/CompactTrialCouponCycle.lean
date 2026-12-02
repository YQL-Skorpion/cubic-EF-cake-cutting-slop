import Cake.Cubic.CompactTrialCoupon
import Mathlib.Data.List.Perm.Subperm
import Cake.Cubic.WeightedTags
import Mathlib.Data.List.Rotate

/-! A compact coupon starts in a parent drawn with its own-value weight,
then uses the circular ordering of the available whole parents. Trials
are bounded by the explicitly supplied list of proposal seeds. -/

namespace Cake.Cubic

open NearCubic NearCubic.Physical
open scoped BigOperators Classical
noncomputable section

variable {k : ℕ}

structure CompactSelectedCoupon (k : ℕ) where
  firstParent : PricedGroup k
  lastParent : PricedGroup k
  segment : SegmentedCoupon k

def compactCycleWeights (owner : Fin k) (groups : List (PricedGroup k)) (i : Fin groups.length) : ℝ :=
  total owner (groups.get i) / total owner groups.flatten

def compactCycleProposal (scale : Fin k → ℝ) (owner : Fin k) (threshold : Fin k → ℝ)
    (B : ℕ) (groups : List (PricedGroup k)) (seed : UnitPoint × UnitPoint) (target : ℝ) :
    Dialogue (Fin k) (Option (CompactSelectedCoupon k)) :=
  if someGroup : 0 < groups.length then
    let index := weightedTag (compactCycleWeights owner groups) ⟨0, someGroup⟩ seed.1
    match groups.rotate index.val with
    | [] => .ret none
    | first :: rest =>
      (compactCouponProposal scale owner threshold B first rest seed.2 target).bind fun res =>
        .ret (res.map fun a => ⟨first, rest[a.whole.length]?.getD [], a⟩)
  else .ret none

private theorem rotate_content {A : Type} [AddCommMonoid A] (w : Content A)
    (groups : List (PricedGroup k)) (j : ℕ) :
    w.cells (groups.rotate j).flatten = w.cells groups.flatten := by
  have toSum (xs : List (PricedGroup k)) : w.cells xs.flatten = (xs.map w.cells).sum := by
    induction xs with
    | nil => rfl
    | cons a t ih => rw [List.flatten_cons, Content.cells_append, ih, List.map_cons, List.sum_cons]
  rw [toSum, toSum]
  exact ((groups.rotate_perm j).map w.cells).sum_eq

structure CompactCyclePost (v : Fin k → Valuation) (scale : Fin k → ℝ) (owner : Fin k)
    (threshold : Fin k → ℝ) (B : ℕ) (groups : List (PricedGroup k)) (target : ℝ)
    (out : CompactSelectedCoupon k) : Prop where
  exact_price : pricedRowValue scale owner out.segment.taken = target
  rival_price : ∀ i, pricedRowValue scale i out.segment.taken ≤ target + (B : ℝ) * threshold i
  sound : Sound v out.segment.taken
  leftover_sound : Sound v out.segment.startPrefix ∧ Sound v out.segment.lastSuffix
  remaining : ∀ g ∈ out.segment.trailing, g ∈ groups
  group_count : out.segment.trailing.length + (out.segment.whole.length + 2) = groups.length
  taken_cap : ∀ i x, 0 ≤ x → (∀ g ∈ groups, total i g ≤ x) → total i out.segment.taken ≤ (B : ℝ) * x
  original : out.firstParent ∈ groups ∧ out.lastParent ∈ groups
  boundary : CompactCouponPass scale owner threshold B out.segment
  first_split : Split (out.firstParent.map Cell.interval)
    (out.segment.startPrefix.map Cell.interval) (out.segment.startSuffix.map Cell.interval)
  last_split : Split (out.lastParent.map Cell.interval)
    (out.segment.lastPrefix.map Cell.interval) (out.segment.lastSuffix.map Cell.interval)
  first_values : ∀ i, total i out.segment.startPrefix + total i out.segment.startSuffix = total i out.firstParent
  last_values : ∀ i, total i out.segment.lastPrefix + total i out.segment.lastSuffix = total i out.lastParent
  first_content : ∀ (A : Type) [AddCommMonoid A] (w : Content A),
    w.cells out.segment.startPrefix + w.cells out.segment.startSuffix = w.cells out.firstParent
  last_content : ∀ (A : Type) [AddCommMonoid A] (w : Content A),
    w.cells out.segment.lastPrefix + w.cells out.segment.lastSuffix = w.cells out.lastParent
  conservation : ∀ (A : Type) [AddCommMonoid A] (w : Content A),
    w.cells out.segment.taken + w.cells out.segment.left = w.cells groups.flatten
  parent_subperm : List.Subperm (out.firstParent :: out.lastParent :: out.segment.trailing) groups

theorem compactCycleProposal_checked (v : Fin k → Valuation) (scale : Fin k → ℝ) (owner : Fin k)
    (threshold : Fin k → ℝ) (positive : ∀ i, 0 ≤ threshold i) (B : ℕ)
    (groups : List (PricedGroup k)) (sound : ∀ g ∈ groups, Sound v g) (seed : UnitPoint × UnitPoint)
    (target : ℝ) :
    Dialogue.Checked v (fun result => ∀ out, result = some out →
      CompactCyclePost v scale owner threshold B groups target out)
      (2 * (k + 1)) (compactCycleProposal scale owner threshold B groups seed target) := by
  unfold compactCycleProposal
  split
  next nonempty =>
    let index := weightedTag (compactCycleWeights owner groups) ⟨0, nonempty⟩ seed.1
    change Dialogue.Checked v _ _ (match groups.rotate index.val with
      | [] => .ret none
      | first :: rest =>
        (compactCouponProposal scale owner threshold B first rest seed.2 target).bind fun res =>
          .ret (res.map fun a => CompactSelectedCoupon.mk first (rest[a.whole.length]?.getD []) a))
    cases hRing : groups.rotate index.val with
    | nil => exact .ret (by simp)
    | cons first rest =>
      have sub (g : PricedGroup k) (hg : g ∈ first :: rest) : g ∈ groups :=
        List.mem_rotate.mp (hRing.symm ▸ hg)
      have restSound (g : PricedGroup k) (hg : g ∈ rest) :=
        sound g (sub g (List.mem_cons_of_mem _ hg))
      have h := compactCouponProposal_checked v scale owner threshold positive B first rest seed.2 target
        (sound first (sub first (by simp))) restSound
      simpa only [Nat.add_zero] using h.bind (n := 0)
        (p' := fun result => ∀ out, result = some out →
          CompactCyclePost v scale owner threshold B groups target out)
        (fun res => .ret (res.map fun a => ⟨first, rest[a.whole.length]?.getD [], a⟩))
        (fun result ok => .ret (by
          intro out eq
          cases result with
          | none => simp at eq
          | some a =>
            have cert := ok a rfl
            have scopes := cert.certified.sound restSound
            have startCert := cert.certified.1
            obtain ⟨hit, find, pos, middle, trailing, endCert⟩ := cert.certified.2
            have hOrder := (endGroup_spec _ _ _ find pos).1
            have readLast : rest[a.whole.length]?.getD [] = hit.group := by
              rw [← hOrder, middle, List.getElem?_append_right (by rfl), Nat.sub_self]
              rfl
            simp only [Option.map_some, Option.some.injEq] at eq
            subst out
            refine ⟨cert.exact_price, cert.rival_price, scopes.1, ⟨startCert.1, endCert.2.1⟩,
              ?_, ?_, ?_, ?_, cert.pass, startCert.2.2.1, ?_, startCert.2.2.2.2, ?_, ?_, ?_, ?_, ?_⟩
            · intro g hg
              rw [trailing] at hg
              exact sub g (List.mem_cons_of_mem _ (hOrder ▸ List.mem_append_right _ (List.mem_cons_of_mem _ hg)))
            · have hlen := congrArg List.length hOrder
              have ringLen := congrArg List.length hRing
              rw [List.length_append, List.length_cons] at hlen
              rw [List.length_rotate, List.length_cons] at ringLen
              rw [middle, trailing]
              omega
            · intro i x nonneg bound
              have endMember : hit.group ∈ groups :=
                sub _ (List.mem_cons_of_mem _ (hOrder ▸ List.mem_append_right _ (by simp)))
              have startLe : total i a.startSuffix ≤ x := by
                have h := startCert.2.2.2.2 i
                have p := total_nonneg v _ startCert.1 i
                have cap := bound first (sub _ (by simp))
                linarith only [h, p, cap]
              have endLe : total i a.lastPrefix ≤ x := by
                have h := endCert.2.2.2.2 i
                have p := total_nonneg v _ endCert.2.1 i
                have cap := bound _ endMember
                linarith only [h, p, cap]
              have sumLe (l : List (PricedGroup k)) (hl : ∀ g ∈ l, g ∈ groups) :
                  total i l.flatten ≤ (l.length : ℝ) * x := by
                induction l with
                | nil => simp [total]
                | cons g gs ih =>
                  have head := bound g (hl g (by simp))
                  have next := ih (fun h hm => hl h (List.mem_cons_of_mem _ hm))
                  simp only [List.flatten_cons, total_append, List.length_cons, Nat.cast_add, Nat.cast_one, add_mul,
                    one_mul]
                  linarith only [head, next]
              have midLe := sumLe a.whole fun g hg =>
                sub _ (List.mem_cons_of_mem _ (hOrder ▸ List.mem_append_left _ (middle ▸ hg)))
              have count : (a.whole.length : ℝ) + 2 ≤ B := by exact_mod_cast cert.pass.count
              have countX := mul_le_mul_of_nonneg_right count nonneg
              simp only [SegmentedCoupon.taken, total_append]
              nlinarith only [startLe, endLe, midLe, countX]
            · rw [readLast]
              exact ⟨sub first (by simp), sub hit.group (List.mem_cons_of_mem _
                (hOrder ▸ List.mem_append_right _ (by simp)))⟩
            · rw [readLast]
              exact endCert.2.2.1
            · rw [readLast]
              exact endCert.2.2.2.2
            · intro A _ w
              exact startCert.2.2.1.conserves w
            · intro A _ w
              rw [readLast]
              exact endCert.2.2.1.conserves w
            · intro A _ w
              exact (cert.certified.conserves w).trans
                ((congrArg (fun l => w.cells l.flatten) hRing.symm).trans (rotate_content w groups index.val))
            · have ordered : (first :: (hit.whole ++ hit.group :: hit.trailing)).Perm groups := by
                rw [hOrder, ← hRing]
                exact groups.rotate_perm index.val
              rw [readLast, trailing]
              exact ((List.sublist_append_right _ _).cons_cons first).subperm.trans ordered.subperm))
  next _ =>
    exact .ret (by simp)

def compactCycleProposals (scale : Fin k → ℝ) (owner : Fin k) (threshold : Fin k → ℝ)
    (B : ℕ) (groups : List (PricedGroup k)) (target : ℝ) :
    List (UnitPoint × UnitPoint) → Dialogue (Fin k) (Option (CompactSelectedCoupon k))
  | [] => .ret none
  | seed :: later =>
    (compactCycleProposal scale owner threshold B groups seed target).bind fun result =>
      match result with
      | some out => .ret (some out)
      | none => compactCycleProposals scale owner threshold B groups target later

theorem compactCycleProposals_checked (v : Fin k → Valuation) (scale : Fin k → ℝ) (owner : Fin k)
    (threshold : Fin k → ℝ) (positive : ∀ i, 0 ≤ threshold i) (B : ℕ)
    (groups : List (PricedGroup k)) (sound : ∀ g ∈ groups, Sound v g) (target : ℝ)
    (seeds : List (UnitPoint × UnitPoint)) :
    Dialogue.Checked v (fun result => ∀ out, result = some out →
      CompactCyclePost v scale owner threshold B groups target out)
      (seeds.length * (2 * (k + 1))) (compactCycleProposals scale owner threshold B groups target seeds) := by
  induction seeds with
  | nil => exact .ret (by simp)
  | cons seed later ih =>
    simp only [compactCycleProposals, List.length_cons]
    rw [Nat.add_mul, Nat.one_mul, Nat.add_comm (later.length * (2 * (k + 1)))]
    apply (compactCycleProposal_checked v scale owner threshold positive B groups sound seed target).bind
    intro out good
    cases out with
    | none => exact ih
    | some out => exact .ret good

end
end Cake.Cubic
