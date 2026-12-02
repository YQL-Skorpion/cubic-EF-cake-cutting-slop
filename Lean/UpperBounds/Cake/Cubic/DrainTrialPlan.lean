import Cake.Cubic.DrainTrialStock
import Cake.Cubic.DrainTrialReserve
import Cake.Cubic.DrainTrialCleanupSelection

/-! Pure planning at the drain's three random boundaries: recorded training
samples, candidate block starts, and tested coupon proposals. The planner
preserves any additive physical content, including the count of each point. -/

namespace Cake.Cubic

open NearCubic NearCubic.Physical Finset
open scoped BigOperators Classical

noncomputable section

variable {n r : ℕ} {A : Fin n → Type*}

structure DrainTrialInput (n : ℕ) where
  scale : Fin n → ℝ
  u : ℝ
  groups : Fin n → List (PricedGroup n)
  baseAwards : Fin n → PricedGroup n
  baseCredit : Fin n → ℝ
  baseMargin : Fin n → Fin n → ℝ
  baseCleanup : List (PricedGroup n)

namespace DrainTrialInput

variable (D : DrainTrialInput n)

abbrev Index (h : Fin n) := DrainStock.Index D.scale D.groups h

structure Valid (v : Fin n → Valuation) : Prop where
  population : 2 ≤ n
  unitPositive : 0 < D.u
  unitSmall : D.u ≤ 1 / (1024 * (n : ℝ) ^ 2)
  scalePositive : ∀ i, 0 < D.scale i
  groupSound : ∀ h g, g ∈ D.groups h → Sound v g
  groupBounds : ∀ h g, g ∈ D.groups h →
    D.u ≤ pricedRowValue D.scale h g ∧ pricedRowValue D.scale h g ≤ 2 * D.u ∧
      ∀ i, pricedRowValue D.scale i g ≤ pricedRowValue D.scale h g
  portfolio : ∀ h, 3 / (8 * (n : ℝ)) ≤ pricedRowValue D.scale h (D.groups h).flatten
  baseSound : ∀ i, Sound v (D.baseAwards i)
  baseSupport : Supports (fun i j => pricedRowValue D.scale i (D.baseAwards j)) D.baseCredit D.baseMargin
  baseCreditBounds : ∀ i, 0 ≤ D.baseCredit i ∧ D.baseCredit i ≤ 1 / (16 * (n : ℝ)) + D.u
  baseCleanupSound : ∀ g ∈ D.baseCleanup, Sound v g
  baseCleanupBound : ∀ i g, g ∈ D.baseCleanup → pricedRowValue D.scale i g ≤ 2 * D.u

def entryContent {B : Type*} [AddCommMonoid B] (w : Content B) : B :=
  (∑ i, w.cells (D.baseAwards i)) + w.cells D.baseCleanup.flatten +
    ∑ h, w.cells (D.groups h).flatten

structure SampleInput (A : Fin n → Type*) where
  table : ∀ h, TrainingFeatureTable (A h) (D.Index h) n
  draws : ∀ h, Finset (A h)

structure SampleInput.Valid {v : Fin n → Valuation} (S : D.SampleInput A) : Prop where
  priced : ∀ h, (S.table h).Valid v
  stock : ∀ h g, (S.table h).stock g = DrainStock.chart D.scale D.groups h g

variable {D}
variable {v : Fin n → Valuation} (V : D.Valid v) (S : D.SampleInput A) (sv : S.Valid (v := v))

include V sv in
theorem stockBound (h i : Fin n) (g : D.Index h) :
    pricedRowValue D.scale i ((S.table h).stock g) ≤ 2 * D.u := by
  rw [sv.stock]
  have b := V.groupBounds h _ (DrainStock.training_mem D.scale D.groups h g)
  exact (b.2.2 i).trans b.2.1

/-- Planning after the random training samples have been priced. -/
def trained : DrainTrainingLedger A D.Index :=
  DrainTrainingLedger.ofTables S.table S.draws (fun _ => Finset.univ) D.scale D.u sv.priced
    V.unitPositive.le (fun i => (V.scalePositive i).le) (by simp) (fun h i g _ => stockBound V S sv h i g)

@[simp] theorem trained_scale : (trained V S sv).scale = D.scale := rfl

@[simp] theorem trained_u : (trained V S sv).u = D.u := rfl

theorem training_content {B : Type*} [AddCommMonoid B] (w : Content B) :
    w.cells (trained V S sv).original = ∑ h, w.cells (DrainStock.training D.scale D.groups h).flatten := by
  rw [DrainTrainingLedger.original, Content.cells_collect]
  apply Finset.sum_congr rfl
  intro h _
  change w.cells (Finset.univ.toList.flatMap (S.table h).stock) = _
  rw [cells_collectFinset]
  simp_rw [sv.stock]
  exact DrainStock.training_chart_content D.scale D.groups w h

def credit (i : Fin n) : ℝ := D.baseCredit i + (trained V S sv).credits i

def beforeWhole (i : Fin n) : PricedGroup n := D.baseAwards i ++ (trained V S sv).awards i

def afterWhole : Fin n → PricedGroup n :=
  DrainWholePay.awards D.scale (credit V S sv) (DrainStock.payment D.scale D.groups) (beforeWhole V S sv)

def unpaid : Fin n → ℝ :=
  DrainWholePay.unpaid D.scale (credit V S sv) (DrainStock.payment D.scale D.groups)

def wholeCleanup (i : Fin n) : List (PricedGroup n) :=
  DrainWholePay.unused D.scale (credit V S sv) (DrainStock.payment D.scale D.groups) i

def excess (i j : Fin n) : ℝ := 2 * (trained V S sv).threshold i j

theorem credit_bounds (i : Fin n) :
    0 ≤ credit V S sv i ∧ credit V S sv i ≤ 1 / (16 * (n : ℝ)) + 4 * (n : ℝ) * D.u + D.u := by
  have c := V.baseCreditBounds i
  have t := (trained V S sv).credit_bounds i
  rw [trained_u] at t
  unfold credit
  constructor <;> linarith [c.1, c.2, t.1, t.2]

theorem unpaid_bounds (i : Fin n) : 0 ≤ unpaid V S sv i ∧ unpaid V S sv i < 2 * D.u :=
  DrainStock.unpaid_bounds D.scale D.groups V.population V.unitPositive V.unitSmall V.portfolio
    (fun h g mem => (V.groupBounds h g mem).2.1) (credit V S sv) (fun i => (credit_bounds V S sv i).1)
    (fun i => (credit_bounds V S sv i).2) i

theorem afterWhole_sound (i : Fin n) : Sound v (afterWhole V S sv i) := by
  apply DrainWholePay.awards_sound _ _ _ (fun j => (credit_bounds V S sv j).1)
  · intro j c mem h
    rcases List.mem_append.mp mem with hm | hm
    · exact V.baseSound j c hm h
    · exact (trained V S sv).awards_sound sv.priced j c hm h
  · exact fun j g mem => V.groupSound j g (DrainStock.payment_mem D.scale D.groups j mem)

theorem afterWhole_support :
    Supports (fun i j => pricedRowValue D.scale i (afterWhole V S sv j)) (unpaid V S sv)
      (fun i j => excess V S sv i j + D.baseMargin i j) := by
  apply DrainWholePay.supports _ _ _ (fun i => (credit_bounds V S sv i).1)
    (fun i j g mem => (V.groupBounds j g (DrainStock.payment_mem D.scale D.groups j mem)).2.2 i)
  have base := V.baseSupport
  have menus := (trained V S sv).support sv.priced
  intro i j
  have h := (base.add menus) i j
  simpa [beforeWhole, credit, excess, pricedRowValue_append, add_comm] using h

def survivors (h : Fin n) : Finset (D.Index h) := ((trained V S sv).runs h).remaining

include V sv in
theorem survivor_owner_lower (h : Fin n) (g : D.Index h) :
    D.u ≤ pricedRowValue D.scale h ((S.table h).stock g) := by
  rw [sv.stock]
  exact (V.groupBounds h _ (DrainStock.training_mem D.scale D.groups h g)).1

theorem survivor_count_and_value (h : Fin n) :
    1 / (32 * (n : ℝ)) ≤ ∑ p ∈ survivors V S sv h, pricedRowValue D.scale h ((S.table h).stock p) ∧
    (∑ p ∈ survivors V S sv h, pricedRowValue D.scale h ((S.table h).stock p)) ≤ 1 / (8 * (n : ℝ)) ∧
    1 / (64 * (n : ℝ) * D.u) ≤ ((survivors V S sv h).card : ℝ) ∧ 16 ≤ (survivors V S sv h).card := by
  have bound := DrainStock.training_bounds D.scale D.groups V.population V.unitPositive V.unitSmall
    V.portfolio (fun h g mem => (V.groupBounds h g mem).2.1) h
  have trainedBound := drain_training_remaining (u := D.u) ((trained V S sv).runs h)
    (fun g => pricedRowValue D.scale h ((S.table h).stock g)) (by simpa using V.population)
    V.unitPositive (by simpa using V.unitSmall)
    (fun g _ => ⟨survivor_owner_lower V S sv h g, stockBound V S sv h h g⟩)
    (by simpa [trained, DrainTrainingLedger.ofTables, sv.stock] using bound.1)
    (by simpa [trained, DrainTrainingLedger.ofTables, sv.stock] using bound.2)
  simpa [survivors] using trainedBound

variable (start : ∀ h, Fin r → DrainReserve.Start (survivors V S sv) h)

def reserveChart (h : Fin n) : PricedGroup n :=
  DrainReserve.reserveChart (survivors V S sv) (fun h => (S.table h).stock) start h

def candidateChart (h : Fin n) (j : Fin r) : PricedGroup n :=
  DrainReserve.candidateChart (survivors V S sv) (fun h => (S.table h).stock) start h j

def reserveBank : PricedGroup n := (List.ofFn (reserveChart V S sv start)).flatten

/-- The reserve cap is checked before computing cleanup targets. Taking
the normalization factor as input allows the caller to use normalized rows. -/
def reserveAccept (normalize : Fin n → ℝ) (cap : ℝ) : Prop :=
  ∀ i, normalize i * total i (reserveBank V S sv start) ≤ cap

def cleanupItems : List (PricedGroup n) :=
  D.baseCleanup ++ (trained V S sv).cleanup ++
    (List.ofFn (wholeCleanup V S sv)).flatten ++
    DrainReserve.cleanup (survivors V S sv) (fun h => (S.table h).stock) start

theorem cleanupItems_sound {C : PricedGroup n} (mem : C ∈ cleanupItems V S sv start) :
    Sound v C := by
  have hm : C ∈ D.baseCleanup ∨ C ∈ (trained V S sv).cleanup ∨
      C ∈ (List.ofFn (wholeCleanup V S sv)).flatten ∨
      C ∈ DrainReserve.cleanup (survivors V S sv) (fun h => (S.table h).stock) start := by
    simpa [cleanupItems, or_assoc] using mem
  rcases hm with h | h | h | h
  · exact V.baseCleanupSound C h
  · exact (trained V S sv).cleanup_sound sv.priced h
  · obtain ⟨batch, hb, hc⟩ := List.mem_flatten.mp h
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hb
    exact DrainWholePay.unused_sound _ _ _ (fun j => (credit_bounds V S sv j).1)
      (fun j g mem => V.groupSound j g (DrainStock.payment_mem D.scale D.groups j mem)) hc
  · obtain ⟨j, g, _, rfl⟩ := DrainReserve.cleanup_mem _ _ _ h
    exact (sv.priced j).1 g

theorem cleanupItems_cap (i : Fin n) {C : PricedGroup n} (mem : C ∈ cleanupItems V S sv start) :
    pricedRowValue D.scale i C ≤ 2 * D.u := by
  have hm : C ∈ D.baseCleanup ∨ C ∈ (trained V S sv).cleanup ∨
      C ∈ (List.ofFn (wholeCleanup V S sv)).flatten ∨
      C ∈ DrainReserve.cleanup (survivors V S sv) (fun h => (S.table h).stock) start := by
    simpa [cleanupItems, or_assoc] using mem
  rcases hm with h | h | h | h
  · exact V.baseCleanupBound i C h
  · exact (trained V S sv).cleanup_cap sv.priced (fun i => (V.scalePositive i).le)
      (fun j i g _ => stockBound V S sv j i g) i h
  · obtain ⟨batch, hb, hc⟩ := List.mem_flatten.mp h
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hb
    have pay : C ∈ DrainStock.payment D.scale D.groups j := by
      rw [← DrainWholePay.selected_order D.scale (credit V S sv) (DrainStock.payment D.scale D.groups)
        (fun j => (credit_bounds V S sv j).1) j]
      exact List.mem_append_right _ hc
    have b := V.groupBounds j C (DrainStock.payment_mem D.scale D.groups j pay)
    exact (b.2.2 i).trans b.2.1
  · obtain ⟨j, g, _, rfl⟩ := DrainReserve.cleanup_mem _ _ _ h
    exact stockBound V S sv j i g

/-- Planning after reserving the candidate blocks. All remaining charts
are cleanup items, each present under exactly one original item index. -/
def cleaned : CleanupSelection D.scale (cleanupItems V S sv start) (2 * D.u) :=
  CleanupSelection.choose ⟨0, by have := V.population; omega⟩ _ _
    (by have := V.unitPositive; positivity) (fun i p =>
      ⟨mul_nonneg (V.scalePositive i).le
        (total_nonneg v _ (cleanupItems_sound V S sv start (List.get_mem ..)) i),
        cleanupItems_cap V S sv start i (List.get_mem ..)⟩)

def beforeCoupon (i : Fin n) : PricedGroup n := (cleaned V S sv start).appendAwards (afterWhole V S sv) i

def target : Fin n → ℝ := (cleaned V S sv start).couponTarget (unpaid V S sv) D.u

theorem target_bounds (i : Fin n) : 4 * D.u ≤ target V S sv start i ∧ target V S sv start i < 8 * D.u :=
  (cleaned V S sv start).couponTarget_bounds _ rfl (unpaid_bounds V S sv) i

theorem reserve_has_value (nonempty : 0 < r) (h : Fin n) :
    16 * D.u ≤ pricedRowValue D.scale h (reserveChart V S sv start h) :=
  DrainReserve.reserve_has_value _ _ _ _ (fun h g _ => (sv.priced h).1 g) (fun i => (V.scalePositive i).le)
    (fun h => (survivor_count_and_value V S sv h).2.2.2) nonempty
    (fun h g _ => survivor_owner_lower V S sv h g) h

end DrainTrialInput

end

end Cake.Cubic
