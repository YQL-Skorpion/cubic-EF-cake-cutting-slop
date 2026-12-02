import Cake.Cubic.CertificateGroups
import Cake.Cubic.TrainMenus

/-! # Reserving private drain stock and paying complete groups

All thresholds below use the paper's scaled row values. The constants
leave uniform room for two training menus and for the later coupons. -/
namespace Cake.Cubic

open scoped BigOperators Classical
noncomputable section

variable {A : Type*}

/-- Reserve the first whole-group prefix that reaches the target.
The unused groups are returned in their original order. -/
def reserveWholeGroups (price : A → ℝ) : ℝ → List A → List A × List A
  | _, [] => ([], [])
  | target, x :: xs =>
    if target ≤ 0 then ([], x :: xs)
    else
      let tail := reserveWholeGroups price (target - price x) xs
      (x :: tail.1, tail.2)

@[simp] theorem reserveWholeGroups_nonpositive (price : A → ℝ) (items : List A)
    {target : ℝ} (nonpositive : target ≤ 0) :
    reserveWholeGroups price target items = ([], items) := by
  cases items <;> simp [reserveWholeGroups, nonpositive]

theorem reserveWholeGroups_conserves (price : A → ℝ) (items : List A) (target : ℝ) :
    let out := reserveWholeGroups price target items
    out.1 ++ out.2 = items := by
  induction items generalizing target with
  | nil => rfl
  | cons a rest ih =>
    by_cases h : target ≤ 0
    · simp [reserveWholeGroups, h]
    · simp [reserveWholeGroups, h, ih]

/-- With sufficient stock, the reserved prefix reaches its target and
overshoots by at most one group. If the target is positive, dropping the
last reserved group leaves a prefix strictly below the target. -/
theorem reserveWholeGroups_size (price : A → ℝ) (items : List A) (target cap : ℝ)
    (hTarget : 0 ≤ target) (hCap : 0 ≤ cap)
    (supply : target ≤ signedTotal price items) (each : ∀ x ∈ items, price x ≤ cap) :
    let out := reserveWholeGroups price target items
    target ≤ signedTotal price out.1 ∧ signedTotal price out.1 ≤ target + cap ∧
    (0 < target → signedTotal price out.1.dropLast < target) := by
  induction items generalizing target with
  | nil =>
    simp only [signedTotal_nil] at supply
    obtain rfl := le_antisymm hTarget supply
    simp [reserveWholeGroups, hCap]
  | cons a rest ih =>
    by_cases h : target ≤ 0
    · obtain rfl := le_antisymm hTarget h
      simp [reserveWholeGroups, hCap]
    have capA := each a (by simp)
    have pos : 0 < target := lt_of_not_ge h
    simp only [reserveWholeGroups, if_neg h]
    by_cases tooMuch : target - price a ≤ 0
    · simp [reserveWholeGroups_nonpositive price rest tooMuch, signedTotal, pos]
      constructor <;> linarith
    · let tail := reserveWholeGroups price (target - price a) rest
      have remainingPos : 0 < target - price a := lt_of_not_ge tooMuch
      have available : target - price a ≤ signedTotal price rest := by
        change target ≤ price a + signedTotal price rest at supply
        linarith
      have info := ih (target - price a) remainingPos.le available
        (fun a ha => each a (List.mem_cons_of_mem _ ha))
      have eq : signedTotal price (a :: tail.1) = price a + signedTotal price tail.1 := rfl
      refine ⟨?_, ?_, fun _ => ?_⟩
      · change target ≤ signedTotal price (a :: tail.1)
        rw [eq]
        linarith [info.1]
      · change signedTotal price (a :: tail.1) ≤ target + cap
        rw [eq]
        linarith [info.2.1]
      · change signedTotal price (a :: tail.1).dropLast < target
        cases ht : tail.1 with
        | nil => simpa [ht] using pos
        | cons z zs =>
          have smaller : signedTotal price tail.1.dropLast < target - price a :=
            info.2.2 remainingPos
          rw [ht] at smaller
          change price a + signedTotal price (z :: zs).dropLast < target
          linarith

theorem drain_unit_bounds {k : ℕ} (hk : 2 ≤ k) {u : ℝ}
    (cap : u ≤ 1 / (1024 * (k : ℝ) ^ 2)) :
    u ≤ 1 / (1024 * (k : ℝ)) ∧ (k : ℝ) * u ≤ 1 / (1024 * (k : ℝ)) := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have hp : 0 < (k : ℝ) := by linarith
  have den : (1024 * (k : ℝ)) ≤ 1024 * (k : ℝ) ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_right hk1 hp.le]
  constructor
  · exact cap.trans (one_div_le_one_div_of_le (by positivity) den)
  · calc
      (k : ℝ) * u ≤ (k : ℝ) * (1 / (1024 * (k : ℝ) ^ 2)) :=
        mul_le_mul_of_nonneg_left cap hp.le
      _ = _ := by field_simp

private theorem finiteCap {G : Type*} (s : Finset G) (price : G → ℝ) (cap : ℝ)
    (small : ∀ g ∈ s, price g ≤ cap) :
    (∑ g ∈ s, price g) ≤ (s.card : ℝ) * cap := by
  calc
    (∑ g ∈ s, price g) ≤ ∑ _g ∈ s, cap := Finset.sum_le_sum small
    _ = (s.card : ℝ) * cap := by simp

/-- Two training menus leave at least `1/(32k)` in the own row and
at least `1/(64ku)` distinct groups. In particular, the cyclic blocks of
sixteen groups are always available. -/
theorem drain_surviving_stock {G : Type*} (price : G → ℝ) (stock surviving : Finset G)
    {k : ℕ} (hk : 2 ≤ k) {u : ℝ} (hu : 0 < u)
    (cap : u ≤ 1 / (1024 * (k : ℝ) ^ 2))
    (inside : surviving ⊆ stock) (retired : (stock \ surviving).card ≤ 2 * (k - 1))
    (priceRange : ∀ g ∈ stock, u ≤ price g ∧ price g ≤ 2 * u)
    (lower : 1 / (16 * (k : ℝ)) ≤ ∑ g ∈ stock, price g)
    (upper : (∑ g ∈ stock, price g) ≤ 1 / (16 * (k : ℝ)) + 2 * u) :
    1 / (32 * (k : ℝ)) ≤ (∑ g ∈ surviving, price g) ∧
    (∑ g ∈ surviving, price g) ≤ 1 / (8 * (k : ℝ)) ∧
    1 / (64 * (k : ℝ) * u) ≤ (surviving.card : ℝ) ∧ 16 ≤ surviving.card := by
  have kp : 0 < (k : ℝ) := Nat.cast_pos.mpr (show 0 < k by omega)
  have units := drain_unit_bounds hk cap
  have card : ((stock \ surviving).card : ℝ) ≤ 2 * (k : ℝ) := by
    exact_mod_cast (show (stock \ surviving).card ≤ 2 * k by omega)
  have removed : (∑ g ∈ stock \ surviving, price g) ≤ 4 * (k : ℝ) * u := by
    have h := (finiteCap (stock \ surviving) price (2 * u)
      (fun g hg => (priceRange g (Finset.mem_sdiff.mp hg).1).2)).trans
      (mul_le_mul_of_nonneg_right card (by positivity : 0 ≤ 2 * u))
    linarith only [h]
  have conserved : (∑ g ∈ stock \ surviving, price g) + (∑ g ∈ surviving, price g) =
      ∑ g ∈ stock, price g := Finset.sum_sdiff inside
  have lo : 1 / (32 * (k : ℝ)) ≤ (∑ g ∈ surviving, price g) := by
    have h : 4 * (k : ℝ) * u ≤ 1 / (256 * (k : ℝ)) := by
      have bound := mul_le_mul_of_nonneg_left units.2 (by norm_num : (0 : ℝ) ≤ 4)
      have eq : (4 : ℝ) * (1 / (1024 * (k : ℝ))) = 1 / (256 * (k : ℝ)) := by
        field_simp
        norm_num
      rw [eq] at bound
      linarith only [bound]
    have den : 1 / (32 * (k : ℝ)) + 1 / (256 * (k : ℝ)) ≤ 1 / (16 * (k : ℝ)) := by
      field_simp
      norm_num
    linarith
  have hi : (∑ g ∈ surviving, price g) ≤ 1 / (8 * (k : ℝ)) := by
    have h := Finset.sum_le_sum_of_subset_of_nonneg inside
      (fun g hg _ => hu.le.trans (priceRange g hg).1)
    have arithmetic : 1 / (16 * (k : ℝ)) + 2 * (1 / (1024 * (k : ℝ))) ≤
        1 / (8 * (k : ℝ)) := by
      field_simp
      norm_num
    linarith [units.1]
  have groupCap := finiteCap surviving price (2 * u) (fun g hg => (priceRange g (inside hg)).2)
  have atLeast : 1 / (32 * (k : ℝ)) ≤ (surviving.card : ℝ) * (2 * u) := lo.trans groupCap
  have count : 1 / (64 * (k : ℝ) * u) ≤ (surviving.card : ℝ) := by
    have h := (div_le_iff₀ (show 0 < 2 * u by positivity)).mpr atLeast
    calc
      1 / (64 * (k : ℝ) * u) = (1 / (32 * (k : ℝ))) / (2 * u) := by
        field_simp
        norm_num
      _ ≤ _ := h
  have room : 16 * (2 * u) ≤ 1 / (32 * (k : ℝ)) := by
    have eq : (32 : ℝ) * (1 / (1024 * (k : ℝ))) = 1 / (32 * (k : ℝ)) := by
      field_simp
      norm_num
    linarith [units.1]
  have sixteen : (16 : ℝ) ≤ surviving.card :=
    le_of_mul_le_mul_right (room.trans atLeast) (by positivity : 0 < 2 * u)
  exact ⟨lo, hi, count, by exact_mod_cast sixteen⟩

/-- The non-stock tail can cover old-label repair, both training menus for
each center, and one optional forcing menu. The remaining credit is less
than the value cap of one group. -/
theorem drain_nonsample_payments (price : A → ℝ) (groups : List A)
    {k : ℕ} (hk : 2 ≤ k) {u credit : ℝ} (hu : 0 < u)
    (cap : u ≤ 1 / (1024 * (k : ℝ) ^ 2))
    (portfolio : 3 / (8 * (k : ℝ)) ≤ signedTotal price groups)
    (groupCap : ∀ g ∈ groups, price g ≤ 2 * u) (creditNonneg : 0 ≤ credit)
    (creditBudget : credit ≤ 1 / (16 * (k : ℝ)) + 4 * (k : ℝ) * u + u) :
    let reserved := reserveWholeGroups price (1 / (16 * (k : ℝ))) groups
    let payment := payWholeGroups price credit reserved.2
    1 / (16 * (k : ℝ)) ≤ signedTotal price reserved.1 ∧
    signedTotal price reserved.1 ≤ 1 / (16 * (k : ℝ)) + 2 * u ∧
    1 / (4 * (k : ℝ)) ≤ signedTotal price reserved.2 ∧
    0 ≤ credit - signedTotal price payment.1 ∧ credit - signedTotal price payment.1 < 2 * u := by
  have kp : 0 < (k : ℝ) := Nat.cast_pos.mpr (show 0 < k by omega)
  let target : ℝ := 1 / (16 * (k : ℝ))
  let reserved := reserveWholeGroups price target groups
  have fits : target ≤ signedTotal price groups := (by
    dsimp [target]
    field_simp
    norm_num : target ≤ 3 / (8 * (k : ℝ))).trans portfolio
  have check := reserveWholeGroups_size price groups target (2 * u) (by dsimp [target]; positivity)
    (by positivity) fits groupCap
  have order : reserved.1 ++ reserved.2 = groups := reserveWholeGroups_conserves price groups target
  have balance : signedTotal price reserved.1 + signedTotal price reserved.2 = signedTotal price groups := by
    rw [← signedTotal_append, order]
  have units := drain_unit_bounds hk cap
  have arithmetic : target + 2 * (1 / (1024 * (k : ℝ))) + 1 / (4 * (k : ℝ)) ≤
      3 / (8 * (k : ℝ)) := by
    dsimp [target]
    field_simp
    norm_num
  have paidRoom : 1 / (4 * (k : ℝ)) ≤ signedTotal price reserved.2 := by
    linarith [check.2.1, units.1]
  have creditSmall : credit < 1 / (4 * (k : ℝ)) := by
    have arithmetic' : 1 / (16 * (k : ℝ)) + 5 * (1 / (1024 * (k : ℝ))) <
        1 / (4 * (k : ℝ)) := by
      field_simp
      norm_num
    linarith [units.1, units.2]
  have size (g : A) (hg : g ∈ reserved.2) : price g ≤ 2 * u := by
    apply groupCap
    rw [← order]
    exact List.mem_append_right _ hg
  exact ⟨check.1, check.2.1, paidRoom,
    payWholeGroups_balance price credit (2 * u) reserved.2 creditNonneg
      (creditSmall.trans_le paidRoom) size⟩

/-- Instantiate the stock bound with the actual two-menu retirement
certificate. -/
theorem drain_training_remaining {I G F : Type*} [Fintype I]
    {values : I → F → ℝ} {offer : G → Finset F} {center : I} {stock : Finset G} {u : ℝ}
    (run : TrainingRun values offer center (2 * u) 2 stock) (price : G → ℝ)
    (hk : 2 ≤ Fintype.card I) (hu : 0 < u)
    (cap : u ≤ 1 / (1024 * (Fintype.card I : ℝ) ^ 2))
    (priceRange : ∀ g ∈ stock, u ≤ price g ∧ price g ≤ 2 * u)
    (lower : 1 / (16 * (Fintype.card I : ℝ)) ≤ ∑ g ∈ stock, price g)
    (upper : (∑ g ∈ stock, price g) ≤ 1 / (16 * (Fintype.card I : ℝ)) + 2 * u) :
    1 / (32 * (Fintype.card I : ℝ)) ≤ (∑ g ∈ run.remaining, price g) ∧
    (∑ g ∈ run.remaining, price g) ≤ 1 / (8 * (Fintype.card I : ℝ)) ∧
    1 / (64 * (Fintype.card I : ℝ) * u) ≤ (run.remaining.card : ℝ) ∧
    16 ≤ run.remaining.card :=
  drain_surviving_stock price stock run.remaining hk hu cap run.remaining_subset
    run.deletion_count priceRange lower upper

/-- Credits from all centers, one optional menu, and the whole-bundle
repair fit exactly the budget used by the non-stock payment theorem. -/
theorem drain_training_credit_total {I G F : Type*} [Fintype I]
    {values : I → F → ℝ} {offers : I → G → Finset F} {stocks : I → Finset G} {u : ℝ}
    (runs : ∀ h : I, TrainingRun values (offers h) h (2 * u) 2 (stocks h))
    (i : I) {repair extra : ℝ} (rep : repair ≤ 1 / (16 * (Fintype.card I : ℝ))) (ex : extra ≤ u) :
    repair + (∑ h, (runs h).credits i) + extra ≤
      1 / (16 * (Fintype.card I : ℝ)) + 4 * (Fintype.card I : ℝ) * u + u := by
  have bound : (∑ h, (runs h).credits i) ≤ ∑ _h : I, 2 * (2 * u) :=
    Finset.sum_le_sum fun h _ => ((runs h).credit_bounds i).2
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at bound
  linarith

/-- Repair the old whole labels within the drain's credit budget. A market
row multiplier at most one preserves the allowed normalized defect. -/
theorem drain_repair_credit_budget {I : Type*} [Fintype I] (raw : I → I → ℝ) (scale : I → ℝ)
    (hk : 0 < Fintype.card I) (scaleBounds : ∀ i, 0 ≤ scale i ∧ scale i ≤ 1)
    (defect : ∀ i j, raw i j - raw i i ≤ 1 / (16 * (Fintype.card I : ℝ) ^ 2)) :
    ∃ σ : Equiv.Perm I, ∃ repair : I → ℝ,
      (∀ i, 0 ≤ repair i ∧ repair i ≤ 1 / (16 * (Fintype.card I : ℝ))) ∧
      Supports (fun i j => scale i * raw i (σ j)) repair (fun _ _ => 0) := by
  have kp : 0 < (Fintype.card I : ℝ) := Nat.cast_pos.mpr hk
  let t : ℝ := 1 / (16 * (Fintype.card I : ℝ) ^ 2)
  have h (i j : I) : scale i * raw i j - scale i * raw i i ≤ t := by
    calc
      _ = scale i * (raw i j - raw i i) := by ring
      _ ≤ scale i * t := mul_le_mul_of_nonneg_left (defect i j) (scaleBounds i).1
      _ ≤ t := mul_le_of_le_one_left (by dsimp [t]; positivity) (scaleBounds i).2
  obtain ⟨σ, repair, cap, supported⟩ := Credits.repair_credits (fun i j => scale i * raw i j) h
  have eq : (Fintype.card I : ℝ) * t = 1 / (16 * (Fintype.card I : ℝ)) := by
    dsimp [t]
    field_simp
  exact ⟨σ, repair, by simpa only [eq] using cap, supports_zero.mpr supported⟩

end
end Cake.Cubic
