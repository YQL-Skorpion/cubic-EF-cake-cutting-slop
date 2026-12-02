import Cake.Cubic.CertificateStock
import Cake.Cubic.CertificateHistogram
import Cake.Cubic.MarketPrivate
import Cake.Cubic.TrainMenusCompact

/-! # Explicit compact-preparation reserve and eligibility bounds

The regular market has multipliers between one eighth and two, so its
price cap is four reference units. The remaining estimates use only raw
values and parent counts. -/
namespace Cake.Cubic

open scoped BigOperators Classical
noncomputable section

variable {A I P : Type*}

/-- Greedily reserve private regular parents. A sufficiently fine
histogram leaves more reserve value than all the compact training credits. -/
theorem compact_reserve_payments (price : A → ℝ) (parents : List A)
    {k K q : ℕ} (hk : 2 ≤ k) (hq : 0 < q)
    (fine : 1024 * ((K : ℝ) + 1) * (k : ℝ) ^ 2 ≤ (q : ℝ))
    (privateValue : 1 / (k : ℝ) - ((k : ℝ) - 1) * (4 / (q : ℝ)) ≤ signedTotal price parents)
    (parentCap : ∀ p ∈ parents, price p ≤ 4 / (q : ℝ))
    {credit : ℝ} (creditNonneg : 0 ≤ credit)
    (creditBound : credit ≤ ((K : ℝ) + 1) * (k : ℝ) * (4 / (q : ℝ))) :
    let goal := 1 / (128 * (k : ℝ))
    let reserve := reserveWholeGroups price goal parents
    let payment := payWholeGroups price credit reserve.1
    goal ≤ signedTotal price reserve.1 ∧
    signedTotal price reserve.1 ≤ goal + 4 / (q : ℝ) ∧
    0 ≤ credit - signedTotal price payment.1 ∧
    credit - signedTotal price payment.1 < 4 / (q : ℝ) := by
  have kp : 0 < (k : ℝ) := Nat.cast_pos.mpr (show 0 < k by omega)
  have qp : 0 < (q : ℝ) := Nat.cast_pos.mpr hq
  let goal : ℝ := 1 / (128 * (k : ℝ))
  let reserve := reserveWholeGroups price goal parents
  have hBudget : ((K : ℝ) + 1) * (k : ℝ) * (4 / (q : ℝ)) ≤ 1 / (256 * (k : ℝ)) := by
    apply (le_div_iff₀ (by positivity : 0 < 256 * (k : ℝ))).mpr
    calc
      _ = (1024 * ((K : ℝ) + 1) * (k : ℝ) ^ 2) / (q : ℝ) := by ring
      _ ≤ 1 := (div_le_one qp).mpr fine
  have hold : ((k : ℝ) - 1) * (4 / (q : ℝ)) ≤ 1 / (256 * (k : ℝ)) := by
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (by positivity)) hBudget
    have Kn : 0 ≤ (K : ℝ) := Nat.cast_nonneg K
    have hkMul := mul_le_mul_of_nonneg_right
      (show (1 : ℝ) ≤ (K : ℝ) + 1 by linarith) kp.le
    linarith
  have enough : goal ≤ signedTotal price parents := by
    have rel : goal + 1 / (256 * (k : ℝ)) ≤ 1 / (k : ℝ) := by
      dsimp [goal]
      field_simp
      norm_num
    linarith
  have reserved := reserveWholeGroups_size price parents goal (4 / (q : ℝ))
    (by dsimp [goal]; positivity) (by positivity) enough parentCap
  have ordered : reserve.1 ++ reserve.2 = parents := reserveWholeGroups_conserves price parents goal
  have priceCap (p : A) (h : p ∈ reserve.1) : price p ≤ 4 / (q : ℝ) := by
    apply parentCap
    rw [← ordered]
    exact List.mem_append_left _ h
  have more : credit < signedTotal price reserve.1 := by
    have relation : 1 / (256 * (k : ℝ)) < goal := by
      dsimp [goal]
      field_simp
      norm_num
    exact (creditBound.trans hBudget).trans_lt (relation.trans_le reserved.1)
  exact ⟨reserved.1, reserved.2.1, payWholeGroups_balance price credit (4 / (q : ℝ))
    reserve.1 creditNonneg more priceCap⟩

variable [Fintype I]

/-- The sum of private reserves in a raw row is at most eight times their
total market price. Here `4/q` is the maximum price of one regular parent. -/
theorem compact_reserve_raw_bound (reserves : I → Finset P) (raw : I → P → ℝ) (price : P → ℝ)
    (scale : I → ℝ) {σ : ℝ} {q : ℕ} (qpos : 0 < q) (kpos : 0 < Fintype.card I)
    (disjoint : Set.PairwiseDisjoint (Finset.univ : Finset I) reserves)
    (nonnegative : ∀ i p, 0 ≤ raw i p) (scaleLower : ∀ i, 1 / 8 ≤ scale i)
    (scaledLePrice : ∀ i p, scale i * raw i p ≤ price p)
    (reserveCost : ∀ h, (∑ p ∈ reserves h, price p) ≤ σ / (Fintype.card I : ℝ) + 4 / (q : ℝ))
    (i : I) :
    (∑ p ∈ Finset.univ.biUnion reserves, raw i p) ≤ 8 * σ + 32 * (Fintype.card I : ℝ) / q := by
  have kp : 0 < (Fintype.card I : ℝ) := Nat.cast_pos.mpr kpos
  have qp : 0 < (q : ℝ) := Nat.cast_pos.mpr qpos
  have cell (p : P) : raw i p ≤ 8 * price p := by
    linarith [mul_le_mul_of_nonneg_right (scaleLower i) (nonnegative i p), scaledLePrice i p]
  have costs : (∑ h, ∑ p ∈ reserves h, price p) ≤ σ + 4 * (Fintype.card I : ℝ) / q := by
    calc
      (∑ h, ∑ p ∈ reserves h, price p) ≤ ∑ _h : I, (σ / (Fintype.card I : ℝ) + 4 / (q : ℝ)) :=
        Finset.sum_le_sum fun h _ => reserveCost h
      _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        field_simp
  calc
    (∑ p ∈ Finset.univ.biUnion reserves, raw i p) ≤
        ∑ p ∈ Finset.univ.biUnion reserves, 8 * price p :=
      Finset.sum_le_sum fun p _ => cell p
    _ = 8 * (∑ h, ∑ p ∈ reserves h, price p) := by
      rw [← Finset.mul_sum, Finset.sum_biUnion disjoint]
    _ ≤ 8 * (σ + 4 * (Fintype.card I : ℝ) / q) :=
      mul_le_mul_of_nonneg_left costs (by norm_num)
    _ = _ := by ring

private theorem mass_union_le (raw : P → ℝ) (nonnegative : ∀ p, 0 ≤ raw p) (a b : Finset P) :
    (∑ p ∈ a ∪ b, raw p) ≤ (∑ p ∈ a, raw p) + ∑ p ∈ b, raw p := by
  have h : (∑ p ∈ a ∪ b, raw p) + (∑ p ∈ a ∩ b, raw p) =
      (∑ p ∈ a, raw p) + ∑ p ∈ b, raw p := Finset.sum_union_inter
  linarith [Finset.sum_nonneg fun p (_ : p ∈ a ∩ b) => nonnegative p]

/-- Removing irregular, reserved, shared, retired, and touched parents
still leaves at least three quarters of any normalized row. It is enough
to charge the whole touched parents, including the unallocated fragments. -/
theorem compact_eligible_mass [Fintype P] (raw : P → ℝ)
    (irregular reserve shared retired touched : Finset P) {k K B q : ℕ}
    (hk : 2 ≤ k) (hq : 0 < q) {β σ : ℝ} (smallβ : β ≤ 1 / 80) (smallσ : σ ≤ 1 / 128)
    (fine : 32 * ((K : ℝ) + (B : ℝ) + 18) * (k : ℝ) ^ 2 ≤ (q : ℝ))
    (nonnegative : ∀ p, 0 ≤ raw p) (total : ∑ p, raw p = 1)
    (irregularMass : (∑ p ∈ irregular, raw p) ≤ 5 * β)
    (reserveMass : (∑ p ∈ reserve, raw p) ≤ 8 * σ + 32 * (k : ℝ) / q)
    (sharedCount : shared.card ≤ k - 1)
    (retiredCount : retired.card ≤ (K + 1) * k * (k - 1))
    (touchedCount : touched.card ≤ B * k)
    (regularCap : ∀ p ∈ shared ∪ (retired ∪ touched), raw p ≤ 2 / (q : ℝ)) :
    let outside := irregular ∪ (reserve ∪ (shared ∪ (retired ∪ touched)))
    (3 : ℝ) / 4 ≤ ∑ p ∈ Finset.univ \ outside, raw p := by
  let counted := shared ∪ (retired ∪ touched)
  let outside := irregular ∪ (reserve ∪ counted)
  have kp : 0 < (k : ℝ) := Nat.cast_pos.mpr (show 0 < k by omega)
  have qp : 0 < (q : ℝ) := Nat.cast_pos.mpr hq
  have leSquare : (k : ℝ) ≤ (k : ℝ) ^ 2 := by
    have k1 : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
    nlinarith [mul_le_mul_of_nonneg_right k1 kp.le]
  have countedCard : (counted.card : ℝ) ≤ ((K : ℝ) + (B : ℝ) + 2) * (k : ℝ) ^ 2 := by
    have h1 : (shared.card : ℝ) ≤ k := by exact_mod_cast (show shared.card ≤ k by omega)
    have p2 : retired.card ≤ (K + 1) * k * k :=
      retiredCount.trans (Nat.mul_le_mul_left _ (Nat.sub_le k 1))
    have h2 : (retired.card : ℝ) ≤ ((K : ℝ) + 1) * (k : ℝ) * k := by exact_mod_cast p2
    have h3 : (touched.card : ℝ) ≤ (B : ℝ) * k := by exact_mod_cast touchedCount
    have hUnion : counted.card ≤ shared.card + retired.card + touched.card := by
      exact (Finset.card_union_le _ _).trans (by
        simpa only [Nat.add_assoc] using Nat.add_le_add_left (Finset.card_union_le retired touched) shared.card)
    have sum : (counted.card : ℝ) ≤ (shared.card : ℝ) + retired.card + touched.card := by exact_mod_cast hUnion
    linarith [mul_le_mul_of_nonneg_left leSquare (Nat.cast_nonneg B)]
  have countedMass : (∑ p ∈ counted, raw p) ≤
      ((K : ℝ) + (B : ℝ) + 2) * (k : ℝ) ^ 2 * (2 / (q : ℝ)) := by
    calc
      (∑ p ∈ counted, raw p) ≤ ∑ _p ∈ counted, (2 / (q : ℝ)) := Finset.sum_le_sum regularCap
      _ = (counted.card : ℝ) * (2 / (q : ℝ)) := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right countedCard (by positivity)
  have totalMass : (∑ p ∈ outside, raw p) +
      (∑ p ∈ Finset.univ \ outside, raw p) = 1 := by
    rw [add_comm, Finset.sum_sdiff (Finset.subset_univ _), total]
  have qCharge : 32 * (k : ℝ) / q +
      ((K : ℝ) + (B : ℝ) + 2) * (k : ℝ) ^ 2 * (2 / (q : ℝ)) ≤ 1 / 16 := by
    have count : 32 * (k : ℝ) + 2 * ((K : ℝ) + (B : ℝ) + 2) * (k : ℝ) ^ 2 ≤
        (q : ℝ) / 16 := by
      have main : 2 * ((K : ℝ) + (B : ℝ) + 18) * (k : ℝ) ^ 2 ≤ (q : ℝ) / 16 := by linarith
      linarith [mul_le_mul_of_nonneg_left leSquare (show (0 : ℝ) ≤ 32 by norm_num)]
    have eq :
        32 * (k : ℝ) / q + ((K : ℝ) + (B : ℝ) + 2) * (k : ℝ) ^ 2 * (2 / (q : ℝ)) =
          (32 * (k : ℝ) + 2 * ((K : ℝ) + (B : ℝ) + 2) * (k : ℝ) ^ 2) / q := by ring
    rw [eq, div_le_iff₀ qp]
    linarith
  have removed : (∑ p ∈ outside, raw p) ≤ (3 : ℝ) / 16 := by
    have h1 := mass_union_le raw nonnegative irregular (reserve ∪ counted)
    have h2 := mass_union_le raw nonnegative reserve counted
    exact le_trans h1 (by linarith)
  linarith

/-- The passing histogram supplies the positive totals and comparability
conditions for the equal-budget Fisher market on regular parents. -/
theorem compact_regular_histogram [Fintype P] (raw : I → P → ℝ) {β : ℝ}
    (smallβ : β ≤ 1 / 80) (hk : 2 ≤ Fintype.card I) (hq : 0 < Fintype.card P)
    (total : ∀ i, (∑ p, raw i p) = 1)
    (pass : ∀ i, (∑ p, |raw i p - 1 / (Fintype.card P : ℝ)|) / 2 ≤
      β / (Fintype.card I : ℝ)) :
    let unit := 1 / (Fintype.card P : ℝ)
    let regular := Finset.univ \ irregularParents raw unit
    (∀ i (p : regular), unit / 2 ≤ raw i p.val ∧ raw i p.val ≤ 2 * unit) ∧
    (∀ i, 1 / 2 ≤ ∑ p : regular, raw i p.val) ∧
    (∑ _p : regular, unit) ≤ 1 := by
  let unit : ℝ := 1 / (Fintype.card P : ℝ)
  let regular := Finset.univ \ irregularParents raw unit
  have qp : 0 < (Fintype.card P : ℝ) := Nat.cast_pos.mpr hq
  have bad := (irregular_histogram_bounds raw β hk hq pass).2
  refine ⟨fun i p => regularParent_rows (Finset.mem_sdiff.mp p.property).2 i, fun i => ?_, ?_⟩
  · rw [Finset.sum_coe_sort]
    have partition : (∑ p ∈ regular, raw i p) + (∑ p ∈ irregularParents raw unit, raw i p) = 1 :=
      (Finset.sum_sdiff (Finset.subset_univ _)).trans (total i)
    linarith [bad i]
  · change (∑ _p : regular, unit) ≤ 1
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, unit, mul_one_div]
    have count : Fintype.card regular ≤ Fintype.card P := by
      simpa using Finset.card_le_univ regular
    exact (div_le_one qp).mpr (Nat.cast_le.mpr count)

/-- The ordinary and final compact menus across all centers owe no more
than the budget paid from the private regular reserves. -/
theorem compact_training_credit_total {G F : Type*} {v : I → F → ℝ}
    {offers : I → G → Finset F} {stock : I → Finset G} {K q : ℕ}
    (runs : ∀ h : I, CompactTraining v (offers h) h (4 / (q : ℝ)) K (stock h)) (i : I) :
    (∑ h, (runs h).credits i) ≤ ((K : ℝ) + 1) * (Fintype.card I : ℝ) * (4 / (q : ℝ)) := by
  have b : (∑ h, (runs h).credits i) ≤ ∑ _h : I, ((K : ℝ) + 1) * (4 / (q : ℝ)) :=
    Finset.sum_le_sum fun h _ => ((runs h).credit_bounds i).2
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at b
  linarith

/-- Interior parents in a compact coupon each have scaled mass at least
one sixteenth of a reference unit. The two boundary parents are charged
separately. -/
theorem compact_coupon_parent_count (whole : Finset P) (mass : P → ℝ) {q B : ℕ} {length : ℝ}
    (qpos : 0 < q) (short : length < 16 / (q : ℝ))
    (minParent : ∀ p ∈ whole, 1 / (16 * (q : ℝ)) ≤ mass p)
    (contained : (∑ p ∈ whole, mass p) ≤ length) (touched : B ≤ whole.card + 2) :
    B ≤ 260 := by
  have qp : 0 < (q : ℝ) := Nat.cast_pos.mpr qpos
  have room : (whole.card : ℝ) / (16 * (q : ℝ)) < 16 / (q : ℝ) := by
    calc
      _ = ∑ _p ∈ whole, 1 / (16 * (q : ℝ)) := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]
      _ ≤ ∑ p ∈ whole, mass p := Finset.sum_le_sum minParent
      _ ≤ length := contained
      _ < _ := short
  have limit : (whole.card : ℝ) < 256 := by
    have bound := (div_lt_iff₀ (show 0 < 16 * (q : ℝ) by positivity)).mp room
    have eq : (16 / (q : ℝ)) * (16 * (q : ℝ)) = 256 := by
      field_simp
      norm_num
    rwa [eq] at bound
  have limitNat : whole.card < 256 := by exact_mod_cast limit
  omega

/-- A compact arc starting in a parent cannot end in the same parent,
even after wrapping. Eligible own mass is at least three thirty-seconds. -/
theorem compact_coupon_distinct_boundaries {start stop left right total length : ℝ} {q : ℕ}
    (qsize : 256 ≤ q) (live : 3 / 32 ≤ total)
    (width : right - left ≤ 4 / (q : ℝ))
    (targetLower : 8 / (q : ℝ) ≤ length) (targetUpper : length ≤ 16 / (q : ℝ))
    (startIn : start ∈ Set.Icc left right)
    (endAt : stop = start + length ∨ stop = start + length - total) :
    stop ∉ Set.Icc left right := by
  have qp : 0 < (q : ℝ) := Nat.cast_pos.mpr (show 0 < q by omega)
  have qsizeR : (256 : ℝ) ≤ q := by exact_mod_cast qsize
  have markSmall : 20 / (q : ℝ) < 3 / 32 := by
    apply (div_lt_iff₀ qp).mpr
    linarith
  have targetMore : 4 / (q : ℝ) < 8 / (q : ℝ) :=
    div_lt_div_of_pos_right (by norm_num) qp
  intro finish
  rcases endAt with h | h
  · linarith [startIn.1, finish.2]
  · have upper : 16 / (q : ℝ) + 4 / (q : ℝ) < 3 / 32 := by
      rw [← add_div, show (16 : ℝ) + 4 = 20 by norm_num]
      exact markSmall
    linarith [startIn.2, finish.1]

/-- This population-independent histogram coefficient covers the compact
eligibility and private-payment requirements for 260 touched parents and
261 ordinary training menus per center. -/
theorem compact_parent_count_bounds {k q : ℕ} (hk : 2 ≤ k)
    (fine : 268288 * k ^ 2 ≤ q) :
    256 ≤ q ∧
    32 * ((261 : ℝ) + 260 + 18) * (k : ℝ) ^ 2 ≤ (q : ℝ) ∧
    1024 * ((261 : ℝ) + 1) * (k : ℝ) ^ 2 ≤ (q : ℝ) := by
  have kp : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 1 ≤ k by omega)
  have squared : (1 : ℝ) ≤ (k : ℝ) ^ 2 := by
    simpa using pow_le_pow_left₀ (show (0 : ℝ) ≤ 1 by norm_num) kp 2
  have qbound : (268288 : ℝ) * (k : ℝ) ^ 2 ≤ q := by exact_mod_cast fine
  have q256 : (256 : ℝ) ≤ q := by linarith
  refine ⟨by exact_mod_cast q256, ?_, ?_⟩
  · nlinarith only [sq_nonneg (k : ℝ), qbound]
  · linarith only [qbound]

end
end Cake.Cubic
