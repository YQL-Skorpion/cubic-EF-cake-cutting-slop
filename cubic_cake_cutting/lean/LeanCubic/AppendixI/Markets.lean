import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Algebra.Module.Basic
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Appendix I (Part 2): Equal-Income Fisher Markets and Whole-Good Rounding

This module formalizes **Lemma I.2** (`res:I.2`: Fractional prices and adding a good) and
**Lemma I.3** (`res:I.3`: Assigning whole goods) from Appendix I (pp. 69–70, lines 3368–3422),
together with the equilibrium and stack helper lemmas used in Section B.2 (pp. 28–29,
lines 1479–1508).
-/

namespace LeanCubic.AppendixI

open scoped BigOperators

section Definitions

variable {Buyer Good Good' : Type*}

/-- Each buyer `i` possesses at least one private good that she alone values positively. -/
def HasPrivateGoods (v : Buyer → Good → ℝ) : Prop :=
  ∀ i : Buyer, ∃ g : Good, 0 < v i g ∧ ∀ j : Buyer, j ≠ i → v j g = 0

lemma HasPrivateGoods.of_fn {v : Buyer → Good → ℝ} (priv : Buyer → Good)
    (hpos : ∀ i : Buyer, 0 < v i (priv i))
    (hzero : ∀ i j : Buyer, j ≠ i → v j (priv i) = 0) :
    HasPrivateGoods v :=
  fun i => ⟨priv i, hpos i, hzero i⟩

/-- Private goods persist when extending the set of goods along any embedding. -/
lemma HasPrivateGoods.of_injective_embedding
    {v : Buyer → Good → ℝ} {v' : Buyer → Good' → ℝ} {emb : Good → Good'}
    (hpriv : HasPrivateGoods v) (hval : ∀ i g, v' i (emb g) = v i g) :
    HasPrivateGoods v' := by
  intro i
  obtain ⟨g, hpos, hzero⟩ := hpriv i
  refine ⟨emb g, ?_, ?_⟩
  · rw [hval i g]; exact hpos
  · intro j hj; rw [hval j g]; exact hzero j hj

/-- Private goods persist when adding one good (`Option Good`, with `some` for old goods). -/
lemma HasPrivateGoods.option
    {v : Buyer → Good → ℝ} {v' : Buyer → Option Good → ℝ}
    (hpriv : HasPrivateGoods v) (hval : ∀ i g, v' i (some g) = v i g) :
    HasPrivateGoods v' :=
  hpriv.of_injective_embedding hval

lemma priv_injective_of_unique_pos {v : Buyer → Good → ℝ} (priv : Buyer → Good)
    (hpos : ∀ i : Buyer, 0 < v i (priv i))
    (hzero : ∀ i j : Buyer, j ≠ i → v j (priv i) = 0) :
    Function.Injective priv := by
  intro i j hij
  by_contra hne
  have h1 : 0 < v i (priv i) := hpos i
  have h2 : v i (priv j) = 0 := hzero j i hne
  rw [hij] at h1
  linarith

/-- A divisible allocation `x : Buyer → Good → ℝ` of unit-supply goods:
each coordinate is nonnegative and each good's total allocated fraction is at most `1`. -/
def IsFeasibleDivisibleAlloc [Fintype Buyer] (x : Buyer → Good → ℝ) : Prop :=
  (∀ i g, 0 ≤ x i g) ∧ (∀ g, ∑ i : Buyer, x i g ≤ 1)

/-- An **equal-income Fisher market equilibrium** for valuation table `v : Buyer → Good → ℝ`:
* `x` is a feasible divisible allocation of unit-supply goods,
* `u i = ∑ g, v i g * x i g > 0` is buyer `i`'s utility,
* `p g = max_i (v i g / u i) ≥ 0` is good `g`'s price,
* every buyer spends her unit budget (`∑ g, p g * x i g = 1`),
* every positive-price good is completely sold (`∑ i, x i g = 1`), and
* positive-price goods go only to buyers attaining the maximum bang-per-buck (`v i g / u i = p g`). -/
structure IsEqualIncomeEquilibrium [Fintype Buyer] [Fintype Good]
    (v : Buyer → Good → ℝ) (x : Buyer → Good → ℝ)
    (u : Buyer → ℝ) (p : Good → ℝ) : Prop where
  alloc_nonneg : ∀ i g, 0 ≤ x i g
  alloc_sum_le_one : ∀ g, ∑ i : Buyer, x i g ≤ 1
  util_eq : ∀ i, u i = ∑ g : Good, v i g * x i g
  util_pos : ∀ i, 0 < u i
  price_nonneg : ∀ g, 0 ≤ p g
  ratio_le_price : ∀ i g, v i g / u i ≤ p g
  exists_attainer : ∀ g, 0 < p g → ∃ i : Buyer, v i g / u i = p g
  buyer_spends_one : ∀ i, ∑ g : Good, p g * x i g = 1
  exhausted_of_price_pos : ∀ g, 0 < p g → ∑ i : Buyer, x i g = 1
  attains_of_alloc_pos : ∀ i g, 0 < p g → 0 < x i g → v i g / u i = p g

/-- A deterministic whole-good assignment `owner : Good → Buyer` rounding the equilibrium
`(x, u, p)` at price bound `Δ`:
* every positive-price good is assigned to a buyer who held a positive fraction of it in `x`
  (and who therefore attains the maximum ratio `v (owner g) g / u (owner g) = p g`),
* zero-price goods have zero value to every buyer, and
* every buyer's total whole-good expenditure lies in `[1 - Δ, 1 + Δ]`. -/
structure IsWholeGoodAssignment [Fintype Buyer] [DecidableEq Buyer] [Fintype Good]
    (v : Buyer → Good → ℝ) (x : Buyer → Good → ℝ)
    (u : Buyer → ℝ) (p : Good → ℝ) (Δ : ℝ) (owner : Good → Buyer) : Prop where
  alloc_pos_of_price_pos : ∀ g : Good, 0 < p g → 0 < x (owner g) g
  attains_of_price_pos : ∀ g : Good, 0 < p g → v (owner g) g / u (owner g) = p g
  val_owner_eq : ∀ g : Good, v (owner g) g = u (owner g) * p g
  val_zero_of_price_zero : ∀ g : Good, p g = 0 → ∀ j : Buyer, v j g = 0
  spending_lower : ∀ i : Buyer, 1 - Δ ≤ ∑ g with owner g = i, p g
  spending_upper : ∀ i : Buyer, ∑ g with owner g = i, p g ≤ 1 + Δ

end Definitions

/-! ### Basic Properties of Equal-Income Equilibria -/

namespace IsEqualIncomeEquilibrium

variable {Buyer Good : Type*} [Fintype Buyer] [Fintype Good]
variable {v x : Buyer → Good → ℝ} {u : Buyer → ℝ} {p : Good → ℝ}

lemma isFeasibleDivisibleAlloc (heq : IsEqualIncomeEquilibrium v x u p) :
    IsFeasibleDivisibleAlloc x :=
  ⟨heq.alloc_nonneg, heq.alloc_sum_le_one⟩

lemma util_ne_zero (heq : IsEqualIncomeEquilibrium v x u p) (i : Buyer) : u i ≠ 0 :=
  (heq.util_pos i).ne'

lemma alloc_le_one (heq : IsEqualIncomeEquilibrium v x u p) (i : Buyer) (g : Good) :
    x i g ≤ 1 := by
  have h1 : x i g ≤ ∑ j : Buyer, x j g :=
    Finset.single_le_sum (fun j _ => heq.alloc_nonneg j g) (Finset.mem_univ i)
  exact h1.trans (heq.alloc_sum_le_one g)

lemma val_le_util_mul_price (heq : IsEqualIncomeEquilibrium v x u p) (i : Buyer) (g : Good) :
    v i g ≤ u i * p g := by
  have h := (div_le_iff₀ (heq.util_pos i)).mp (heq.ratio_le_price i g)
  linarith

lemma price_eq_sup' [Nonempty Buyer] (heq : IsEqualIncomeEquilibrium v x u p)
    (hv : ∀ i g, 0 ≤ v i g) (g : Good) :
    p g = Finset.univ.sup' Finset.univ_nonempty (fun i => v i g / u i) := by
  apply le_antisymm
  · rcases eq_or_lt_of_le (heq.price_nonneg g) with hp0 | hpos
    · rw [← hp0]
      obtain ⟨i₀⟩ := ‹Nonempty Buyer›
      have h0 : 0 ≤ v i₀ g / u i₀ := div_nonneg (hv i₀ g) (heq.util_pos i₀).le
      exact h0.trans (Finset.le_sup' (fun i => v i g / u i) (Finset.mem_univ i₀))
    · obtain ⟨i, hi⟩ := heq.exists_attainer g hpos
      rw [← hi]
      exact Finset.le_sup' (fun j => v j g / u j) (Finset.mem_univ i)
  · exact Finset.sup'_le Finset.univ_nonempty _ (fun i _ => heq.ratio_le_price i g)

lemma val_eq_zero_of_price_zero (heq : IsEqualIncomeEquilibrium v x u p)
    (hv : ∀ i g, 0 ≤ v i g) {g : Good} (hp : p g = 0) (i : Buyer) :
    v i g = 0 := by
  have hle := heq.val_le_util_mul_price i g
  rw [hp, mul_zero] at hle
  exact le_antisymm hle (hv i g)

lemma attains_of_alloc_pos' (heq : IsEqualIncomeEquilibrium v x u p)
    (hv : ∀ i g, 0 ≤ v i g) {i : Buyer} {g : Good} (hx : 0 < x i g) :
    v i g / u i = p g := by
  rcases eq_or_lt_of_le (heq.price_nonneg g) with hp0 | hpos
  · rw [← hp0, heq.val_eq_zero_of_price_zero hv hp0.symm i, zero_div]
  · exact heq.attains_of_alloc_pos i g hpos hx

lemma val_eq_util_mul_price_of_alloc_pos (heq : IsEqualIncomeEquilibrium v x u p)
    (hv : ∀ i g, 0 ≤ v i g) {i : Buyer} {g : Good} (hx : 0 < x i g) :
    v i g = u i * p g := by
  have h := heq.attains_of_alloc_pos' hv hx
  rw [div_eq_iff (heq.util_ne_zero i), mul_comm] at h
  exact h

/-- Total expenditure collected by good `g` equals its price `p g` (both for `p g > 0` and `p g = 0`). -/
lemma col_spending_eq_price (heq : IsEqualIncomeEquilibrium v x u p) (g : Good) :
    ∑ i : Buyer, p g * x i g = p g := by
  rw [← Finset.mul_sum]
  rcases eq_or_lt_of_le (heq.price_nonneg g) with hp0 | hpos
  · rw [← hp0, zero_mul]
  · rw [heq.exhausted_of_price_pos g hpos, mul_one]

/-- The sum of all equilibrium prices equals the number of buyers. -/
lemma sum_price_eq_card_buyer (heq : IsEqualIncomeEquilibrium v x u p) :
    ∑ g : Good, p g = (Fintype.card Buyer : ℝ) := by
  calc
    ∑ g : Good, p g = ∑ g : Good, ∑ i : Buyer, p g * x i g := by
      refine Finset.sum_congr rfl fun g _ => (heq.col_spending_eq_price g).symm
    _ = ∑ i : Buyer, ∑ g : Good, p g * x i g := Finset.sum_comm
    _ = ∑ _i : Buyer, (1 : ℝ) := by
      refine Finset.sum_congr rfl fun i _ => heq.buyer_spends_one i
    _ = (Fintype.card Buyer : ℝ) := by simp

/-- Every buyer's equilibrium utility is at most her total value for all goods
(Section B.2, line 1497: `u_i ≤ 1 + δ_0`). -/
lemma util_le_sum_val (heq : IsEqualIncomeEquilibrium v x u p)
    {i : Buyer} (hv : ∀ g : Good, 0 ≤ v i g) :
    u i ≤ ∑ g : Good, v i g := by
  rw [heq.util_eq i]
  refine Finset.sum_le_sum fun g _ => ?_
  calc
    v i g * x i g ≤ v i g * 1 := mul_le_mul_of_nonneg_left (heq.alloc_le_one i g) (hv g)
    _ = v i g := mul_one _

/-- Every buyer values the entire set of goods at most `|Buyer| * u i` (Section B.2, line 1501). -/
lemma sum_val_le_card_mul_util (heq : IsEqualIncomeEquilibrium v x u p) (i : Buyer) :
    ∑ g : Good, v i g ≤ (Fintype.card Buyer : ℝ) * u i := by
  calc
    ∑ g : Good, v i g ≤ ∑ g : Good, u i * p g :=
      Finset.sum_le_sum fun g _ => heq.val_le_util_mul_price i g
    _ = u i * ∑ g : Good, p g := (Finset.mul_sum _ _ _).symm
    _ = (Fintype.card Buyer : ℝ) * u i := by
      rw [heq.sum_price_eq_card_buyer, mul_comm]

/-- If good `g` is valued positively only by buyer `i`, then in equilibrium `0 < p g`,
`p g = v i g / u i`, no other buyer holds `g`, and buyer `i` holds all of `g`. -/
lemma unique_pos_val_props (heq : IsEqualIncomeEquilibrium v x u p)
    {i : Buyer} {g : Good} (hpos : 0 < v i g) (hzero : ∀ j : Buyer, j ≠ i → v j g = 0) :
    0 < p g ∧ p g = v i g / u i ∧ (∀ j : Buyer, j ≠ i → x j g = 0) ∧ x i g = 1 := by
  have hrat_pos : 0 < v i g / u i := div_pos hpos (heq.util_pos i)
  have hpg_pos : 0 < p g := hrat_pos.trans_le (heq.ratio_le_price i g)
  obtain ⟨i₀, hi₀⟩ := heq.exists_attainer g hpg_pos
  have hi₀_eq : i₀ = i := by
    by_contra hne
    rw [hzero i₀ hne, zero_div] at hi₀
    linarith
  subst i₀
  have hother : ∀ j : Buyer, j ≠ i → x j g = 0 := by
    intro j hj
    by_contra hxj_ne
    have hxj_pos : 0 < x j g := lt_of_le_of_ne (heq.alloc_nonneg j g) (Ne.symm hxj_ne)
    have hatt := heq.attains_of_alloc_pos j g hpg_pos hxj_pos
    rw [hzero j hj, zero_div] at hatt
    linarith
  have hexh := heq.exhausted_of_price_pos g hpg_pos
  have hx1 : x i g = 1 := by
    classical
    rw [← hexh, Finset.sum_eq_single i]
    · intro j _ hj
      exact hother j hj
    · intro hi_abs
      exact False.elim (hi_abs (Finset.mem_univ i))
  exact ⟨hpg_pos, hi₀.symm, hother, hx1⟩

end IsEqualIncomeEquilibrium

/-! ### Lemma I.2 (Part 1): Existence of Equal-Income Equilibrium -/

section Existence

variable {Buyer Good : Type*} [Fintype Buyer] [Fintype Good]

/-- **Lemma I.2 (Existence)**: For finitely many buyers with budget `1`, nonnegative additive
values `v i g` for unit-supply goods, and a private good for each buyer that she alone values
positively, there exists an equal-income Fisher market equilibrium `(x, u, p)`. -/
theorem exists_equalIncomeEquilibrium
    (v : Buyer → Good → ℝ) (hv : ∀ i g, 0 ≤ v i g) (hpriv : HasPrivateGoods v) :
    ∃ (x : Buyer → Good → ℝ) (u : Buyer → ℝ) (p : Good → ℝ),
      IsEqualIncomeEquilibrium v x u p := by
  classical
  -- Step 1: Compactness of the feasible set of divisible allocations.
  let box : Set (Buyer → Good → ℝ) :=
    Set.pi Set.univ fun _ => Set.pi Set.univ fun _ => Set.Icc (0 : ℝ) 1
  let Feas : Set (Buyer → Good → ℝ) := { x | IsFeasibleDivisibleAlloc x }
  have hFeas_eq : Feas = box ∩ ⋂ g : Good, { x : Buyer → Good → ℝ | ∑ i : Buyer, x i g ≤ 1 } := by
    ext x
    simp only [Feas, box, IsFeasibleDivisibleAlloc, Set.mem_inter_iff, Set.mem_pi, Set.mem_univ,
      Set.mem_Icc, Set.mem_iInter, Set.mem_ofPred_eq, forall_true_left]
    constructor
    · rintro ⟨hnn, hsum⟩
      refine ⟨fun i g => ⟨hnn i g, ?_⟩, hsum⟩
      exact (Finset.single_le_sum (fun j _ => hnn j g) (Finset.mem_univ i)).trans (hsum g)
    · rintro ⟨hbox, hsum⟩
      exact ⟨fun i g => (hbox i g).1, hsum⟩
  have hbox_compact : IsCompact box :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
  have hclosed_cap : IsClosed (⋂ g : Good, { x : Buyer → Good → ℝ | ∑ i : Buyer, x i g ≤ 1 }) := by
    refine isClosed_iInter fun g => isClosed_le ?_ continuous_const
    have hsum_cont : ∀ s : Finset Buyer,
        Continuous (fun x : Buyer → Good → ℝ => ∑ i ∈ s, x i g) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simpa using continuous_const
      | @insert i₀ s' hi₀ ih =>
          simp_rw [Finset.sum_insert hi₀]
          have hcoord : Continuous (fun x : Buyer → Good → ℝ => x i₀ g) :=
            (continuous_apply g).comp (continuous_apply i₀)
          exact hcoord.add ih
    exact hsum_cont Finset.univ
  have hFeas_compact : IsCompact Feas := by
    rw [hFeas_eq]
    exact hbox_compact.inter_right hclosed_cap
  -- Step 2: Giving each buyer her private good yields a feasible allocation with positive product.
  let priv : Buyer → Good := fun i => (hpriv i).choose
  have hpriv_pos : ∀ i : Buyer, 0 < v i (priv i) := fun i => (hpriv i).choose_spec.1
  have hpriv_zero : ∀ i j : Buyer, j ≠ i → v j (priv i) = 0 := fun i => (hpriv i).choose_spec.2
  have hpriv_inj : Function.Injective priv :=
    priv_injective_of_unique_pos priv hpriv_pos hpriv_zero
  let x₀ : Buyer → Good → ℝ := fun i g => if g = priv i then 1 else 0
  have hx₀_feas : x₀ ∈ Feas := by
    refine ⟨fun i g => by simp only [x₀]; split_ifs <;> norm_num, fun g => ?_⟩
    simp only [x₀]
    by_cases hex : ∃ i : Buyer, g = priv i
    · obtain ⟨i₀, rfl⟩ := hex
      rw [Finset.sum_eq_single i₀]
      · simp
      · intro j _ hj
        have hne : priv i₀ ≠ priv j := fun h => hj (hpriv_inj h).symm
        simp [hne]
      · intro h_abs
        exact False.elim (h_abs (Finset.mem_univ i₀))
    · push Not at hex
      rw [Finset.sum_eq_zero]
      · norm_num
      · intro i _
        simp [hex i]
  let obj : (Buyer → Good → ℝ) → ℝ := fun y => ∏ i : Buyer, ∑ g : Good, v i g * y i g
  have hobj_cont : Continuous obj := by
    have hrow_cont : ∀ i : Buyer,
        Continuous (fun y : Buyer → Good → ℝ => ∑ g : Good, v i g * y i g) := by
      intro i
      have hsum : ∀ s : Finset Good,
          Continuous (fun y : Buyer → Good → ℝ => ∑ g ∈ s, v i g * y i g) := by
        intro s
        induction s using Finset.induction_on with
        | empty => simpa using continuous_const
        | @insert g₀ s' hg₀ ih =>
            simp_rw [Finset.sum_insert hg₀]
            have hcoord : Continuous (fun y : Buyer → Good → ℝ => y i g₀) :=
              (continuous_apply g₀).comp (continuous_apply i)
            exact (continuous_const.mul hcoord).add ih
      exact hsum Finset.univ
    have hprod : ∀ s : Finset Buyer,
        Continuous (fun y : Buyer → Good → ℝ => ∏ i ∈ s, ∑ g : Good, v i g * y i g) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simpa using continuous_const
      | @insert i₀ s' hi₀ ih =>
          simp_rw [Finset.prod_insert hi₀]
          exact (hrow_cont i₀).mul ih
    exact hprod Finset.univ
  have hobj_x₀_pos : 0 < obj x₀ := by
    refine Finset.prod_pos fun i _ => ?_
    have hsum_eq : (∑ g : Good, v i g * x₀ i g) = v i (priv i) := by
      rw [Finset.sum_eq_single (priv i)]
      · simp [x₀]
      · intro g _ hg
        simp [x₀, hg]
      · intro h_abs
        exact False.elim (h_abs (Finset.mem_univ (priv i)))
    rw [hsum_eq]
    exact hpriv_pos i
  -- Step 3: Pick a maximizer `x` of `obj` on `Feas`.
  obtain ⟨x, hx_feas, hmax⟩ :=
    hFeas_compact.exists_isMaxOn ⟨x₀, hx₀_feas⟩ hobj_cont.continuousOn
  rw [isMaxOn_iff] at hmax
  let u : Buyer → ℝ := fun i => ∑ g : Good, v i g * x i g
  have hobj_x_pos : 0 < obj x := hobj_x₀_pos.trans_le (hmax x₀ hx₀_feas)
  have hu_nonneg : ∀ i : Buyer, 0 ≤ u i := fun i =>
    Finset.sum_nonneg fun g _ => mul_nonneg (hv i g) (hx_feas.1 i g)
  have hu_pos : ∀ i : Buyer, 0 < u i := by
    intro i
    refine lt_of_le_of_ne (hu_nonneg i) fun h0 => ?_
    have hprod0 : obj x = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) h0.symm
    linarith
  -- Step 4: Define equilibrium prices `p g = max_i v i g / u i`.
  let p : Good → ℝ := fun g =>
    if hne : (Finset.univ : Finset Buyer).Nonempty then
      Finset.univ.sup' hne (fun i => v i g / u i)
    else 0
  have hp_nonneg : ∀ g : Good, 0 ≤ p g := by
    intro g
    simp only [p]
    split_ifs with hne
    · obtain ⟨i₀, hi₀⟩ := hne
      have h0 : 0 ≤ v i₀ g / u i₀ := div_nonneg (hv i₀ g) (hu_pos i₀).le
      exact h0.trans (Finset.le_sup' (fun i => v i g / u i) hi₀)
    · exact le_rfl
  have hrat_le : ∀ i g, v i g / u i ≤ p g := by
    intro i g
    have hne : (Finset.univ : Finset Buyer).Nonempty := ⟨i, Finset.mem_univ i⟩
    have hp_eq : p g = Finset.univ.sup' hne (fun j => v j g / u j) := by simp [p, hne]
    rw [hp_eq]
    exact Finset.le_sup' (fun j => v j g / u j) (Finset.mem_univ i)
  have hex_att : ∀ g, 0 < p g → ∃ i : Buyer, v i g / u i = p g := by
    intro g hpg
    by_cases hne : (Finset.univ : Finset Buyer).Nonempty
    · have hp_eq : p g = Finset.univ.sup' hne (fun i => v i g / u i) := by simp [p, hne]
      obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' hne (fun i => v i g / u i)
      exact ⟨i, hi.symm.trans hp_eq.symm⟩
    · simp [p, hne] at hpg
  -- Step 5: Every positive-price good is completely sold (`∑ i, x i g = 1`).
  have hexh : ∀ g, 0 < p g → ∑ i : Buyer, x i g = 1 := by
    intro g₀ hpg₀
    refine le_antisymm (hx_feas.2 g₀) ?_
    by_contra hlt
    push Not at hlt
    obtain ⟨i₀, hi₀⟩ := hex_att g₀ hpg₀
    have hvi₀_pos : 0 < v i₀ g₀ := by
      have : 0 < v i₀ g₀ / u i₀ := by linarith
      exact (div_pos_iff_of_pos_right (hu_pos i₀)).mp this
    let δ : ℝ := 1 - ∑ i : Buyer, x i g₀
    have hδ_pos : 0 < δ := sub_pos.mpr hlt
    let x' : Buyer → Good → ℝ := fun i g =>
      if i = i₀ ∧ g = g₀ then x i g + δ else x i g
    have hx'_feas : x' ∈ Feas := by
      refine ⟨fun i g => ?_, fun g => ?_⟩
      · simp only [x']
        split_ifs
        · linarith [hx_feas.1 i g]
        · exact hx_feas.1 i g
      · by_cases hg : g = g₀
        · subst hg
          have hsum_x' : (∑ i : Buyer, x' i g) = (∑ i : Buyer, x i g) + δ := by
            rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i₀),
                ← Finset.sum_erase_add _ _ (Finset.mem_univ i₀)]
            have her : ∑ i ∈ Finset.univ.erase i₀, x' i g =
                ∑ i ∈ Finset.univ.erase i₀, x i g := by
              refine Finset.sum_congr rfl fun i hi => ?_
              have hne : i ≠ i₀ := (Finset.mem_erase.mp hi).1
              simp [x', hne]
            rw [her]
            have hi₀_eq : x' i₀ g = x i₀ g + δ := by simp [x']
            rw [hi₀_eq]
            ring
          rw [hsum_x']
          dsimp [δ]
          linarith
        · have hsum_x' : (∑ i : Buyer, x' i g) = ∑ i : Buyer, x i g := by
            refine Finset.sum_congr rfl fun i _ => ?_
            simp [x', hg]
          rw [hsum_x']
          exact hx_feas.2 g
    have hu'_i₀ : (∑ g : Good, v i₀ g * x' i₀ g) = u i₀ + v i₀ g₀ * δ := by
      dsimp [u]
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ g₀),
          ← Finset.sum_erase_add _ _ (Finset.mem_univ g₀)]
      have her : ∑ g ∈ Finset.univ.erase g₀, v i₀ g * x' i₀ g =
          ∑ g ∈ Finset.univ.erase g₀, v i₀ g * x i₀ g := by
        refine Finset.sum_congr rfl fun g hg => ?_
        have hne : g ≠ g₀ := (Finset.mem_erase.mp hg).1
        simp [x', hne]
      rw [her]
      have hg₀_eq : x' i₀ g₀ = x i₀ g₀ + δ := by simp [x']
      rw [hg₀_eq]
      ring
    have hu'_other : ∀ i : Buyer, i ≠ i₀ → (∑ g : Good, v i g * x' i g) = u i := by
      intro i hi
      refine Finset.sum_congr rfl fun g _ => ?_
      simp [x', hi]
    have hrest_pos : 0 < ∏ i ∈ Finset.univ.erase i₀, u i :=
      Finset.prod_pos fun i _ => hu_pos i
    have hobj_lt : obj x < obj x' := by
      dsimp [obj]
      rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i₀),
          ← Finset.prod_erase_mul _ _ (Finset.mem_univ i₀)]
      have hprod_er : (∏ i ∈ Finset.univ.erase i₀, ∑ g : Good, v i g * x' i g) =
          ∏ i ∈ Finset.univ.erase i₀, u i := by
        refine Finset.prod_congr rfl fun i hi => ?_
        exact hu'_other i (Finset.mem_erase.mp hi).1
      rw [hprod_er, hu'_i₀]
      have hlt_u : u i₀ < u i₀ + v i₀ g₀ * δ := by nlinarith
      exact mul_lt_mul_of_pos_left hlt_u hrest_pos
    linarith [hmax x' hx'_feas]
  -- Step 6: Positive-price goods go only to maximizing buyers.
  have hatt_pos : ∀ i g, 0 < p g → 0 < x i g → v i g / u i = p g := by
    intro i₀ g₀ hpg₀ hxi₀
    refine le_antisymm (hrat_le i₀ g₀) ?_
    by_contra hlt
    push Not at hlt
    obtain ⟨j₀, hj₀⟩ := hex_att g₀ hpg₀
    have hij_ne : j₀ ≠ i₀ := by
      intro h_eq
      subst h_eq
      linarith
    have hvj₀_pos : 0 < v j₀ g₀ := by
      have : 0 < v j₀ g₀ / u j₀ := by linarith
      exact (div_pos_iff_of_pos_right (hu_pos j₀)).mp this
    have hcross : v i₀ g₀ * u j₀ < v j₀ g₀ * u i₀ := by
      have h1 : v i₀ g₀ / u i₀ < v j₀ g₀ / u j₀ := by linarith
      rwa [div_lt_div_iff₀ (hu_pos i₀) (hu_pos j₀)] at h1
    let D : ℝ := v j₀ g₀ * u i₀ - v i₀ g₀ * u j₀
    have hD_pos : 0 < D := sub_pos.mpr hcross
    let denom : ℝ := 2 * (v i₀ g₀ * v j₀ g₀ + 1)
    have hdenom_pos : 0 < denom := by
      have : 0 ≤ v i₀ g₀ * v j₀ g₀ := mul_nonneg (hv i₀ g₀) hvj₀_pos.le
      linarith
    let ε : ℝ := min (x i₀ g₀) (D / denom)
    have hε_pos : 0 < ε := lt_min hxi₀ (div_pos hD_pos hdenom_pos)
    have hε_le_x : ε ≤ x i₀ g₀ := min_le_left _ _
    have hε_le_D : ε ≤ D / denom := min_le_right _ _
    have hε_prod : ε * (v i₀ g₀ * v j₀ g₀) < D := by
      have h1 : ε * denom ≤ D := (le_div_iff₀ hdenom_pos).mp hε_le_D
      have h2 : ε * (v i₀ g₀ * v j₀ g₀) < ε * denom := by
        dsimp [denom]
        nlinarith [mul_nonneg (hv i₀ g₀) hvj₀_pos.le]
      linarith
    let x' : Buyer → Good → ℝ := fun i g =>
      if i = i₀ ∧ g = g₀ then x i₀ g₀ - ε
      else if i = j₀ ∧ g = g₀ then x j₀ g₀ + ε
      else x i g
    have hx'_feas : x' ∈ Feas := by
      refine ⟨fun i g => ?_, fun g => ?_⟩
      · simp only [x']
        split_ifs
        · linarith
        · linarith [hx_feas.1 j₀ g₀]
        · exact hx_feas.1 i g
      · by_cases hg : g = g₀
        · subst hg
          have hj₀_mem : j₀ ∈ Finset.univ.erase i₀ :=
            Finset.mem_erase.mpr ⟨hij_ne, Finset.mem_univ j₀⟩
          rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i₀),
              ← Finset.sum_erase_add _ _ hj₀_mem]
          have hsum_orig : (∑ i : Buyer, x i g) =
              (∑ i ∈ (Finset.univ.erase i₀).erase j₀, x i g) + x j₀ g + x i₀ g := by
            rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i₀),
                ← Finset.sum_erase_add _ _ hj₀_mem]
          have her : ∑ i ∈ (Finset.univ.erase i₀).erase j₀, x' i g =
              ∑ i ∈ (Finset.univ.erase i₀).erase j₀, x i g := by
            refine Finset.sum_congr rfl fun i hi => ?_
            have hi_ne_j : i ≠ j₀ := (Finset.mem_erase.mp hi).1
            have hi_ne_i : i ≠ i₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
            simp [x', hi_ne_i, hi_ne_j]
          have hxi' : x' i₀ g = x i₀ g - ε := by simp [x']
          have hxj' : x' j₀ g = x j₀ g + ε := by simp [x', hij_ne]
          rw [her, hxi', hxj']
          linarith [hx_feas.2 g]
        · have hsum_eq : (∑ i : Buyer, x' i g) = ∑ i : Buyer, x i g := by
            refine Finset.sum_congr rfl fun i _ => ?_
            simp [x', hg]
          rw [hsum_eq]
          exact hx_feas.2 g
    have hu'_i₀ : (∑ g : Good, v i₀ g * x' i₀ g) = u i₀ - ε * v i₀ g₀ := by
      dsimp [u]
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ g₀),
          ← Finset.sum_erase_add _ _ (Finset.mem_univ g₀)]
      have her : ∑ g ∈ Finset.univ.erase g₀, v i₀ g * x' i₀ g =
          ∑ g ∈ Finset.univ.erase g₀, v i₀ g * x i₀ g := by
        refine Finset.sum_congr rfl fun g hg => ?_
        have hne : g ≠ g₀ := (Finset.mem_erase.mp hg).1
        simp [x', hne]
      have hxi' : x' i₀ g₀ = x i₀ g₀ - ε := by simp [x']
      rw [her, hxi']
      ring
    have hu'_j₀ : (∑ g : Good, v j₀ g * x' j₀ g) = u j₀ + ε * v j₀ g₀ := by
      dsimp [u]
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ g₀),
          ← Finset.sum_erase_add _ _ (Finset.mem_univ g₀)]
      have her : ∑ g ∈ Finset.univ.erase g₀, v j₀ g * x' j₀ g =
          ∑ g ∈ Finset.univ.erase g₀, v j₀ g * x j₀ g := by
        refine Finset.sum_congr rfl fun g hg => ?_
        have hne : g ≠ g₀ := (Finset.mem_erase.mp hg).1
        simp [x', hne]
      have hxj' : x' j₀ g₀ = x j₀ g₀ + ε := by simp [x', hij_ne]
      rw [her, hxj']
      ring
    have hu'_other : ∀ i : Buyer, i ≠ i₀ → i ≠ j₀ →
        (∑ g : Good, v i g * x' i g) = u i := by
      intro i hi1 hi2
      refine Finset.sum_congr rfl fun g _ => ?_
      simp [x', hi1, hi2]
    have hj₀_mem : j₀ ∈ Finset.univ.erase i₀ :=
      Finset.mem_erase.mpr ⟨hij_ne, Finset.mem_univ j₀⟩
    have hrest_pos : 0 < ∏ i ∈ (Finset.univ.erase i₀).erase j₀, u i :=
      Finset.prod_pos fun i _ => hu_pos i
    have hpair_lt : u i₀ * u j₀ < (u i₀ - ε * v i₀ g₀) * (u j₀ + ε * v j₀ g₀) := by
      have hid : (u i₀ - ε * v i₀ g₀) * (u j₀ + ε * v j₀ g₀) - u i₀ * u j₀ =
          ε * (D - ε * (v i₀ g₀ * v j₀ g₀)) := by
        dsimp [D]
        ring
      have hpos_diff : 0 < ε * (D - ε * (v i₀ g₀ * v j₀ g₀)) :=
        mul_pos hε_pos (sub_pos.mpr hε_prod)
      linarith
    have hobj_lt : obj x < obj x' := by
      dsimp [obj]
      rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i₀),
          ← Finset.prod_erase_mul _ _ hj₀_mem,
          ← Finset.prod_erase_mul (Finset.univ) (fun i => ∑ g : Good, v i g * x' i g)
              (Finset.mem_univ i₀),
          ← Finset.prod_erase_mul (Finset.univ.erase i₀) (fun i => ∑ g : Good, v i g * x' i g)
              hj₀_mem]
      have hprod_er :
          (∏ i ∈ (Finset.univ.erase i₀).erase j₀, ∑ g : Good, v i g * x' i g) =
            ∏ i ∈ (Finset.univ.erase i₀).erase j₀, u i := by
        refine Finset.prod_congr rfl fun i hi => ?_
        have hi_ne_j : i ≠ j₀ := (Finset.mem_erase.mp hi).1
        have hi_ne_i : i ≠ i₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
        exact hu'_other i hi_ne_i hi_ne_j
      rw [hprod_er, hu'_i₀, hu'_j₀]
      have h1 : (∏ i ∈ (Finset.univ.erase i₀).erase j₀, u i) * u j₀ * u i₀ =
          (∏ i ∈ (Finset.univ.erase i₀).erase j₀, u i) * (u i₀ * u j₀) := by ring
      have h2 : (∏ i ∈ (Finset.univ.erase i₀).erase j₀, u i) *
            (u j₀ + ε * v j₀ g₀) * (u i₀ - ε * v i₀ g₀) =
          (∏ i ∈ (Finset.univ.erase i₀).erase j₀, u i) *
            ((u i₀ - ε * v i₀ g₀) * (u j₀ + ε * v j₀ g₀)) := by ring
      rw [h1, h2]
      exact mul_lt_mul_of_pos_left hpair_lt hrest_pos
    linarith [hmax x' hx'_feas]
  -- Step 7: Each buyer spends `u i / u i = 1`.
  have hspend : ∀ i : Buyer, ∑ g : Good, p g * x i g = 1 := by
    intro i
    have hterm : ∀ g : Good, p g * x i g = (v i g * x i g) * (u i)⁻¹ := by
      intro g
      rcases eq_or_lt_of_le (hx_feas.1 i g) with hx0 | hx_pos
      · rw [← hx0, mul_zero, mul_zero, zero_mul]
      · rcases eq_or_lt_of_le (hp_nonneg g) with hp0 | hp_pos
        · have hv0 : v i g / u i = 0 := by
            refine le_antisymm ?_ (div_nonneg (hv i g) (hu_pos i).le)
            linarith [hrat_le i g]
          rw [← hp0, zero_mul]
          have : (v i g * x i g) * (u i)⁻¹ = (v i g / u i) * x i g := by
            rw [div_eq_mul_inv]; ring
          rw [this, hv0, zero_mul]
        · rw [← hatt_pos i g hp_pos hx_pos, div_eq_mul_inv]
          ring
    calc
      ∑ g : Good, p g * x i g = ∑ g : Good, (v i g * x i g) * (u i)⁻¹ :=
        Finset.sum_congr rfl fun g _ => hterm g
      _ = (∑ g : Good, v i g * x i g) * (u i)⁻¹ := (Finset.sum_mul _ _ _).symm
      _ = u i / u i := (div_eq_mul_inv (u i) (u i)).symm
      _ = 1 := div_self (hu_pos i).ne'
  exact ⟨x, u, p, {
    alloc_nonneg := hx_feas.1
    alloc_sum_le_one := hx_feas.2
    util_eq := fun _ => rfl
    util_pos := hu_pos
    price_nonneg := hp_nonneg
    ratio_le_price := hrat_le
    exists_attainer := hex_att
    buyer_spends_one := hspend
    exhausted_of_price_pos := hexh
    attains_of_alloc_pos := hatt_pos
  }⟩

end Existence

/-! ### Lemma I.2 (Part 2): Optimality and Uniqueness of Equilibrium Utilities and Prices -/

section Uniqueness

variable {Buyer Good : Type*} [Fintype Buyer] [Fintype Good]

/-- For any feasible divisible allocation `x'` with utilities `w i = ∑ g, v i g * x' i g`,
an equilibrium `(x, u, p)` satisfies `∑ i, w i / u i ≤ |Buyer|`. -/
lemma IsEqualIncomeEquilibrium.sum_ratio_le_card
    {v x x' : Buyer → Good → ℝ} {u w : Buyer → ℝ} {p : Good → ℝ}
    (heq : IsEqualIncomeEquilibrium v x u p)
    (hx' : IsFeasibleDivisibleAlloc x')
    (hw : ∀ i : Buyer, w i = ∑ g : Good, v i g * x' i g) :
    ∑ i : Buyer, w i / u i ≤ (Fintype.card Buyer : ℝ) := by
  have hrow : ∀ i : Buyer, w i / u i ≤ ∑ g : Good, p g * x' i g := by
    intro i
    rw [hw i, div_eq_mul_inv, Finset.sum_mul]
    refine Finset.sum_le_sum fun g _ => ?_
    have h1 : v i g * x' i g * (u i)⁻¹ = (v i g / u i) * x' i g := by
      rw [div_eq_mul_inv]; ring
    rw [h1]
    exact mul_le_mul_of_nonneg_right (heq.ratio_le_price i g) (hx'.1 i g)
  calc
    ∑ i : Buyer, w i / u i ≤ ∑ i : Buyer, ∑ g : Good, p g * x' i g :=
      Finset.sum_le_sum fun i _ => hrow i
    _ = ∑ g : Good, p g * (∑ i : Buyer, x' i g) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun g _ => (Finset.mul_sum _ _ _).symm
    _ ≤ ∑ g : Good, p g * 1 := by
      refine Finset.sum_le_sum fun g _ => ?_
      exact mul_le_mul_of_nonneg_left (hx'.2 g) (heq.price_nonneg g)
    _ = ∑ g : Good, p g := by simp
    _ = (Fintype.card Buyer : ℝ) := heq.sum_price_eq_card_buyer

/-- Equilibrium utilities uniquely maximize `∑ i, log (w i)` over all positive feasible utility
vectors `w`. -/
theorem IsEqualIncomeEquilibrium.sum_log_util_le_and_eq_iff
    {v x x' : Buyer → Good → ℝ} {u w : Buyer → ℝ} {p : Good → ℝ}
    (heq : IsEqualIncomeEquilibrium v x u p)
    (hx' : IsFeasibleDivisibleAlloc x')
    (hw : ∀ i : Buyer, w i = ∑ g : Good, v i g * x' i g)
    (hw_pos : ∀ i : Buyer, 0 < w i) :
    (∑ i : Buyer, Real.log (w i) ≤ ∑ i : Buyer, Real.log (u i)) ∧
      ((∑ i : Buyer, Real.log (w i) = ∑ i : Buyer, Real.log (u i)) ↔ w = u) := by
  have hr_pos : ∀ i : Buyer, 0 < w i / u i := fun i => div_pos (hw_pos i) (heq.util_pos i)
  have hlog_le : ∀ i : Buyer, Real.log (w i / u i) ≤ w i / u i - 1 :=
    fun i => Real.log_le_sub_one_of_pos (hr_pos i)
  have hlog_diff : ∀ i : Buyer, Real.log (w i / u i) = Real.log (w i) - Real.log (u i) :=
    fun i => Real.log_div (hw_pos i).ne' (heq.util_ne_zero i)
  have hsum_sub_le : (∑ i : Buyer, (w i / u i - 1)) ≤ 0 := by
    rw [Finset.sum_sub_distrib]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    linarith [heq.sum_ratio_le_card hx' hw]
  have hsum_log_div : (∑ i : Buyer, Real.log (w i / u i)) =
      (∑ i : Buyer, Real.log (w i)) - ∑ i : Buyer, Real.log (u i) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => hlog_diff i
  have hmain_le : ∑ i : Buyer, Real.log (w i) ≤ ∑ i : Buyer, Real.log (u i) := by
    have h1 : ∑ i : Buyer, Real.log (w i / u i) ≤ ∑ i : Buyer, (w i / u i - 1) :=
      Finset.sum_le_sum fun i _ => hlog_le i
    linarith [h1.trans hsum_sub_le]
  refine ⟨hmain_le, ?_⟩
  constructor
  · intro heq_sum
    have hsum_eq : ∑ i : Buyer, Real.log (w i / u i) = ∑ i : Buyer, (w i / u i - 1) := by
      have h0 : ∑ i : Buyer, Real.log (w i / u i) = 0 := by linarith
      have h1 : ∑ i : Buyer, Real.log (w i / u i) ≤ ∑ i : Buyer, (w i / u i - 1) :=
        Finset.sum_le_sum fun i _ => hlog_le i
      linarith
    have hall_eq : ∀ i ∈ (Finset.univ : Finset Buyer),
        Real.log (w i / u i) = w i / u i - 1 :=
      (Finset.sum_eq_sum_iff_of_le fun i _ => hlog_le i).mp hsum_eq
    funext i
    have hi := hall_eq i (Finset.mem_univ i)
    have hr1 : w i / u i = 1 := by
      by_contra hne
      linarith [Real.log_lt_sub_one_of_pos (hr_pos i) hne]
    exact (div_eq_one_iff_eq (heq.util_ne_zero i)).mp hr1
  · rintro rfl
    rfl

/-- Equilibrium utilities maximize `∏ i, w i` over all nonnegative feasible utility vectors `w`,
and uniquely so whenever `Buyer` is nonempty. -/
theorem IsEqualIncomeEquilibrium.prod_util_le
    {v x x' : Buyer → Good → ℝ} {u w : Buyer → ℝ} {p : Good → ℝ}
    (heq : IsEqualIncomeEquilibrium v x u p)
    (hx' : IsFeasibleDivisibleAlloc x')
    (hw : ∀ i : Buyer, w i = ∑ g : Good, v i g * x' i g)
    (hw_nonneg : ∀ i : Buyer, 0 ≤ w i) :
    ∏ i : Buyer, w i ≤ ∏ i : Buyer, u i := by
  by_cases hzero : ∃ i : Buyer, w i = 0
  · obtain ⟨i₀, hi₀⟩ := hzero
    have hprod0 : ∏ i : Buyer, w i = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i₀) hi₀
    rw [hprod0]
    exact Finset.prod_nonneg fun i _ => (heq.util_pos i).le
  · push Not at hzero
    have hw_pos : ∀ i : Buyer, 0 < w i :=
      fun i => lt_of_le_of_ne (hw_nonneg i) (Ne.symm (hzero i))
    have hlog := (heq.sum_log_util_le_and_eq_iff hx' hw hw_pos).1
    have hexp_w : Real.exp (∑ i : Buyer, Real.log (w i)) = ∏ i : Buyer, w i := by
      rw [Real.exp_sum]
      refine Finset.prod_congr rfl fun i _ => Real.exp_log (hw_pos i)
    have hexp_u : Real.exp (∑ i : Buyer, Real.log (u i)) = ∏ i : Buyer, u i := by
      rw [Real.exp_sum]
      refine Finset.prod_congr rfl fun i _ => Real.exp_log (heq.util_pos i)
    rw [← hexp_w, ← hexp_u]
    exact Real.exp_le_exp.mpr hlog

theorem IsEqualIncomeEquilibrium.prod_util_eq_iff [Nonempty Buyer]
    {v x x' : Buyer → Good → ℝ} {u w : Buyer → ℝ} {p : Good → ℝ}
    (heq : IsEqualIncomeEquilibrium v x u p)
    (hx' : IsFeasibleDivisibleAlloc x')
    (hw : ∀ i : Buyer, w i = ∑ g : Good, v i g * x' i g)
    (hw_nonneg : ∀ i : Buyer, 0 ≤ w i) :
    (∏ i : Buyer, w i = ∏ i : Buyer, u i) ↔ w = u := by
  constructor
  · intro hprod_eq
    have hu_prod_pos : 0 < ∏ i : Buyer, u i :=
      Finset.prod_pos fun i _ => heq.util_pos i
    have hw_pos : ∀ i : Buyer, 0 < w i := by
      intro i
      refine lt_of_le_of_ne (hw_nonneg i) fun h0 => ?_
      have : ∏ j : Buyer, w j = 0 := Finset.prod_eq_zero (Finset.mem_univ i) h0.symm
      linarith
    have hlog_eq : ∑ i : Buyer, Real.log (w i) = ∑ i : Buyer, Real.log (u i) := by
      have h1 : Real.log (∏ i : Buyer, w i) = ∑ i : Buyer, Real.log (w i) :=
        Real.log_prod fun i _ => (hw_pos i).ne'
      have h2 : Real.log (∏ i : Buyer, u i) = ∑ i : Buyer, Real.log (u i) :=
        Real.log_prod fun i _ => heq.util_ne_zero i
      rw [← h1, ← h2, hprod_eq]
    exact (heq.sum_log_util_le_and_eq_iff hx' hw hw_pos).2.mp hlog_eq
  · rintro rfl
    rfl

/-- **Lemma I.2 (Uniqueness)**: The equilibrium utility vector `u` and price vector `p` are unique. -/
theorem IsEqualIncomeEquilibrium.unique_util_and_price
    {v x₁ x₂ : Buyer → Good → ℝ} {u₁ u₂ : Buyer → ℝ} {p₁ p₂ : Good → ℝ}
    (heq₁ : IsEqualIncomeEquilibrium v x₁ u₁ p₁)
    (heq₂ : IsEqualIncomeEquilibrium v x₂ u₂ p₂) :
    u₁ = u₂ ∧ p₁ = p₂ := by
  have hle₁ := (heq₁.sum_log_util_le_and_eq_iff heq₂.isFeasibleDivisibleAlloc
    heq₂.util_eq heq₂.util_pos).1
  have hle₂ := (heq₂.sum_log_util_le_and_eq_iff heq₁.isFeasibleDivisibleAlloc
    heq₁.util_eq heq₁.util_pos).1
  have hlog_eq : ∑ i : Buyer, Real.log (u₂ i) = ∑ i : Buyer, Real.log (u₁ i) :=
    le_antisymm hle₁ hle₂
  have hu_eq : u₂ = u₁ :=
    (heq₁.sum_log_util_le_and_eq_iff heq₂.isFeasibleDivisibleAlloc
      heq₂.util_eq heq₂.util_pos).2.mp hlog_eq
  subst hu_eq
  refine ⟨rfl, funext fun g => le_antisymm ?_ ?_⟩
  · rcases eq_or_lt_of_le (heq₁.price_nonneg g) with hp0 | hpos
    · rw [← hp0]
      exact heq₂.price_nonneg g
    · obtain ⟨i, hi⟩ := heq₁.exists_attainer g hpos
      rw [← hi]
      exact heq₂.ratio_le_price i g
  · rcases eq_or_lt_of_le (heq₂.price_nonneg g) with hp0 | hpos
    · rw [← hp0]
      exact heq₁.price_nonneg g
    · obtain ⟨i, hi⟩ := heq₂.exists_attainer g hpos
      rw [← hi]
      exact heq₁.ratio_le_price i g

end Uniqueness

/-! ### Lemma I.2 (Part 3): Utility and Price Monotonicity on Adding Goods -/

section AddingGoods

variable {Buyer Good Good' : Type*} [Fintype Buyer] [Fintype Good] [Fintype Good']

/-- **Lemma I.2 (Utility monotonicity on adding goods, general embedding form)**:
If market `v'` extends market `v` along an injective good embedding `emb : Good → Good'`
(`v' i (emb g) = v i g`), then every buyer's equilibrium utility weakly increases:
`u i ≤ u' i` for all `i : Buyer`. -/
theorem util_le_of_injective_embedding
    {v x : Buyer → Good → ℝ} {u : Buyer → ℝ} {p : Good → ℝ}
    {v' x' : Buyer → Good' → ℝ} {u' : Buyer → ℝ} {p' : Good' → ℝ}
    (emb : Good → Good') (hemb : Function.Injective emb)
    (hval : ∀ i g, v' i (emb g) = v i g)
    (heq : IsEqualIncomeEquilibrium v x u p)
    (heq' : IsEqualIncomeEquilibrium v' x' u' p') :
    ∀ i : Buyer, u i ≤ u' i := by
  classical
  intro i₀
  have hne : (Finset.univ : Finset Buyer).Nonempty := ⟨i₀, Finset.mem_univ i₀⟩
  let r : ℝ := Finset.univ.sup' hne (fun i => u i / u' i)
  have hr_ge : ∀ i : Buyer, u i / u' i ≤ r :=
    fun i => Finset.le_sup' (fun j => u j / u' j) (Finset.mem_univ i)
  have hu_le_r : ∀ i : Buyer, u i ≤ r * u' i :=
    fun i => (div_le_iff₀ (heq'.util_pos i)).mp (hr_ge i)
  suffices hr_le_one : r ≤ 1 by
    have h1 : u i₀ / u' i₀ ≤ 1 := (hr_ge i₀).trans hr_le_one
    exact (div_le_one (heq'.util_pos i₀)).mp h1
  by_contra hr_gt_one
  push Not at hr_gt_one
  have hr_pos : 0 < r := zero_lt_one.trans hr_gt_one
  -- `S` is the nonempty set of buyers attaining the maximum ratio `r = max_i u i / u' i`.
  let S : Finset Buyer := Finset.univ.filter fun i => u i / u' i = r
  obtain ⟨i_max, _, hi_max⟩ := Finset.exists_mem_eq_sup' hne (fun i => u i / u' i)
  have hS_ne : S.Nonempty := ⟨i_max, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi_max.symm⟩⟩
  have hS_card_pos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hS_ne.card_pos
  have hu_eq_on_S : ∀ i ∈ S, u i = r * u' i := by
    intro i hi
    have h := (Finset.mem_filter.mp hi).2
    exact (div_eq_iff (heq'.util_ne_zero i)).mp h
  have hu_lt_off_S : ∀ j : Buyer, j ∉ S → u j < r * u' j := by
    intro j hj
    have hne_r : u j / u' j ≠ r := by
      intro h_eq
      exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h_eq⟩)
    have hlt_r : u j / u' j < r := lt_of_le_of_ne (hr_ge j) hne_r
    exact (div_lt_iff₀ (heq'.util_pos j)).mp hlt_r
  -- `G_S` is the set of old positive-price goods formerly held in part by a buyer in `S`.
  let G_S : Finset Good := Finset.univ.filter fun g => 0 < p g ∧ ∃ i ∈ S, 0 < x i g
  -- Every good `g ∈ G_S` now has price `p' (emb g) = r * p g`, and only `S` can hold `emb g` in `x'`.
  have hG_S_props : ∀ g ∈ G_S,
      p' (emb g) = r * p g ∧ ∑ i ∈ S, x' i (emb g) = 1 := by
    intro g hg
    rcases (Finset.mem_filter.mp hg).2 with ⟨hpg_pos, i₁, hi₁S, hxi₁_pos⟩
    have hatt₁ : v i₁ g / u i₁ = p g := heq.attains_of_alloc_pos i₁ g hpg_pos hxi₁_pos
    have hvi₁ : v i₁ g = r * u' i₁ * p g := by
      have h1 : v i₁ g = p g * u i₁ := (div_eq_iff (heq.util_ne_zero i₁)).mp hatt₁
      rw [h1, hu_eq_on_S i₁ hi₁S]
      ring
    have hrat_i₁ : v' i₁ (emb g) / u' i₁ = r * p g := by
      rw [hval i₁ g, hvi₁]
      have hu'ne := heq'.util_ne_zero i₁
      field_simp
    have hrp_le_p' : r * p g ≤ p' (emb g) := by
      rw [← hrat_i₁]
      exact heq'.ratio_le_price i₁ (emb g)
    have hp'_pos : 0 < p' (emb g) := (mul_pos hr_pos hpg_pos).trans_le hrp_le_p'
    have hp'_le_rp : p' (emb g) ≤ r * p g := by
      obtain ⟨j, hj⟩ := heq'.exists_attainer (emb g) hp'_pos
      rw [← hj, hval j g, div_le_iff₀ (heq'.util_pos j)]
      calc
        v j g ≤ u j * p g := heq.val_le_util_mul_price j g
        _ ≤ (r * u' j) * p g := mul_le_mul_of_nonneg_right (hu_le_r j) hpg_pos.le
        _ = r * p g * u' j := by ring
    have hp'_eq : p' (emb g) = r * p g := le_antisymm hp'_le_rp hrp_le_p'
    have hoff_zero : ∀ j : Buyer, j ∉ S → x' j (emb g) = 0 := by
      intro j hj
      by_contra hxj_ne
      have hxj_pos : 0 < x' j (emb g) :=
        lt_of_le_of_ne (heq'.alloc_nonneg j (emb g)) (Ne.symm hxj_ne)
      have hatt_j := heq'.attains_of_alloc_pos j (emb g) hp'_pos hxj_pos
      rw [hval j g, hp'_eq, div_eq_iff (heq'.util_ne_zero j)] at hatt_j
      have hlt_j : v j g < r * p g * u' j := by
        calc
          v j g ≤ u j * p g := heq.val_le_util_mul_price j g
          _ < (r * u' j) * p g := mul_lt_mul_of_pos_right (hu_lt_off_S j hj) hpg_pos
          _ = r * p g * u' j := by ring
      linarith
    have hexh' := heq'.exhausted_of_price_pos (emb g) hp'_pos
    have hsum_S : ∑ i ∈ S, x' i (emb g) = 1 := by
      rw [← hexh']
      exact Finset.sum_subset (Finset.subset_univ S) fun j _ hj => hoff_zero j hj
    exact ⟨hp'_eq, hsum_S⟩
  -- Old market expenditure bound: `|S| ≤ ∑ g ∈ G_S, p g`.
  have hold_spend : (S.card : ℝ) ≤ ∑ g ∈ G_S, p g := by
    calc
      (S.card : ℝ) = ∑ i ∈ S, (1 : ℝ) := by simp
      _ = ∑ i ∈ S, ∑ g : Good, p g * x i g :=
        Finset.sum_congr rfl fun i _ => (heq.buyer_spends_one i).symm
      _ = ∑ g : Good, ∑ i ∈ S, p g * x i g := Finset.sum_comm
      _ = ∑ g ∈ G_S, ∑ i ∈ S, p g * x i g := by
        symm
        refine Finset.sum_subset (Finset.subset_univ G_S) fun g _ hg => ?_
        have hg' : ¬ (0 < p g ∧ ∃ i ∈ S, 0 < x i g) := fun h =>
          hg (Finset.mem_filter.mpr ⟨Finset.mem_univ g, h⟩)
        by_cases hpg : 0 < p g
        · have hall0 : ∀ i ∈ S, x i g = 0 := by
            intro i hi
            by_contra hne0
            have hxpos : 0 < x i g := lt_of_le_of_ne (heq.alloc_nonneg i g) (Ne.symm hne0)
            exact hg' ⟨hpg, i, hi, hxpos⟩
          exact Finset.sum_eq_zero fun i hi => by rw [hall0 i hi, mul_zero]
        · have hp0 : p g = 0 := le_antisymm (not_lt.mp hpg) (heq.price_nonneg g)
          exact Finset.sum_eq_zero fun i _ => by rw [hp0, zero_mul]
      _ ≤ ∑ g ∈ G_S, p g := by
        refine Finset.sum_le_sum fun g _ => ?_
        rw [← Finset.mul_sum]
        have hsum_le : ∑ i ∈ S, x i g ≤ 1 := by
          calc
            ∑ i ∈ S, x i g ≤ ∑ i : Buyer, x i g :=
              Finset.sum_le_univ_sum_of_nonneg fun i => heq.alloc_nonneg i g
            _ ≤ 1 := heq.alloc_sum_le_one g
        exact (mul_le_mul_of_nonneg_left hsum_le (heq.price_nonneg g)).trans (mul_one (p g)).le
  -- New market expenditure bound: `r * ∑ g ∈ G_S, p g ≤ |S|`.
  have hnew_spend : r * ∑ g ∈ G_S, p g ≤ (S.card : ℝ) := by
    let embF : Good ↪ Good' := ⟨emb, hemb⟩
    calc
      r * ∑ g ∈ G_S, p g = ∑ g ∈ G_S, (r * p g) * 1 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun _ _ => by ring
      _ = ∑ g ∈ G_S, ∑ i ∈ S, p' (emb g) * x' i (emb g) := by
        refine Finset.sum_congr rfl fun g hg => ?_
        obtain ⟨hp'_eq, hsum_S⟩ := hG_S_props g hg
        rw [← Finset.mul_sum, hp'_eq, hsum_S]
      _ = ∑ g' ∈ G_S.map embF, ∑ i ∈ S, p' g' * x' i g' :=
        (Finset.sum_map G_S embF fun g' => ∑ i ∈ S, p' g' * x' i g').symm
      _ ≤ ∑ g' : Good', ∑ i ∈ S, p' g' * x' i g' := by
        refine Finset.sum_le_univ_sum_of_nonneg fun g' => ?_
        exact Finset.sum_nonneg fun i _ =>
          mul_nonneg (heq'.price_nonneg g') (heq'.alloc_nonneg i g')
      _ = ∑ i ∈ S, ∑ g' : Good', p' g' * x' i g' := Finset.sum_comm
      _ = ∑ i ∈ S, (1 : ℝ) :=
        Finset.sum_congr rfl fun i _ => heq'.buyer_spends_one i
      _ = (S.card : ℝ) := by simp
  have hrS_le_S : r * (S.card : ℝ) ≤ (S.card : ℝ) :=
    (mul_le_mul_of_nonneg_left hold_spend hr_pos.le).trans hnew_spend
  have hrS_gt_S : (S.card : ℝ) < r * (S.card : ℝ) := by nlinarith
  linarith

/-- Adding goods weakly decreases the equilibrium price of every old good
(Section B.2, lines 1498–1499). -/
theorem price_le_of_injective_embedding
    {v x : Buyer → Good → ℝ} {u : Buyer → ℝ} {p : Good → ℝ}
    {v' x' : Buyer → Good' → ℝ} {u' : Buyer → ℝ} {p' : Good' → ℝ}
    (emb : Good → Good') (hemb : Function.Injective emb)
    (hv : ∀ i g, 0 ≤ v i g)
    (hval : ∀ i g, v' i (emb g) = v i g)
    (heq : IsEqualIncomeEquilibrium v x u p)
    (heq' : IsEqualIncomeEquilibrium v' x' u' p') :
    ∀ g : Good, p' (emb g) ≤ p g := by
  have hu_mono := util_le_of_injective_embedding emb hemb hval heq heq'
  intro g
  rcases eq_or_lt_of_le (heq'.price_nonneg (emb g)) with hp0 | hpos
  · rw [← hp0]
    exact heq.price_nonneg g
  · obtain ⟨i, hi⟩ := heq'.exists_attainer (emb g) hpos
    rw [← hi, hval i g]
    calc
      v i g / u' i ≤ v i g / u i :=
        div_le_div_of_nonneg_left (hv i g) (heq.util_pos i) (hu_mono i)
      _ ≤ p g := heq.ratio_le_price i g

/-- **Lemma I.2 (Utility monotonicity on adding one good via `Option Good`)**:
Adding one good (`none`) while keeping old good values unchanged on `some g` weakly increases
every buyer's equilibrium utility. -/
theorem util_le_add_good
    {v x : Buyer → Good → ℝ} {u : Buyer → ℝ} {p : Good → ℝ}
    {v' x' : Buyer → Option Good → ℝ} {u' : Buyer → ℝ} {p' : Option Good → ℝ}
    (hval : ∀ i g, v' i (some g) = v i g)
    (heq : IsEqualIncomeEquilibrium v x u p)
    (heq' : IsEqualIncomeEquilibrium v' x' u' p') :
    ∀ i : Buyer, u i ≤ u' i :=
  util_le_of_injective_embedding Option.some (Option.some_injective Good) hval heq heq'

/-- Adding one good via `Option Good` weakly decreases every old good's equilibrium price. -/
theorem price_le_add_good
    {v x : Buyer → Good → ℝ} {u : Buyer → ℝ} {p : Good → ℝ}
    {v' x' : Buyer → Option Good → ℝ} {u' : Buyer → ℝ} {p' : Option Good → ℝ}
    (hv : ∀ i g, 0 ≤ v i g)
    (hval : ∀ i g, v' i (some g) = v i g)
    (heq : IsEqualIncomeEquilibrium v x u p)
    (heq' : IsEqualIncomeEquilibrium v' x' u' p') :
    ∀ g : Good, p' (some g) ≤ p g :=
  price_le_of_injective_embedding Option.some (Option.some_injective Good) hv hval heq heq'

omit [Fintype Good'] in
/-- Potential increase on adding one good (`Option Good`, Section B.2, lines 1495–1496):
because buyer `i₀` could keep her old bundle and take the entire new good `none`,
`∑ i, log (u' i) ≥ (∑ i, log (u i)) + log (1 + v' i₀ none / u i₀)`. -/
theorem sum_log_util_add_good_ge
    {v x : Buyer → Good → ℝ} {u : Buyer → ℝ} {p : Good → ℝ}
    {v' x' : Buyer → Option Good → ℝ} {u' : Buyer → ℝ} {p' : Option Good → ℝ}
    (hval : ∀ i g, v' i (some g) = v i g)
    (heq : IsEqualIncomeEquilibrium v x u p)
    (heq' : IsEqualIncomeEquilibrium v' x' u' p')
    (i₀ : Buyer) (hv_none : 0 ≤ v' i₀ none) :
    (∑ i : Buyer, Real.log (u i)) + Real.log (1 + v' i₀ none / u i₀) ≤
      ∑ i : Buyer, Real.log (u' i) := by
  classical
  let x_cand : Buyer → Option Good → ℝ := fun i g' =>
    match g' with
    | none => if i = i₀ then 1 else 0
    | some g => x i g
  have hx_cand : IsFeasibleDivisibleAlloc x_cand := by
    refine ⟨fun i g' => ?_, fun g' => ?_⟩
    · cases g' with
      | none => dsimp [x_cand]; split_ifs <;> norm_num
      | some g => exact heq.alloc_nonneg i g
    · cases g' with
      | none =>
          dsimp [x_cand]
          rw [Finset.sum_ite_eq' Finset.univ i₀]
          simp
      | some g => exact heq.alloc_sum_le_one g
  let w_cand : Buyer → ℝ := fun i => ∑ g' : Option Good, v' i g' * x_cand i g'
  have hw_eq : ∀ i : Buyer, w_cand i = u i + if i = i₀ then v' i₀ none else 0 := by
    intro i
    dsimp [w_cand]
    rw [Fintype.sum_option]
    have hold : (∑ g : Good, v' i (some g) * x_cand i (some g)) = u i := by
      rw [heq.util_eq i]
      refine Finset.sum_congr rfl fun g _ => by dsimp [x_cand]; rw [hval i g]
    rw [hold]
    dsimp [x_cand]
    by_cases hi : i = i₀
    · subst hi; simp [add_comm]
    · simp [hi]
  have hw_pos : ∀ i : Buyer, 0 < w_cand i := by
    intro i
    rw [hw_eq i]
    split_ifs
    · linarith [heq.util_pos i]
    · linarith [heq.util_pos i]
  have hle := (heq'.sum_log_util_le_and_eq_iff hx_cand (fun _ => rfl) hw_pos).1
  have hdiff : (∑ i : Buyer, Real.log (w_cand i)) =
      (∑ i : Buyer, Real.log (u i)) + Real.log (1 + v' i₀ none / u i₀) := by
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i₀),
        ← Finset.sum_erase_add Finset.univ (fun i => Real.log (u i)) (Finset.mem_univ i₀)]
    have her : (∑ i ∈ Finset.univ.erase i₀, Real.log (w_cand i)) =
        ∑ i ∈ Finset.univ.erase i₀, Real.log (u i) := by
      refine Finset.sum_congr rfl fun i hi => ?_
      have hne : i ≠ i₀ := (Finset.mem_erase.mp hi).1
      rw [hw_eq i]
      simp [hne]
    have hw_i₀ : w_cand i₀ = u i₀ + v' i₀ none := by
      rw [hw_eq i₀]; simp
    rw [her, hw_i₀]
    have hpos_sum : 0 < u i₀ + v' i₀ none := by linarith [heq.util_pos i₀]
    have hdiv : 1 + v' i₀ none / u i₀ = (u i₀ + v' i₀ none) / u i₀ := by
      rw [add_div, div_self (heq.util_ne_zero i₀)]
    rw [hdiv, Real.log_div hpos_sum.ne' (heq.util_ne_zero i₀)]
    ring
  linarith

omit [Fintype Good] [Fintype Good'] in
/-- Initial pure private-goods equilibrium (Section B.2, lines 1487–1488):
when the goods are indexed by `Buyer` and good `i` is worth `v i i > 0` to buyer `i` and `0` to
all other buyers, giving each buyer her own private good at unit prices `p = 1` is an equal-income
equilibrium with utilities `u i = v i i`. -/
theorem pure_private_equalIncomeEquilibrium [DecidableEq Buyer]
    {v : Buyer → Buyer → ℝ}
    (hpos : ∀ i : Buyer, 0 < v i i)
    (hzero : ∀ i j : Buyer, j ≠ i → v j i = 0) :
    IsEqualIncomeEquilibrium v
      (fun i g => if g = i then 1 else 0)
      (fun i => v i i)
      (fun _ => 1) where
  alloc_nonneg := fun _ _ => by split_ifs <;> norm_num
  alloc_sum_le_one := fun g => by simp
  util_eq := fun i => by simp
  util_pos := hpos
  price_nonneg := fun _ => zero_le_one
  ratio_le_price := fun i g => by
    by_cases h : i = g
    · subst h; rw [div_self (hpos i).ne']
    · rw [hzero g i h, zero_div]; exact zero_le_one
  exists_attainer := fun g _ => ⟨g, div_self (hpos g).ne'⟩
  buyer_spends_one := fun i => by simp
  exhausted_of_price_pos := fun g _ => by simp
  attains_of_alloc_pos := fun i g _ hx => by
    by_cases h : g = i
    · subst h; exact div_self (hpos g).ne'
    · simp [h] at hx

end AddingGoods

/-! ### Alternating Paths, Cycles, Cycle Elimination, and Forest Rounding (Lemma I.3) -/

section BipartiteGraphs

/-- Rotate a list left by one step (`x :: xs ↦ xs ++ [x]`). -/
def rotList {α : Type*} : List α → List α
  | [] => []
  | x :: xs => xs ++ [x]

private lemma rotList_length {α : Type*} (l : List α) : (rotList l).length = l.length := by
  cases l <;> simp [rotList]

private lemma rotList_filter_length {α : Type*} (l : List α) (p : α → Bool) :
    ((rotList l).filter p).length = (l.filter p).length := by
  cases l with
  | nil => rfl
  | cons x xs =>
      simp only [rotList, List.filter_append, List.filter_cons, List.length_append]
      split_ifs <;> simp

private lemma getElem_rotList_ne_self {α : Type*} {l : List α}
    (hl : 2 ≤ l.length) (hnodup : l.Nodup) (k : ℕ) (hk : k < l.length) :
    (rotList l)[k]'(by rw [rotList_length]; exact hk) ≠ l[k] := by
  cases l with
  | nil => simp at hl
  | cons x ys =>
      have hys_len : 1 ≤ ys.length := by simp at hl; omega
      have hk_app : k < (ys ++ [x]).length := by simp; simp at hk; omega
      show (ys ++ [x])[k]'hk_app ≠ (x :: ys)[k]'hk
      by_cases hlt : k < ys.length
      · rw [List.getElem_append_left hlt]
        have heq_next : ys[k] = (x :: ys)[k + 1]'(by simp; omega) := rfl
        rw [heq_next]
        intro h_eq
        have hinj := (List.Nodup.getElem_inj_iff hnodup).mp h_eq
        omega
      · have hk_eq : k = ys.length := by simp at hk; omega
        have hge : ys.length ≤ k := by omega
        rw [List.getElem_append_right hge]
        have hsub : k - ys.length = 0 := by omega
        have hx_eq : ([x] : List α)[k - ys.length]'(by simp; omega) =
            (x :: ys)[0]'(by simp) := by
          simp [hsub]
        rw [hx_eq]
        intro h_eq
        have hinj := (List.Nodup.getElem_inj_iff hnodup).mp h_eq
        omega

private lemma zip_eq_length_props {α β : Type*} {l₁ : List α} {l₂ : List β}
    (h : l₁.length = l₂.length) :
    (l₁.zip l₂).length = l₁.length ∧
      (l₁.zip l₂).map Prod.fst = l₁ ∧
      (l₁.zip l₂).map Prod.snd = l₂ := by
  induction l₁ generalizing l₂ with
  | nil =>
      cases l₂ with
      | nil => simp
      | cons _ _ => simp at h
  | cons a as ih =>
      cases l₂ with
      | nil => simp at h
      | cons b bs =>
          simp only [List.length_cons, Nat.add_right_cancel_iff] at h
          obtain ⟨h1, h2, h3⟩ := ih h
          exact ⟨by simp [h1], by simp [h2], by simp [h3]⟩

/-- A simple alternating cycle in a bipartite relation `E : Buyer → Good → Prop`,
represented by its forward edges `c = [(b_0, g_0), ..., (b_{L-1}, g_{L-1})]` (`L ≥ 2`),
whose backward edges are `((rotList [b_0, ..., b_{L-1}]).zip [g_0, ..., g_{L-1}])`. -/
structure IsAltCycle {Buyer Good : Type*} (E : Buyer → Good → Prop)
    (c : List (Buyer × Good)) : Prop where
  two_le_length : 2 ≤ c.length
  nodup_buyers : (c.map Prod.fst).Nodup
  nodup_goods : (c.map Prod.snd).Nodup
  pos_edges : ∀ e ∈ c, E e.1 e.2
  neg_edges : ∀ e ∈ (rotList (c.map Prod.fst)).zip (c.map Prod.snd), E e.1 e.2

private lemma IsAltCycle.disjoint_pos_neg {Buyer Good : Type*} {E : Buyer → Good → Prop}
    {c : List (Buyer × Good)} (hc : IsAltCycle E c) :
    ∀ e : Buyer × Good, e ∈ c →
      e ∈ (rotList (c.map Prod.fst)).zip (c.map Prod.snd) → False := by
  intro e hpos hneg
  have hlen_rot : (rotList (c.map Prod.fst)).length = (c.map Prod.snd).length := by
    simp [rotList_length]
  obtain ⟨hlen_neg, hfst_neg, hsnd_neg⟩ := zip_eq_length_props hlen_rot
  obtain ⟨k₁, hk₁, he₁⟩ := List.mem_iff_getElem.mp hpos
  obtain ⟨k₂, hk₂, he₂⟩ := List.mem_iff_getElem.mp hneg
  have hk₂_c : k₂ < c.length := by
    have : ((rotList (c.map Prod.fst)).zip (c.map Prod.snd)).length = c.length := by
      rw [hlen_neg, rotList_length, List.length_map]
    omega
  have hg_eq : (c.map Prod.snd)[k₁]'(by simp [hk₁]) =
      (c.map Prod.snd)[k₂]'(by simp [hk₂_c]) := by
    have h1 : (c.map Prod.snd)[k₁]'(by simp [hk₁]) = e.2 := by simp [← he₁]
    have h2 : (c.map Prod.snd)[k₂]'(by simp [hk₂_c]) = e.2 := by
      have htmp : (List.map Prod.snd ((rotList (c.map Prod.fst)).zip (c.map Prod.snd)))[k₂]'(by
          rw [List.length_map]; exact hk₂) = e.2 := by
        rw [List.getElem_map, he₂]
      simpa only [hsnd_neg] using htmp
    exact h1.trans h2.symm
  have hk_eq : k₁ = k₂ := (List.Nodup.getElem_inj_iff hc.nodup_goods).mp hg_eq
  subst hk_eq
  have hb₁ : (c.map Prod.fst)[k₁]'(by simp [hk₁]) = e.1 := by simp [← he₁]
  have hb₂ : (rotList (c.map Prod.fst))[k₁]'(by simp [rotList_length, hk₁]) = e.1 := by
    have htmp : (List.map Prod.fst ((rotList (c.map Prod.fst)).zip (c.map Prod.snd)))[k₁]'(by
        rw [List.length_map]; exact hk₂) = e.1 := by
      rw [List.getElem_map, he₂]
    simpa only [hfst_neg] using htmp
  have hlen_b : 2 ≤ (c.map Prod.fst).length := by simp [hc.two_le_length]
  exact getElem_rotList_ne_self hlen_b hc.nodup_buyers k₁ (by simp [hk₁]) (hb₂.trans hb₁.symm)

private lemma sum_good_ite_mem {Buyer Good : Type*}
    [DecidableEq Buyer] [Fintype Good] [DecidableEq Good]
    {L : List (Buyer × Good)} (hL : L.Nodup) (i : Buyer) (ε : ℝ) :
    (∑ g : Good, if (i, g) ∈ L then ε else 0) =
      (((L.map Prod.fst).filter (· == i)).length : ℝ) * ε := by
  induction L with
  | nil => simp
  | cons hd tl ih =>
      rcases List.nodup_cons.mp hL with ⟨hhd_not_mem, htl_nodup⟩
      have hpoint : ∀ g : Good,
          (if (i, g) ∈ hd :: tl then ε else 0) =
            (if i = hd.1 ∧ g = hd.2 then ε else 0) + (if (i, g) ∈ tl then ε else 0) := by
        intro g
        by_cases h1 : i = hd.1 ∧ g = hd.2
        · rcases h1 with ⟨rfl, rfl⟩
          have hnot : (hd.1, hd.2) ∉ tl := by simpa using hhd_not_mem
          simp [hnot]
        · have hne : (i, g) ≠ hd := by
            intro h_eq
            exact h1 ⟨congrArg Prod.fst h_eq, congrArg Prod.snd h_eq⟩
          simp [h1, hne]
      simp_rw [hpoint]
      rw [Finset.sum_add_distrib, ih htl_nodup]
      have hhead : (∑ g : Good, if i = hd.1 ∧ g = hd.2 then ε else 0) =
          if hd.1 == i then ε else 0 := by
        by_cases hi : i = hd.1
        · subst hi
          rw [Finset.sum_eq_single hd.2]
          · simp
          · intro g _ hg; simp [hg]
          · intro habs; exact False.elim (habs (Finset.mem_univ hd.2))
        · have hbeq : (hd.1 == i) = false := beq_false_of_ne (Ne.symm hi)
          rw [hbeq]
          simp [hi]
      rw [hhead]
      simp only [List.map_cons, List.filter_cons]
      split_ifs
      · simp only [List.length_cons]; push_cast; ring
      · ring

private lemma sum_buyer_ite_mem {Buyer Good : Type*}
    [Fintype Buyer] [DecidableEq Buyer] [DecidableEq Good]
    {L : List (Buyer × Good)} (hL : L.Nodup) (g : Good) (ε : ℝ) :
    (∑ i : Buyer, if (i, g) ∈ L then ε else 0) =
      (((L.map Prod.snd).filter (· == g)).length : ℝ) * ε := by
  induction L with
  | nil => simp
  | cons hd tl ih =>
      rcases List.nodup_cons.mp hL with ⟨hhd_not_mem, htl_nodup⟩
      have hpoint : ∀ i : Buyer,
          (if (i, g) ∈ hd :: tl then ε else 0) =
            (if i = hd.1 ∧ g = hd.2 then ε else 0) + (if (i, g) ∈ tl then ε else 0) := by
        intro i
        by_cases h1 : i = hd.1 ∧ g = hd.2
        · rcases h1 with ⟨rfl, rfl⟩
          have hnot : (hd.1, hd.2) ∉ tl := by simpa using hhd_not_mem
          simp [hnot]
        · have hne : (i, g) ≠ hd := by
            intro h_eq
            exact h1 ⟨congrArg Prod.fst h_eq, congrArg Prod.snd h_eq⟩
          simp [h1, hne]
      simp_rw [hpoint]
      rw [Finset.sum_add_distrib, ih htl_nodup]
      have hhead : (∑ i : Buyer, if i = hd.1 ∧ g = hd.2 then ε else 0) =
          if hd.2 == g then ε else 0 := by
        by_cases hg : g = hd.2
        · subst hg
          rw [Finset.sum_eq_single hd.1]
          · simp
          · intro i _ hi; simp [hi]
          · intro habs; exact False.elim (habs (Finset.mem_univ hd.1))
        · have hbeq : (hd.2 == g) = false := beq_false_of_ne (Ne.symm hg)
          rw [hbeq]
          simp [hg]
      rw [hhead]
      simp only [List.map_cons, List.filter_cons]
      split_ifs
      · simp only [List.length_cons]; push_cast; ring
      · ring

/-- Alternating walk validity from starting buyer `u` along `(good, next_buyer)` steps. -/
def ValidSteps {Buyer Good : Type*} (E : Buyer → Good → Prop) :
    Buyer → List (Good × Buyer) → Prop
  | _, [] => True
  | u, (g, b) :: rest => E u g ∧ E b g ∧ ValidSteps E b rest

/-- Sequence of buyers visited along `steps` starting from `u`. -/
def pathBuyers {Buyer Good : Type*} (u : Buyer) (steps : List (Good × Buyer)) : List Buyer :=
  u :: steps.map Prod.snd

/-- Sequence of goods traversed along `steps`. -/
def pathGoods {Buyer Good : Type*} (steps : List (Good × Buyer)) : List Good :=
  steps.map Prod.fst

/-- A simple alternating path in `(B_set, G_set)` from buyer `u` to buyer `v`. -/
structure IsAltPath {Buyer Good : Type*} (E : Buyer → Good → Prop)
    (B_set : Finset Buyer) (G_set : Finset Good)
    (u : Buyer) (steps : List (Good × Buyer)) (v : Buyer) : Prop where
  valid : ValidSteps E u steps
  nodup_buyers : (pathBuyers u steps).Nodup
  nodup_goods : (pathGoods steps).Nodup
  buyers_mem : ∀ b ∈ pathBuyers u steps, b ∈ B_set
  goods_mem : ∀ g ∈ pathGoods steps, g ∈ G_set
  last_eq : (pathBuyers u steps).getLast (by simp [pathBuyers]) = v

private lemma IsAltPath.mono {Buyer Good : Type*} {E : Buyer → Good → Prop}
    {B₁ B₂ : Finset Buyer} {G₁ G₂ : Finset Good} {u v : Buyer} {steps : List (Good × Buyer)}
    (hp : IsAltPath E B₁ G₁ u steps v) (hB : B₁ ⊆ B₂) (hG : G₁ ⊆ G₂) :
    IsAltPath E B₂ G₂ u steps v where
  valid := hp.valid
  nodup_buyers := hp.nodup_buyers
  nodup_goods := hp.nodup_goods
  buyers_mem := fun b hb => hB (hp.buyers_mem b hb)
  goods_mem := fun g hg => hG (hp.goods_mem g hg)
  last_eq := hp.last_eq

private lemma IsAltPath.cons {Buyer Good : Type*} {E : Buyer → Good → Prop}
    {B₁ B₂ : Finset Buyer} {G₁ G₂ : Finset Good} {r u v : Buyer} {g : Good}
    {steps : List (Good × Buyer)}
    (hp : IsAltPath E B₁ G₁ u steps v) (hB : B₁ ⊆ B₂) (hG : G₁ ⊆ G₂)
    (hr_mem : r ∈ B₂) (hr_not : r ∉ B₁) (hg_mem : g ∈ G₂) (hg_not : g ∉ G₁)
    (hrg : E r g) (hug : E u g) :
    IsAltPath E B₂ G₂ r ((g, u) :: steps) v where
  valid := ⟨hrg, hug, hp.valid⟩
  nodup_buyers := by
    simp only [pathBuyers, List.map_cons]
    refine List.nodup_cons.mpr ⟨?_, hp.nodup_buyers⟩
    intro hmem
    exact hr_not (hp.buyers_mem r hmem)
  nodup_goods := by
    simp only [pathGoods, List.map_cons]
    refine List.nodup_cons.mpr ⟨?_, hp.nodup_goods⟩
    intro hmem
    exact hg_not (hp.goods_mem g hmem)
  buyers_mem := by
    intro b hb
    change b ∈ r :: pathBuyers u steps at hb
    rcases List.mem_cons.mp hb with rfl | hb'
    · exact hr_mem
    · exact hB (hp.buyers_mem b hb')
  goods_mem := by
    intro g' hg'
    simp only [pathGoods, List.map_cons, List.mem_cons] at hg'
    rcases hg' with rfl | hg''
    · exact hg_mem
    · exact hG (hp.goods_mem g' hg'')
  last_eq := by
    have : pathBuyers r ((g, u) :: steps) = r :: pathBuyers u steps := rfl
    simp_rw [this]
    rw [List.getLast_cons (by simp [pathBuyers])]
    exact hp.last_eq

private lemma validSteps_append_singleton {Buyer Good : Type*} {E : Buyer → Good → Prop}
    (u r : Buyer) (g : Good) (steps : List (Good × Buyer))
    (hvalid : ValidSteps E u steps)
    (hlast : E ((pathBuyers u steps).getLast (by simp [pathBuyers])) g)
    (hrg : E r g) :
    ValidSteps E u (steps ++ [(g, r)]) := by
  induction steps generalizing u with
  | nil =>
      simp only [pathBuyers, List.map_nil, List.getLast_singleton] at hlast
      exact ⟨hlast, hrg, trivial⟩
  | cons hd tl ih =>
      rcases hd with ⟨g₀, b₁⟩
      rcases hvalid with ⟨hug₀, hb₁g₀, htl⟩
      refine ⟨hug₀, hb₁g₀, ih b₁ htl ?_⟩
      have : (pathBuyers u ((g₀, b₁) :: tl)).getLast (by simp [pathBuyers]) =
          (pathBuyers b₁ tl).getLast (by simp [pathBuyers]) :=
        List.getLast_cons (List.cons_ne_nil b₁ (tl.map Prod.snd))
      rwa [← this]

private lemma IsAltPath.snoc {Buyer Good : Type*} {E : Buyer → Good → Prop}
    {B₁ B₂ : Finset Buyer} {G₁ G₂ : Finset Good} {u v r : Buyer} {g : Good}
    {steps : List (Good × Buyer)}
    (hp : IsAltPath E B₁ G₁ u steps v) (hB : B₁ ⊆ B₂) (hG : G₁ ⊆ G₂)
    (hr_mem : r ∈ B₂) (hr_not : r ∉ B₁) (hg_mem : g ∈ G₂) (hg_not : g ∉ G₁)
    (hvg : E v g) (hrg : E r g) :
    IsAltPath E B₂ G₂ u (steps ++ [(g, r)]) r where
  valid := validSteps_append_singleton u r g steps hp.valid (hp.last_eq.symm ▸ hvg) hrg
  nodup_buyers := by
    have hpb : pathBuyers u (steps ++ [(g, r)]) = pathBuyers u steps ++ [r] := by
      simp [pathBuyers]
    rw [hpb, List.nodup_append]
    refine ⟨hp.nodup_buyers, List.nodup_singleton r, ?_⟩
    intro b hb₁ b' hb₂
    simp only [List.mem_singleton] at hb₂
    subst hb₂
    intro h_eq
    subst h_eq
    exact hr_not (hp.buyers_mem b hb₁)
  nodup_goods := by
    have hpg : pathGoods (steps ++ [(g, r)]) = pathGoods steps ++ [g] := by
      simp [pathGoods]
    rw [hpg, List.nodup_append]
    refine ⟨hp.nodup_goods, List.nodup_singleton g, ?_⟩
    intro g₁ hg₁ g₂ hg₂
    simp only [List.mem_singleton] at hg₂
    subst hg₂
    intro h_eq
    subst h_eq
    exact hg_not (hp.goods_mem g₁ hg₁)
  buyers_mem := by
    intro b hb
    have hpb : pathBuyers u (steps ++ [(g, r)]) = pathBuyers u steps ++ [r] := by
      simp [pathBuyers]
    rw [hpb, List.mem_append, List.mem_singleton] at hb
    rcases hb with hb' | rfl
    · exact hB (hp.buyers_mem b hb')
    · exact hr_mem
  goods_mem := by
    intro g' hg'
    have hpg : pathGoods (steps ++ [(g, r)]) = pathGoods steps ++ [g] := by
      simp [pathGoods]
    rw [hpg, List.mem_append, List.mem_singleton] at hg'
    rcases hg' with hg'' | rfl
    · exact hG (hp.goods_mem g' hg'')
    · exact hg_mem
  last_eq := by
    have hpb : pathBuyers u (steps ++ [(g, r)]) = pathBuyers u steps ++ [r] := by
      simp [pathBuyers]
    simp_rw [hpb]
    simp

private lemma pos_edges_of_validSteps {Buyer Good : Type*} {E : Buyer → Good → Prop}
    (u : Buyer) (g : Good) (steps : List (Good × Buyer))
    (hvalid : ValidSteps E u steps)
    (hlast : E ((pathBuyers u steps).getLast (by simp [pathBuyers])) g) :
    ∀ e ∈ (pathBuyers u steps).zip (pathGoods steps ++ [g]), E e.1 e.2 := by
  induction steps generalizing u with
  | nil =>
      simp only [pathBuyers, pathGoods, List.map_nil, List.nil_append, List.zip_cons_cons,
        List.zip_nil_right, List.mem_singleton, forall_eq]
      simpa [pathBuyers] using hlast
  | cons hd tl ih =>
      rcases hd with ⟨g₀, b₁⟩
      rcases hvalid with ⟨hug₀, _, htl⟩
      intro e he
      simp only [pathBuyers, pathGoods, List.map_cons, List.cons_append,
        List.zip_cons_cons, List.mem_cons] at he
      rcases he with rfl | he_tl
      · exact hug₀
      · refine ih b₁ htl ?_ e he_tl
        have : (pathBuyers u ((g₀, b₁) :: tl)).getLast (by simp [pathBuyers]) =
            (pathBuyers b₁ tl).getLast (by simp [pathBuyers]) :=
          List.getLast_cons (List.cons_ne_nil b₁ (tl.map Prod.snd))
        rwa [← this]

private lemma neg_edges_of_validSteps {Buyer Good : Type*} {E : Buyer → Good → Prop}
    (u : Buyer) (steps : List (Good × Buyer)) (hvalid : ValidSteps E u steps) :
    ∀ e ∈ (steps.map Prod.snd).zip (steps.map Prod.fst), E e.1 e.2 := by
  induction steps generalizing u with
  | nil => simp
  | cons hd tl ih =>
      rcases hd with ⟨g₀, b₁⟩
      rcases hvalid with ⟨_, hb₁g₀, htl⟩
      intro e he
      simp only [List.map_cons, List.zip_cons_cons, List.mem_cons] at he
      rcases he with rfl | he_tl
      · exact hb₁g₀
      · exact ih b₁ htl e he_tl

/-- Closing any nonempty simple alternating path from `u` to `v` with a fresh good `g`
incident to both `u` and `v` produces a simple alternating cycle. -/
private lemma exists_altCycle_of_close {Buyer Good : Type*} {E : Buyer → Good → Prop}
    (u : Buyer) (steps : List (Good × Buyer)) (g : Good)
    (hne : steps ≠ [])
    (hvalid : ValidSteps E u steps)
    (hnodupB : (pathBuyers u steps).Nodup)
    (hnodupG : (pathGoods steps).Nodup)
    (hg_not : g ∉ pathGoods steps)
    (hug : E u g)
    (hlast : E ((pathBuyers u steps).getLast (by simp [pathBuyers])) g) :
    ∃ c : List (Buyer × Good), IsAltCycle E c := by
  let c : List (Buyer × Good) := (pathBuyers u steps).zip (pathGoods steps ++ [g])
  have hlen_eq : (pathBuyers u steps).length = (pathGoods steps ++ [g]).length := by
    simp [pathBuyers, pathGoods]
  obtain ⟨hlen_c, hfst_c, hsnd_c⟩ := zip_eq_length_props hlen_eq
  refine ⟨c, ?_⟩
  refine {
    two_le_length := ?_
    nodup_buyers := ?_
    nodup_goods := ?_
    pos_edges := pos_edges_of_validSteps u g steps hvalid hlast
    neg_edges := ?_
  }
  · have hpos_steps : 1 ≤ steps.length := List.length_pos_iff.mpr hne
    dsimp only [c]
    rw [hlen_c]
    simp only [pathBuyers, List.length_cons, List.length_map]
    omega
  · rw [hfst_c]; exact hnodupB
  · rw [hsnd_c, List.nodup_append]
    refine ⟨hnodupG, List.nodup_singleton g, ?_⟩
    intro g₁ hg₁ g₂ hg₂
    simp only [List.mem_singleton] at hg₂
    subst hg₂
    intro h_eq
    subst h_eq
    exact hg_not hg₁
  · rw [hfst_c, hsnd_c]
    dsimp [pathBuyers, pathGoods, rotList]
    have hlen_map : (steps.map Prod.snd).length = (steps.map Prod.fst).length := by simp
    rw [List.zip_append hlen_map]
    intro e he
    have hzip_single : ([u] : List Buyer).zip [g] = [(u, g)] := rfl
    rw [hzip_single, List.mem_append, List.mem_singleton] at he
    rcases he with he_steps | rfl
    · exact neg_edges_of_validSteps u steps hvalid e he_steps
    · exact hug

end BipartiteGraphs

/-! ### Cycle Elimination on Fractional Spending Matrices -/

section CycleElimination

variable {Buyer Good : Type*} [Fintype Buyer] [DecidableEq Buyer] [Fintype Good] [DecidableEq Good]

/-- A valid spending matrix `w` preserving row sums `1`, column sums `p g`, nonnegativity,
and support containment inside `{ (i, g) | 0 < p g ∧ 0 < x i g }`. -/
private structure IsValidSpending
    (x : Buyer → Good → ℝ) (p : Good → ℝ) (w : Buyer → Good → ℝ) : Prop where
  nonneg : ∀ i g, 0 ≤ w i g
  row_sum : ∀ i : Buyer, ∑ g : Good, w i g = 1
  col_sum : ∀ g : Good, ∑ i : Buyer, w i g = p g
  supp_sub : ∀ i g, 0 < w i g → 0 < p g ∧ 0 < x i g

private noncomputable def spendingSupport (w : Buyer → Good → ℝ) : Finset (Buyer × Good) :=
  Finset.univ.filter fun e => 0 < w e.1 e.2

private lemma exists_validSpending_lt_card_of_cycle
    {x : Buyer → Good → ℝ} {p : Good → ℝ} {w : Buyer → Good → ℝ}
    (hw : IsValidSpending x p w)
    {c : List (Buyer × Good)} (hc : IsAltCycle (fun i g => 0 < w i g) c) :
    ∃ w' : Buyer → Good → ℝ,
      IsValidSpending x p w' ∧ (spendingSupport w').card < (spendingSupport w).card := by
  let posE : List (Buyer × Good) := c
  let negE : List (Buyer × Good) := (rotList (c.map Prod.fst)).zip (c.map Prod.snd)
  have hlen_rot : (rotList (c.map Prod.fst)).length = (c.map Prod.snd).length := by
    simp [rotList_length]
  obtain ⟨hlen_neg, hfst_neg, hsnd_neg⟩ := zip_eq_length_props hlen_rot
  have hnodup_pos : posE.Nodup := List.Nodup.of_map Prod.fst hc.nodup_buyers
  have hnodup_neg : negE.Nodup := by
    refine List.Nodup.of_map Prod.snd ?_
    rw [hsnd_neg]
    exact hc.nodup_goods
  have hneg_ne : negE ≠ [] := by
    intro hnil
    have h0 : negE.length = 0 := by simp [hnil]
    have hc_len : negE.length = c.length := by
      dsimp [negE]
      rw [hlen_neg, rotList_length, List.length_map]
    have h2 := hc.two_le_length
    omega
  have hfin_ne : negE.toFinset.Nonempty := by
    rcases List.exists_mem_of_ne_nil negE hneg_ne with ⟨e₀, he₀⟩
    exact ⟨e₀, List.mem_toFinset.mpr he₀⟩
  let ε : ℝ := negE.toFinset.inf' hfin_ne (fun e => w e.1 e.2)
  have hε_pos : 0 < ε :=
    (Finset.lt_inf'_iff hfin_ne).mpr fun e he => hc.neg_edges e (List.mem_toFinset.mp he)
  have hε_le : ∀ e ∈ negE, ε ≤ w e.1 e.2 :=
    fun e he => Finset.inf'_le (fun e' => w e'.1 e'.2) (List.mem_toFinset.mpr he)
  obtain ⟨e_min, he_min_fin, he_min_eq⟩ :=
    Finset.exists_mem_eq_inf' hfin_ne (fun e => w e.1 e.2)
  have he_min_mem : e_min ∈ negE := List.mem_toFinset.mp he_min_fin
  let w' : Buyer → Good → ℝ := fun i g =>
    w i g + (if (i, g) ∈ posE then ε else 0) - (if (i, g) ∈ negE then ε else 0)
  have hdisj := hc.disjoint_pos_neg
  have hw'_nonneg : ∀ i g, 0 ≤ w' i g := by
    intro i g
    dsimp [w']
    by_cases hp : (i, g) ∈ posE
    · have hn : (i, g) ∉ negE := fun h => hdisj (i, g) hp h
      simp only [hp, hn, ↓reduceIte, sub_zero]
      linarith [hw.nonneg i g]
    · by_cases hn : (i, g) ∈ negE
      · simp only [hp, hn, ↓reduceIte, add_zero]
        linarith [hε_le (i, g) hn]
      · simp only [hp, hn, ↓reduceIte, add_zero, sub_zero]
        exact hw.nonneg i g
  have hw'_supp_sub_w : ∀ i g, 0 < w' i g → 0 < w i g := by
    intro i g hpos'
    dsimp [w'] at hpos'
    by_cases hp : (i, g) ∈ posE
    · exact hc.pos_edges (i, g) hp
    · by_cases hn : (i, g) ∈ negE
      · exact hc.neg_edges (i, g) hn
      · simp only [hp, hn, ↓reduceIte, add_zero, sub_zero] at hpos'
        exact hpos'
  have hw'_row : ∀ i : Buyer, ∑ g : Good, w' i g = 1 := by
    intro i
    dsimp [w']
    simp_rw [sub_eq_add_neg, Finset.sum_add_distrib, Finset.sum_neg_distrib]
    rw [hw.row_sum i, sum_good_ite_mem hnodup_pos i ε, sum_good_ite_mem hnodup_neg i ε]
    have hcnt : ((posE.map Prod.fst).filter (· == i)).length =
        ((negE.map Prod.fst).filter (· == i)).length := by
      rw [hfst_neg]
      exact (rotList_filter_length (c.map Prod.fst) (· == i)).symm
    rw [hcnt]
    ring
  have hw'_col : ∀ g : Good, ∑ i : Buyer, w' i g = p g := by
    intro g
    dsimp [w']
    simp_rw [sub_eq_add_neg, Finset.sum_add_distrib, Finset.sum_neg_distrib]
    rw [hw.col_sum g, sum_buyer_ite_mem hnodup_pos g ε, sum_buyer_ite_mem hnodup_neg g ε]
    have hcnt : ((posE.map Prod.snd).filter (· == g)).length =
        ((negE.map Prod.snd).filter (· == g)).length := by
      rw [hsnd_neg]
    rw [hcnt]
    ring
  refine ⟨w', {
    nonneg := hw'_nonneg
    row_sum := hw'_row
    col_sum := hw'_col
    supp_sub := fun i g h => hw.supp_sub i g (hw'_supp_sub_w i g h)
  }, ?_⟩
  refine Finset.card_lt_card ⟨?_, ?_⟩
  · intro e he
    simp only [spendingSupport, Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
    exact hw'_supp_sub_w e.1 e.2 he
  · intro hsub
    have he_in_w : e_min ∈ spendingSupport w := by
      simp only [spendingSupport, Finset.mem_filter, Finset.mem_univ, true_and]
      exact hc.neg_edges e_min he_min_mem
    have he_in_w' : e_min ∈ spendingSupport w' := hsub he_in_w
    simp only [spendingSupport, Finset.mem_filter, Finset.mem_univ, true_and] at he_in_w'
    have he_not_pos : e_min ∉ posE := fun hp => hdisj e_min hp he_min_mem
    have hw'_emin : w' e_min.1 e_min.2 = 0 := by
      dsimp [w']
      have hp' : (e_min.1, e_min.2) ∉ posE := he_not_pos
      have hn' : (e_min.1, e_min.2) ∈ negE := he_min_mem
      simp only [hp', hn', ↓reduceIte, add_zero]
      linarith [he_min_eq]
    linarith

/-- Starting from any valid spending matrix `w₀`, repeated cycle elimination produces an
acyclic valid spending matrix `w`. -/
private lemma exists_acyclic_validSpending
    {x : Buyer → Good → ℝ} {p : Good → ℝ} (w₀ : Buyer → Good → ℝ)
    (hw₀ : IsValidSpending x p w₀) :
    ∃ w : Buyer → Good → ℝ,
      IsValidSpending x p w ∧ ∀ c, ¬ IsAltCycle (fun i g => 0 < w i g) c := by
  suffices h_ind : ∀ n : ℕ, ∀ w : Buyer → Good → ℝ,
      (spendingSupport w).card ≤ n → IsValidSpending x p w →
      ∃ w_acyc : Buyer → Good → ℝ,
        IsValidSpending x p w_acyc ∧ ∀ c, ¬ IsAltCycle (fun i g => 0 < w_acyc i g) c from
    h_ind (spendingSupport w₀).card w₀ le_rfl hw₀
  intro n
  induction n with
  | zero =>
      intro w hcard hw
      by_cases hcyc : ∃ c, IsAltCycle (fun i g => 0 < w i g) c
      · obtain ⟨c, hc⟩ := hcyc
        obtain ⟨w', _, hlt⟩ := exists_validSpending_lt_card_of_cycle hw hc
        omega
      · push Not at hcyc
        exact ⟨w, hw, hcyc⟩
  | succ m ih =>
      intro w hcard hw
      by_cases hcyc : ∃ c, IsAltCycle (fun i g => 0 < w i g) c
      · obtain ⟨c, hc⟩ := hcyc
        obtain ⟨w', hw', hlt⟩ := exists_validSpending_lt_card_of_cycle hw hc
        exact ih w' (by omega) hw'
      · push Not at hcyc
        exact ⟨w, hw, hcyc⟩

end CycleElimination

/-! ### Forest Rounding and Lemma I.3 (Assigning Whole Goods) -/

section ForestRounding

variable {Buyer Good : Type*}

/-- Greedy subset selection: if each good in `N` has price in `[0, Δ]` and
`-Δ ≤ rem ≤ (∑ g ∈ N, p g) + Δ`, there is a subset `A ⊆ N` whose price sum lies in
`[rem - Δ, rem + Δ]`. -/
private lemma exists_subset_sum_near [DecidableEq Good]
    (N : Finset Good) (p : Good → ℝ) (rem Δ : ℝ)
    (hp : ∀ g ∈ N, 0 ≤ p g ∧ p g ≤ Δ)
    (hlow : -Δ ≤ rem)
    (hhigh : rem ≤ (∑ g ∈ N, p g) + Δ) :
    ∃ A : Finset Good, A ⊆ N ∧
      rem - Δ ≤ (∑ g ∈ A, p g) ∧ (∑ g ∈ A, p g) ≤ rem + Δ := by
  induction N using Finset.induction_on with
  | empty =>
      refine ⟨∅, Finset.Subset.refl _, ?_, ?_⟩ <;> simp at hhigh ⊢ <;> linarith
  | @insert g₀ N' hg₀ ih =>
      rw [Finset.sum_insert hg₀] at hhigh
      have hp₀ := hp g₀ (Finset.mem_insert_self g₀ N')
      have hp' : ∀ g ∈ N', 0 ≤ p g ∧ p g ≤ Δ :=
        fun g hg => hp g (Finset.mem_insert_of_mem hg)
      by_cases hfit : rem ≤ (∑ g ∈ N', p g) + Δ
      · obtain ⟨A, hA_sub, hA_low, hA_high⟩ := ih hp' hfit
        exact ⟨A, hA_sub.trans (Finset.subset_insert g₀ N'), hA_low, hA_high⟩
      · refine ⟨insert g₀ N', Finset.Subset.refl _, ?_, ?_⟩
        · rw [Finset.sum_insert hg₀]; linarith
        · rw [Finset.sum_insert hg₀]; linarith

/-- Top-down forest rounding on `(B_rem, G_rem)` where every remaining good has degree `≥ 2`
inside `B_rem` and the frontier `T ⊆ B_rem` of already-shifted buyers contains at most one
buyer per connected component. -/
private lemma forest_round [Fintype Buyer] [DecidableEq Buyer] [Nonempty Buyer] [DecidableEq Good]
    {w : Buyer → Good → ℝ} {p : Good → ℝ} {Δ : ℝ}
    (hΔ : 0 ≤ Δ)
    (hw_nn : ∀ i g, 0 ≤ w i g)
    (hAcyclic : ∀ c, ¬ IsAltCycle (fun i g => 0 < w i g) c) :
    ∀ (n : ℕ) (B_rem : Finset Buyer) (G_rem : Finset Good)
      (T : Finset Buyer) (rem : Buyer → ℝ),
      B_rem.card = n →
      (∀ g ∈ G_rem, 0 ≤ p g ∧ p g ≤ Δ ∧ ∀ i : Buyer, w i g ≤ p g) →
      (∀ g ∈ G_rem, 2 ≤ (Finset.univ.filter (fun i : Buyer => 0 < w i g)).card) →
      (∀ g ∈ G_rem, ∀ i : Buyer, 0 < w i g → i ∈ B_rem) →
      T ⊆ B_rem →
      (∀ i ∈ B_rem, i ∉ T → rem i = ∑ g ∈ G_rem, w i g) →
      (∀ i ∈ T, -Δ ≤ rem i ∧ rem i ≤ (∑ g ∈ G_rem, w i g) + Δ) →
      (∀ u ∈ T, ∀ v ∈ T, u ≠ v → ∀ steps,
        ¬ IsAltPath (fun i g => 0 < w i g) B_rem G_rem u steps v) →
      ∃ owner : Good → Buyer,
        (∀ g ∈ G_rem, 0 < w (owner g) g) ∧
        (∀ i ∈ B_rem,
          rem i - Δ ≤ (∑ g ∈ G_rem with owner g = i, p g) ∧
          (∑ g ∈ G_rem with owner g = i, p g) ≤ rem i + Δ) := by
  let E : Buyer → Good → Prop := fun i g => 0 < w i g
  intro n
  induction n with
  | zero =>
      intro B_rem G_rem T rem hcard _ hG_deg hG_supp _ _ _ _
      have hB_empty : B_rem = ∅ := Finset.card_eq_zero.mp hcard
      subst hB_empty
      have hG_empty : G_rem = ∅ := by
        refine Finset.eq_empty_iff_forall_notMem.mpr fun g hg => ?_
        have hpos_card : 0 < (Finset.univ.filter (fun i : Buyer => 0 < w i g)).card :=
          lt_of_lt_of_le (by decide : 0 < 2) (hG_deg g hg)
        obtain ⟨i, hi⟩ := Finset.card_pos.mp hpos_card
        have hi_mem := hG_supp g hg i (Finset.mem_filter.mp hi).2
        simp at hi_mem
      subst hG_empty
      obtain ⟨i₀⟩ := ‹Nonempty Buyer›
      exact ⟨fun _ => i₀, by simp, by simp⟩
  | succ m ih =>
      intro B_rem G_rem T rem hcard hG_price hG_deg hG_supp hT_sub hUntouched hTouched hFrontier
      have hB_ne : B_rem.Nonempty := Finset.card_pos.mp (by omega)
      -- Pick a frontier buyer `r ∈ T` if `T` is nonempty, otherwise any `r ∈ B_rem`.
      let r : Buyer := if hT_ne : T.Nonempty then hT_ne.choose else hB_ne.choose
      have hr_mem_B : r ∈ B_rem := by
        dsimp [r]
        split_ifs with hT_ne
        · exact hT_sub hT_ne.choose_spec
        · exact hB_ne.choose_spec
      have hr_bounds : -Δ ≤ rem r ∧ rem r ≤ (∑ g ∈ G_rem, w r g) + Δ := by
        by_cases hrT : r ∈ T
        · exact hTouched r hrT
        · rw [hUntouched r hr_mem_B hrT]
          have hsum_nn : 0 ≤ ∑ g ∈ G_rem, w r g :=
            Finset.sum_nonneg fun g _ => hw_nn r g
          exact ⟨by linarith, by linarith⟩
      -- Partition `G_rem` into `N` (goods incident to `r`) and `G_rem' = G_rem \ N`.
      let N : Finset Good := G_rem.filter fun g => 0 < w r g
      let G_rem' : Finset Good := G_rem.filter fun g => ¬ (0 < w r g)
      have hN_sub : N ⊆ G_rem := Finset.filter_subset _ _
      have hG'_sub : G_rem' ⊆ G_rem := Finset.filter_subset _ _
      have hdisj_NG : Disjoint N G_rem' :=
        Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1
      have hunion_NG : N ∪ G_rem' = G_rem :=
        Finset.filter_union_filter_not_eq _ G_rem
      have hsum_r_eq : (∑ g ∈ G_rem, w r g) = ∑ g ∈ N, w r g := by
        rw [← hunion_NG, Finset.sum_union hdisj_NG]
        have hzero : (∑ g ∈ G_rem', w r g) = 0 := by
          refine Finset.sum_eq_zero fun g hg => ?_
          have hnot : ¬ (0 < w r g) := (Finset.mem_filter.mp hg).2
          exact le_antisymm (not_lt.mp hnot) (hw_nn r g)
        linarith
      -- Greedily choose `A ⊆ N` to give to `r`.
      have hrem_r_le_p : rem r ≤ (∑ g ∈ N, p g) + Δ := by
        have hle_p : ∑ g ∈ N, w r g ≤ ∑ g ∈ N, p g :=
          Finset.sum_le_sum fun g hg => (hG_price g (hN_sub hg)).2.2 r
        linarith [hr_bounds.2]
      obtain ⟨A, hA_sub, hA_low, hA_high⟩ := exists_subset_sum_near N p (rem r) Δ
        (fun g hg => ⟨(hG_price g (hN_sub hg)).1, (hG_price g (hN_sub hg)).2.1⟩)
        hr_bounds.1 hrem_r_le_p
      -- Every good `g ∈ N` has at least one neighbor in `B_rem.erase r`.
      let B_rem' : Finset Buyer := B_rem.erase r
      have hex_child : ∀ g ∈ N, ∃ c ∈ B_rem', 0 < w c g := by
        intro g hg
        let S_g := Finset.univ.filter fun i : Buyer => 0 < w i g
        have h2 : 2 ≤ S_g.card := hG_deg g (hN_sub hg)
        have h1 : 1 ≤ (S_g.erase r).card := by
          have := Finset.pred_card_le_card_erase (s := S_g) (a := r)
          omega
        obtain ⟨c, hc⟩ := Finset.card_pos.mp (lt_of_lt_of_le Nat.zero_lt_one h1)
        rcases Finset.mem_erase.mp hc with ⟨hc_ne_r, hc_Sg⟩
        have hc_pos : 0 < w c g := (Finset.mem_filter.mp hc_Sg).2
        have hc_B : c ∈ B_rem := hG_supp g (hN_sub hg) c hc_pos
        exact ⟨c, Finset.mem_erase.mpr ⟨hc_ne_r, hc_B⟩, hc_pos⟩
      let owner_N : Good → Buyer := fun g =>
        if g ∈ A then r
        else if hg : g ∈ N then (hex_child g hg).choose
        else r
      have howner_N_pos : ∀ g ∈ N, 0 < w (owner_N g) g := by
        intro g hg
        dsimp [owner_N]
        by_cases hA : g ∈ A
        · simp only [hA, ↓reduceIte]
          exact (Finset.mem_filter.mp hg).2
        · simp only [hA, ↓reduceIte, hg, ↓reduceDIte]
          exact (hex_child g hg).choose_spec.2
      have howner_N_eq_r_iff : ∀ g ∈ N, owner_N g = r ↔ g ∈ A := by
        intro g hg
        constructor
        · intro heq_r
          by_contra hnotA
          have hchild_mem : (hex_child g hg).choose ∈ B_rem' :=
            (hex_child g hg).choose_spec.1
          have hchild_ne : (hex_child g hg).choose ≠ r :=
            (Finset.mem_erase.mp hchild_mem).1
          have : owner_N g = (hex_child g hg).choose := by
            simp [owner_N, hnotA, hg]
          exact hchild_ne (this.symm.trans heq_r)
        · intro hA
          simp [owner_N, hA]
      have hfilter_N_r : (N.filter fun g => owner_N g = r) = A := by
        ext g
        simp only [Finset.mem_filter]
        constructor
        · rintro ⟨hgN, hr_eq⟩
          exact (howner_N_eq_r_iff g hgN).mp hr_eq
        · intro hgA
          exact ⟨hA_sub hgA, (howner_N_eq_r_iff g (hA_sub hgA)).mpr hgA⟩
      -- Set up the reduced forest instance `(B_rem', G_rem', T', rem')`.
      let C : Finset Buyer := B_rem'.filter fun c => ∃ g ∈ N, 0 < w c g
      let T' : Finset Buyer := (T.erase r) ∪ C
      let rem' : Buyer → ℝ := fun i =>
        rem i - ∑ g ∈ N with owner_N g = i, p g
      -- Check 1: No buyer `c ∈ C` belonged to `T`.
      have hC_disj_T : ∀ c ∈ C, c ∉ T := by
        intro c hc hcT
        have hT_ne : T.Nonempty := ⟨c, hcT⟩
        have hr_in_T : r ∈ T := by
          dsimp [r]; simp only [hT_ne, ↓reduceDIte]; exact hT_ne.choose_spec
        rcases Finset.mem_filter.mp hc with ⟨hc_B', g, hgN, hcg_pos⟩
        have hc_ne_r : c ≠ r := (Finset.mem_erase.mp hc_B').1
        have hrg_pos : 0 < w r g := (Finset.mem_filter.mp hgN).2
        have hpath : IsAltPath E B_rem G_rem r [(g, c)] c := {
          valid := ⟨hrg_pos, hcg_pos, trivial⟩
          nodup_buyers := by
            simp [pathBuyers, hc_ne_r.symm]
          nodup_goods := by simp [pathGoods]
          buyers_mem := by
            intro b hb
            simp only [pathBuyers, List.map_cons, List.map_nil, List.mem_cons,
              List.not_mem_nil, or_false] at hb
            rcases hb with rfl | rfl
            · exact hr_mem_B
            · exact Finset.erase_subset r B_rem hc_B'
          goods_mem := by
            intro g' hg'
            simp only [pathGoods, List.map_cons, List.map_nil, List.mem_singleton] at hg'
            subst hg'
            exact hN_sub hgN
          last_eq := by simp [pathBuyers]
        }
        exact hFrontier r hr_in_T c hcT hc_ne_r.symm [(g, c)] hpath
      -- Check 2: Each `c ∈ C` is incident to a unique good in `N`.
      have hC_unique_good : ∀ c ∈ C, ∀ g₁ ∈ N, ∀ g₂ ∈ N,
          0 < w c g₁ → 0 < w c g₂ → g₁ = g₂ := by
        intro c hc g₁ hg₁ g₂ hg₂ hcg₁ hcg₂
        by_contra hne_g
        have hc_ne_r : c ≠ r := (Finset.mem_erase.mp (Finset.mem_filter.mp hc).1).1
        have hrg₁ : 0 < w r g₁ := (Finset.mem_filter.mp hg₁).2
        have hrg₂ : 0 < w r g₂ := (Finset.mem_filter.mp hg₂).2
        obtain ⟨cyc, hcyc⟩ := exists_altCycle_of_close (E := E) r [(g₂, c)] g₁
          (List.cons_ne_nil _ _)
          ⟨hrg₂, hcg₂, trivial⟩
          (by simp [pathBuyers, hc_ne_r.symm])
          (by simp [pathGoods])
          (by simp [pathGoods, hne_g])
          hrg₁
          (by simpa [pathBuyers] using hcg₁)
        exact hAcyclic cyc hcyc
      -- Verify all inductive hypotheses on `(B_rem', G_rem', T', rem')`.
      have hcard' : B_rem'.card = m := by
        dsimp [B_rem']
        have := Finset.card_erase_of_mem hr_mem_B
        omega
      have hG'_price : ∀ g ∈ G_rem', 0 ≤ p g ∧ p g ≤ Δ ∧ ∀ i : Buyer, w i g ≤ p g :=
        fun g hg => hG_price g (hG'_sub hg)
      have hG'_deg : ∀ g ∈ G_rem', 2 ≤ (Finset.univ.filter (fun i : Buyer => 0 < w i g)).card :=
        fun g hg => hG_deg g (hG'_sub hg)
      have hG'_supp : ∀ g ∈ G_rem', ∀ i : Buyer, 0 < w i g → i ∈ B_rem' := by
        intro g hg i hwi
        have hi_B : i ∈ B_rem := hG_supp g (hG'_sub hg) i hwi
        have hi_ne_r : i ≠ r := by
          intro h_eq
          subst h_eq
          exact (Finset.mem_filter.mp hg).2 hwi
        exact Finset.mem_erase.mpr ⟨hi_ne_r, hi_B⟩
      have hT'_sub : T' ⊆ B_rem' := by
        refine Finset.union_subset ?_ (Finset.filter_subset _ _)
        intro i hi
        rcases Finset.mem_erase.mp hi with ⟨hi_ne, hiT⟩
        exact Finset.mem_erase.mpr ⟨hi_ne, hT_sub hiT⟩
      have hoff_C_unchanged : ∀ i ∈ B_rem', i ∉ C →
          (∑ g ∈ N with owner_N g = i, p g) = 0 ∧
          (∑ g ∈ G_rem, w i g) = ∑ g ∈ G_rem', w i g := by
        intro i hiB' hinC
        have hno_edge : ∀ g ∈ N, ¬ (0 < w i g) := by
          intro g hgN hpos
          exact hinC (Finset.mem_filter.mpr ⟨hiB', g, hgN, hpos⟩)
        have hno_own : (∑ g ∈ N with owner_N g = i, p g) = 0 := by
          refine Finset.sum_eq_zero fun g hg => ?_
          rcases Finset.mem_filter.mp hg with ⟨hgN, hown_eq⟩
          have hpos := howner_N_pos g hgN
          rw [hown_eq] at hpos
          exact False.elim (hno_edge g hgN hpos)
        have hsum_w : (∑ g ∈ G_rem, w i g) = ∑ g ∈ G_rem', w i g := by
          rw [← hunion_NG, Finset.sum_union hdisj_NG]
          have h0 : (∑ g ∈ N, w i g) = 0 := by
            refine Finset.sum_eq_zero fun g hgN => ?_
            exact le_antisymm (not_lt.mp (hno_edge g hgN)) (hw_nn i g)
          linarith
        exact ⟨hno_own, hsum_w⟩
      have hUntouched' : ∀ i ∈ B_rem', i ∉ T' → rem' i = ∑ g ∈ G_rem', w i g := by
        intro i hiB' hinT'
        have hinC : i ∉ C := fun h => hinT' (Finset.mem_union_right _ h)
        have hinT : i ∉ T := by
          intro hiT
          have hi_ne_r : i ≠ r := (Finset.mem_erase.mp hiB').1
          exact hinT' (Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hi_ne_r, hiT⟩))
        obtain ⟨hno_own, hsum_w⟩ := hoff_C_unchanged i hiB' hinC
        dsimp [rem']
        rw [hno_own, sub_zero, hUntouched i (Finset.erase_subset r B_rem hiB') hinT, hsum_w]
      have hTouched' : ∀ i ∈ T', -Δ ≤ rem' i ∧ rem' i ≤ (∑ g ∈ G_rem', w i g) + Δ := by
        intro i hiT'
        rcases Finset.mem_union.mp hiT' with hiTer | hiC
        · have hiB' : i ∈ B_rem' := hT'_sub hiT'
          have hiT : i ∈ T := Finset.erase_subset r T hiTer
          have hinC : i ∉ C := fun hC => hC_disj_T i hC hiT
          obtain ⟨hno_own, hsum_w⟩ := hoff_C_unchanged i hiB' hinC
          dsimp [rem']
          rw [hno_own, sub_zero, ← hsum_w]
          exact hTouched i hiT
        · have hi_not_T : i ∉ T := hC_disj_T i hiC
          rcases Finset.mem_filter.mp hiC with ⟨hiB', g₀, hg₀N, hwig₀_pos⟩
          have hrem_i : rem i = (∑ g ∈ N, w i g) + ∑ g ∈ G_rem', w i g := by
            rw [hUntouched i (Finset.erase_subset r B_rem hiB') hi_not_T,
                ← hunion_NG, Finset.sum_union hdisj_NG]
          have hsum_N_i : (∑ g ∈ N, w i g) = w i g₀ := by
            rw [Finset.sum_eq_single g₀]
            · intro g hgN hne
              by_contra hne0
              have hpos : 0 < w i g := lt_of_le_of_ne (hw_nn i g) (Ne.symm hne0)
              exact hne (hC_unique_good i hiC g hgN g₀ hg₀N hpos hwig₀_pos)
            · intro habs; exact False.elim (habs hg₀N)
          have hown_N_i : (∑ g ∈ N with owner_N g = i, p g) =
              if owner_N g₀ = i then p g₀ else 0 := by
            rw [Finset.sum_filter, Finset.sum_eq_single g₀]
            · intro g hgN hne
              split_ifs with hown_eq
              · have hpos := howner_N_pos g hgN
                rw [hown_eq] at hpos
                exact False.elim (hne (hC_unique_good i hiC g hgN g₀ hg₀N hpos hwig₀_pos))
              · rfl
            · intro habs; exact False.elim (habs hg₀N)
          have hg₀_pr := hG_price g₀ (hN_sub hg₀N)
          have hsum_G'_nn : 0 ≤ ∑ g ∈ G_rem', w i g :=
            Finset.sum_nonneg fun g _ => hw_nn i g
          dsimp [rem']
          rw [hrem_i, hsum_N_i, hown_N_i]
          split_ifs
          · exact ⟨by linarith [hg₀_pr.2.1], by linarith [hg₀_pr.1, hg₀_pr.2.2 i]⟩
          · exact ⟨by linarith, by linarith [hg₀_pr.2.1, hg₀_pr.2.2 i]⟩
      have hFrontier' : ∀ u ∈ T', ∀ v ∈ T', u ≠ v → ∀ steps,
          ¬ IsAltPath E B_rem' G_rem' u steps v := by
        intro u hu v hv huv steps hp
        have hB_sub : B_rem' ⊆ B_rem := Finset.erase_subset r B_rem
        have hr_not_B' : r ∉ B_rem' := by simp [B_rem']
        have hN_disj_G' : ∀ g ∈ N, g ∉ G_rem' :=
          fun g hgN hg' => (Finset.mem_filter.mp hg').2 (Finset.mem_filter.mp hgN).2
        rcases Finset.mem_union.mp hu with huT | huC <;>
          rcases Finset.mem_union.mp hv with hvT | hvC
        · -- Case 4a: Both `u, v ∈ T.erase r`.
          exact hFrontier u (Finset.erase_subset r T huT) v (Finset.erase_subset r T hvT)
            huv steps (hp.mono hB_sub hG'_sub)
        · -- Case 4b (right): `u ∈ T.erase r`, `v ∈ C`.
          have hu_in_T : u ∈ T := Finset.erase_subset r T huT
          have hu_ne_r : u ≠ r := (Finset.mem_erase.mp huT).1
          have hT_ne : T.Nonempty := ⟨u, hu_in_T⟩
          have hr_in_T : r ∈ T := by
            dsimp [r]; simp only [hT_ne, ↓reduceDIte]; exact hT_ne.choose_spec
          rcases (Finset.mem_filter.mp hvC).2 with ⟨g_v, hgvN, hvgv⟩
          have hrgv : 0 < w r g_v := (Finset.mem_filter.mp hgvN).2
          have hp_ext := hp.snoc hB_sub hG'_sub hr_mem_B hr_not_B'
            (hN_sub hgvN) (hN_disj_G' g_v hgvN) hvgv hrgv
          exact hFrontier u hu_in_T r hr_in_T hu_ne_r (steps ++ [(g_v, r)]) hp_ext
        · -- Case 4b (left): `u ∈ C`, `v ∈ T.erase r`.
          have hv_in_T : v ∈ T := Finset.erase_subset r T hvT
          have hv_ne_r : v ≠ r := (Finset.mem_erase.mp hvT).1
          have hT_ne : T.Nonempty := ⟨v, hv_in_T⟩
          have hr_in_T : r ∈ T := by
            dsimp [r]; simp only [hT_ne, ↓reduceDIte]; exact hT_ne.choose_spec
          rcases (Finset.mem_filter.mp huC).2 with ⟨g_u, hguN, hugu⟩
          have hrgu : 0 < w r g_u := (Finset.mem_filter.mp hguN).2
          have hp_ext := hp.cons hB_sub hG'_sub hr_mem_B hr_not_B'
            (hN_sub hguN) (hN_disj_G' g_u hguN) hrgu hugu
          exact hFrontier r hr_in_T v hv_in_T hv_ne_r.symm ((g_u, u) :: steps) hp_ext
        · -- Case 4c: Both `u, v ∈ C` with `u ≠ v`.
          rcases (Finset.mem_filter.mp huC).2 with ⟨g_u, hguN, hugu⟩
          rcases (Finset.mem_filter.mp hvC).2 with ⟨g_v, hgvN, hvgv⟩
          have hsteps_ne : steps ≠ [] := by
            intro hnil
            subst hnil
            have hlast := hp.last_eq
            simp [pathBuyers] at hlast
            exact huv hlast
          by_cases hgg : g_u = g_v
          · subst hgg
            obtain ⟨cyc, hcyc⟩ := exists_altCycle_of_close (E := E) u steps g_u
              hsteps_ne hp.valid hp.nodup_buyers hp.nodup_goods
              (fun hmem => hN_disj_G' g_u hguN (hp.goods_mem g_u hmem))
              hugu (hp.last_eq.symm ▸ hvgv)
            exact hAcyclic cyc hcyc
          · have hrgv : 0 < w r g_v := (Finset.mem_filter.mp hgvN).2
            have hrgu : 0 < w r g_u := (Finset.mem_filter.mp hguN).2
            have hp1 := hp.snoc hB_sub hG'_sub hr_mem_B hr_not_B'
              (hN_sub hgvN) (hN_disj_G' g_v hgvN) hvgv hrgv
            have hgu_not_mem : g_u ∉ pathGoods (steps ++ [(g_v, r)]) := by
              simp only [pathGoods, List.map_append, List.map_singleton, List.mem_append,
                List.mem_singleton]
              rintro (hmem | h_eq)
              · exact hN_disj_G' g_u hguN (hp.goods_mem g_u hmem)
              · exact hgg h_eq
            obtain ⟨cyc, hcyc⟩ := exists_altCycle_of_close (E := E) u (steps ++ [(g_v, r)]) g_u
              (List.append_ne_nil_of_right_ne_nil steps (List.cons_ne_nil _ _))
              hp1.valid hp1.nodup_buyers hp1.nodup_goods hgu_not_mem
              hugu (hp1.last_eq.symm ▸ hrgu)
            exact hAcyclic cyc hcyc
      -- Apply the induction hypothesis to `(B_rem', G_rem', T', rem')`.
      obtain ⟨owner', howner'_pos, howner'_bounds⟩ :=
        ih B_rem' G_rem' T' rem' hcard' hG'_price hG'_deg hG'_supp
          hT'_sub hUntouched' hTouched' hFrontier'
      -- Combine `owner_N` on `N` with `owner'` on `G_rem'`.
      let owner : Good → Buyer := fun g => if g ∈ N then owner_N g else owner' g
      refine ⟨owner, ?_, ?_⟩
      · intro g hg
        rw [← hunion_NG, Finset.mem_union] at hg
        rcases hg with hgN | hgG'
        · simp only [owner, hgN, ↓reduceIte]
          exact howner_N_pos g hgN
        · have hnotN : g ∉ N := Finset.disjoint_right.mp hdisj_NG hgG'
          simp only [owner, hnotN, ↓reduceIte]
          exact howner'_pos g hgG'
      · intro i hiB
        have hsplit_sum : (∑ g ∈ G_rem with owner g = i, p g) =
            (∑ g ∈ N with owner_N g = i, p g) +
            (∑ g ∈ G_rem' with owner' g = i, p g) := by
          rw [← hunion_NG, Finset.filter_union,
              Finset.sum_union (hdisj_NG.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
          congr 1
          · refine Finset.sum_congr ?_ fun _ _ => rfl
            ext g; simp only [Finset.mem_filter, owner]
            exact ⟨fun ⟨hg, h⟩ => ⟨hg, by simpa [hg] using h⟩,
                   fun ⟨hg, h⟩ => ⟨hg, by simp [hg, h]⟩⟩
          · refine Finset.sum_congr ?_ fun _ _ => rfl
            ext g; simp only [Finset.mem_filter, owner]
            constructor
            · rintro ⟨hg, h⟩
              have hnN : g ∉ N := Finset.disjoint_right.mp hdisj_NG hg
              exact ⟨hg, by simpa [hnN] using h⟩
            · rintro ⟨hg, h⟩
              have hnN : g ∉ N := Finset.disjoint_right.mp hdisj_NG hg
              exact ⟨hg, by simp [hnN, h]⟩
        rw [hsplit_sum]
        by_cases hir : i = r
        · rw [hir]
          have hG'_r_zero : (∑ g ∈ G_rem' with owner' g = r, p g) = 0 := by
            refine Finset.sum_eq_zero fun g hg => ?_
            rcases Finset.mem_filter.mp hg with ⟨hgG', hown_eq⟩
            have hmem_B' : owner' g ∈ B_rem' :=
              hG'_supp g hgG' (owner' g) (howner'_pos g hgG')
            rw [hown_eq] at hmem_B'
            have hr_not_B' : r ∉ B_rem' := by simp [B_rem']
            exact False.elim (hr_not_B' hmem_B')
          rw [hG'_r_zero, add_zero, hfilter_N_r]
          exact ⟨hA_low, hA_high⟩
        · have hiB' : i ∈ B_rem' := Finset.mem_erase.mpr ⟨hir, hiB⟩
          obtain ⟨hlow', hhigh'⟩ := howner'_bounds i hiB'
          dsimp [rem'] at hlow' hhigh'
          exact ⟨by linarith, by linarith⟩

/-- **Lemma I.3 (`res:I.3`: Assigning whole goods)**:
Given an equal-income Fisher market equilibrium `(x, u, p)` for nonnegative valuations `v`
with `[Nonempty Buyer]` and price bound `∀ g, p g ≤ Δ`, there exists a deterministic whole-good
assignment `owner : Good → Buyer` giving every positive-price good to a fractional holder
(hence a maximizing buyer) so that every buyer's total whole-good expenditure lies in
`[1 - Δ, 1 + Δ]`. -/
theorem exists_whole_good_assignment
    [Fintype Buyer] [DecidableEq Buyer] [Nonempty Buyer] [Fintype Good] [DecidableEq Good]
    {v x : Buyer → Good → ℝ} {u : Buyer → ℝ} {p : Good → ℝ} {Δ : ℝ}
    (heq : IsEqualIncomeEquilibrium v x u p)
    (hv : ∀ i g, 0 ≤ v i g)
    (hΔ : ∀ g : Good, p g ≤ Δ) :
    ∃ owner : Good → Buyer, IsWholeGoodAssignment v x u p Δ owner := by
  -- Note `0 ≤ Δ` follows automatically because `∑ g, p g = |Buyer| ≥ 1`, so some good has `0 < p g ≤ Δ`.
  have hΔ_nn : 0 ≤ Δ := by
    have hcard_pos : (0 : ℝ) < (Fintype.card Buyer : ℝ) :=
      Nat.cast_pos.mpr Fintype.card_pos
    rw [← heq.sum_price_eq_card_buyer] at hcard_pos
    have hex : ∃ g ∈ (Finset.univ : Finset Good), 0 < p g := by
      by_contra hall
      push Not at hall
      have h0 : ∑ g : Good, p g ≤ 0 := Finset.sum_nonpos hall
      linarith
    obtain ⟨g₀, _, hg₀_pos⟩ := hex
    exact hg₀_pos.le.trans (hΔ g₀)
  -- Step 1: Build the initial fractional spending matrix `w₀ i g = p g * x i g` and eliminate cycles.
  let w₀ : Buyer → Good → ℝ := fun i g => p g * x i g
  have hw₀ : IsValidSpending x p w₀ := {
    nonneg := fun i g => mul_nonneg (heq.price_nonneg g) (heq.alloc_nonneg i g)
    row_sum := heq.buyer_spends_one
    col_sum := heq.col_spending_eq_price
    supp_sub := by
      intro i g hpos
      dsimp [w₀] at hpos
      have hpg : 0 < p g := by
        by_contra hnp
        have hp0 : p g = 0 := le_antisymm (not_lt.mp hnp) (heq.price_nonneg g)
        rw [hp0, zero_mul] at hpos
        linarith
      have hxi : 0 < x i g := by
        by_contra hnx
        have hx0 : x i g = 0 := le_antisymm (not_lt.mp hnx) (heq.alloc_nonneg i g)
        rw [hx0, mul_zero] at hpos
        linarith
      exact ⟨hpg, hxi⟩
  }
  obtain ⟨w, hw, hAcyclic⟩ := exists_acyclic_validSpending w₀ hw₀
  -- Step 2: Partition positive-price goods into degree-1 goods `G₁` and degree-≥2 goods `G₂`.
  let deg (g : Good) : ℕ := (Finset.univ.filter fun i : Buyer => 0 < w i g).card
  let G₁ : Finset Good := Finset.univ.filter fun g => 0 < p g ∧ deg g = 1
  let G₂ : Finset Good := Finset.univ.filter fun g => 0 < p g ∧ 2 ≤ deg g
  let G₀ : Finset Good := Finset.univ.filter fun g => ¬ (0 < p g)
  have hdeg_pos_of_p_pos : ∀ g : Good, 0 < p g → 1 ≤ deg g := by
    intro g hpg
    by_contra h0
    have hcard0 : deg g = 0 := by omega
    have hempty : (Finset.univ.filter fun i : Buyer => 0 < w i g) = ∅ :=
      Finset.card_eq_zero.mp hcard0
    have hall0 : ∀ i : Buyer, w i g = 0 := by
      intro i
      by_contra hne0
      have hpos : 0 < w i g := lt_of_le_of_ne (hw.nonneg i g) (Ne.symm hne0)
      have hmem : i ∈ Finset.univ.filter (fun j : Buyer => 0 < w j g) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ i, hpos⟩
      rw [hempty] at hmem
      simp at hmem
    have hcol := hw.col_sum g
    rw [Finset.sum_eq_zero fun i _ => hall0 i] at hcol
    linarith
  have hdisj_12 : Disjoint G₁ G₂ :=
    Finset.disjoint_filter.mpr fun _ _ h1 h2 => by omega
  have hdisj_12_0 : Disjoint (G₁ ∪ G₂) G₀ := by
    refine Finset.disjoint_left.mpr fun g hg12 hg0 => ?_
    have hnot : ¬ (0 < p g) := (Finset.mem_filter.mp hg0).2
    rcases Finset.mem_union.mp hg12 with hg1 | hg2
    · exact hnot (Finset.mem_filter.mp hg1).2.1
    · exact hnot (Finset.mem_filter.mp hg2).2.1
  have hunion_all : (G₁ ∪ G₂) ∪ G₀ = Finset.univ := by
    ext g
    dsimp only [G₁, G₂, G₀]
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    by_cases hpg : 0 < p g
    · have h1 := hdeg_pos_of_p_pos g hpg
      by_cases hd1 : deg g = 1
      · exact Or.inl (Or.inl ⟨hpg, hd1⟩)
      · exact Or.inl (Or.inr ⟨hpg, by omega⟩)
    · exact Or.inr hpg
  -- Assign each degree-1 good `g ∈ G₁` to its unique neighbor `owner₁ g`.
  obtain ⟨defaultBuyer⟩ := ‹Nonempty Buyer›
  have hex_G₁ : ∀ g ∈ G₁, ∃ i : Buyer, 0 < w i g ∧ ∀ j : Buyer, j ≠ i → w j g = 0 := by
    intro g hg
    have hd1 : deg g = 1 := (Finset.mem_filter.mp hg).2.2
    obtain ⟨i, hi_eq⟩ := Finset.card_eq_one.mp hd1
    have hi_in : i ∈ Finset.univ.filter (fun j : Buyer => 0 < w j g) := by
      rw [hi_eq]; exact Finset.mem_singleton_self i
    refine ⟨i, (Finset.mem_filter.mp hi_in).2, ?_⟩
    intro j hj
    by_contra hne0
    have hpos : 0 < w j g := lt_of_le_of_ne (hw.nonneg j g) (Ne.symm hne0)
    have hj_in : j ∈ Finset.univ.filter (fun k : Buyer => 0 < w k g) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ j, hpos⟩
    rw [hi_eq, Finset.mem_singleton] at hj_in
    exact hj hj_in
  let owner₁ : Good → Buyer := fun g =>
    if hg : g ∈ G₁ then (hex_G₁ g hg).choose else defaultBuyer
  have howner₁_pos : ∀ g ∈ G₁, 0 < w (owner₁ g) g := by
    intro g hg; simp only [owner₁, hg, ↓reduceDIte]; exact (hex_G₁ g hg).choose_spec.1
  have howner₁_spend : ∀ i : Buyer,
      (∑ g ∈ G₁ with owner₁ g = i, p g) = ∑ g ∈ G₁, w i g := by
    intro i
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun g hg => ?_
    have huniq := (hex_G₁ g hg).choose_spec.2
    have hown_eq : owner₁ g = (hex_G₁ g hg).choose := by simp [owner₁, hg]
    split_ifs with hi_own
    · rw [← hi_own, ← hw.col_sum g, Finset.sum_eq_single (owner₁ g)]
      · intro j _ hj
        rw [hown_eq] at hj
        exact huniq j hj
      · intro habs; exact False.elim (habs (Finset.mem_univ _))
    · symm
      rw [hown_eq] at hi_own
      exact huniq i (Ne.symm hi_own)
  -- Step 3: Round the remaining degree-≥2 forest `(Finset.univ, G₂)` via `forest_round`.
  let rem₀ : Buyer → ℝ := fun i => ∑ g ∈ G₂, w i g
  have hw_le_p : ∀ g : Good, ∀ i : Buyer, w i g ≤ p g := by
    intro g i
    rw [← hw.col_sum g]
    exact Finset.single_le_sum (fun j _ => hw.nonneg j g) (Finset.mem_univ i)
  obtain ⟨owner₂, howner₂_pos, howner₂_bounds⟩ :=
    forest_round hΔ_nn hw.nonneg hAcyclic
      (Fintype.card Buyer) Finset.univ G₂ ∅ rem₀ rfl
      (fun g _ => ⟨heq.price_nonneg g, hΔ g, hw_le_p g⟩)
      (fun g hg => (Finset.mem_filter.mp hg).2.2)
      (fun _ _ i _ => Finset.mem_univ i)
      (Finset.empty_subset _)
      (fun _ _ _ => rfl)
      (fun _ h => by simp at h)
      (fun _ h => by simp at h)
  -- Step 4: Combine `owner₁` on `G₁`, `owner₂` on `G₂`, and `defaultBuyer` on zero-price goods `G₀`.
  let owner : Good → Buyer := fun g =>
    if g ∈ G₁ then owner₁ g
    else if g ∈ G₂ then owner₂ g
    else defaultBuyer
  have howner_w_pos : ∀ g : Good, 0 < p g → 0 < w (owner g) g := by
    intro g hpg
    have h1 := hdeg_pos_of_p_pos g hpg
    by_cases hd1 : deg g = 1
    · have hg1 : g ∈ G₁ := Finset.mem_filter.mpr ⟨Finset.mem_univ g, hpg, hd1⟩
      simp only [owner, hg1, ↓reduceIte]
      exact howner₁_pos g hg1
    · have hg2 : g ∈ G₂ := Finset.mem_filter.mpr ⟨Finset.mem_univ g, hpg, by omega⟩
      have hn1 : g ∉ G₁ := Finset.disjoint_right.mp hdisj_12 hg2
      simp only [owner, hn1, hg2, ↓reduceIte]
      exact howner₂_pos g hg2
  have howner_x_pos : ∀ g : Good, 0 < p g → 0 < x (owner g) g :=
    fun g hpg => (hw.supp_sub (owner g) g (howner_w_pos g hpg)).2
  have howner_att : ∀ g : Good, 0 < p g → v (owner g) g / u (owner g) = p g :=
    fun g hpg => heq.attains_of_alloc_pos (owner g) g hpg (howner_x_pos g hpg)
  have howner_val : ∀ g : Good, v (owner g) g = u (owner g) * p g := by
    intro g
    rcases eq_or_lt_of_le (heq.price_nonneg g) with hp0 | hpg
    · rw [← hp0, mul_zero, heq.val_eq_zero_of_price_zero hv hp0.symm (owner g)]
    · have h := howner_att g hpg
      rw [div_eq_iff (heq.util_ne_zero (owner g)), mul_comm] at h
      exact h
  have hspend_eq : ∀ i : Buyer,
      (∑ g with owner g = i, p g) =
        (∑ g ∈ G₁, w i g) + (∑ g ∈ G₂ with owner₂ g = i, p g) := by
    intro i
    rw [← hunion_all, Finset.filter_union,
        Finset.sum_union (hdisj_12_0.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
    have hG₀_zero : (∑ g ∈ G₀ with owner g = i, p g) = 0 := by
      refine Finset.sum_eq_zero fun g hg => ?_
      have hnot : ¬ (0 < p g) := (Finset.mem_filter.mp (Finset.mem_filter.mp hg).1).2
      exact le_antisymm (not_lt.mp hnot) (heq.price_nonneg g)
    rw [hG₀_zero, add_zero, Finset.filter_union,
        Finset.sum_union (hdisj_12.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
    have h1 : (∑ g ∈ G₁ with owner g = i, p g) = ∑ g ∈ G₁ with owner₁ g = i, p g := by
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext g; simp only [Finset.mem_filter, owner]
      exact ⟨fun ⟨hg, h⟩ => ⟨hg, by simpa [hg] using h⟩,
             fun ⟨hg, h⟩ => ⟨hg, by simp [hg, h]⟩⟩
    have h2 : (∑ g ∈ G₂ with owner g = i, p g) = ∑ g ∈ G₂ with owner₂ g = i, p g := by
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext g; simp only [Finset.mem_filter, owner]
      constructor
      · rintro ⟨hg, h⟩
        have hn1 : g ∉ G₁ := Finset.disjoint_right.mp hdisj_12 hg
        exact ⟨hg, by simpa [hn1, hg] using h⟩
      · rintro ⟨hg, h⟩
        have hn1 : g ∉ G₁ := Finset.disjoint_right.mp hdisj_12 hg
        exact ⟨hg, by simp [hn1, hg, h]⟩
    rw [h1, h2, howner₁_spend i]
  have hw_row_split : ∀ i : Buyer, (∑ g ∈ G₁, w i g) + rem₀ i = 1 := by
    intro i
    have hrow := hw.row_sum i
    rw [← hunion_all, Finset.sum_union hdisj_12_0, Finset.sum_union hdisj_12] at hrow
    have hG₀_w0 : (∑ g ∈ G₀, w i g) = 0 := by
      refine Finset.sum_eq_zero fun g hg => ?_
      have hnot : ¬ (0 < p g) := (Finset.mem_filter.mp hg).2
      have hp0 : p g = 0 := le_antisymm (not_lt.mp hnot) (heq.price_nonneg g)
      exact le_antisymm ((hw_le_p g i).trans_eq hp0) (hw.nonneg i g)
    rw [hG₀_w0, add_zero] at hrow
    exact hrow
  refine ⟨owner, {
    alloc_pos_of_price_pos := howner_x_pos
    attains_of_price_pos := howner_att
    val_owner_eq := howner_val
    val_zero_of_price_zero := fun _ hp j => heq.val_eq_zero_of_price_zero hv hp j
    spending_lower := fun i => by
      rw [hspend_eq i]
      have hb := (howner₂_bounds i (Finset.mem_univ i)).1
      linarith [hw_row_split i]
    spending_upper := fun i => by
      rw [hspend_eq i]
      have hb := (howner₂_bounds i (Finset.mem_univ i)).2
      linarith [hw_row_split i]
  }⟩

end ForestRounding

/-! ### Private-Good Retention and Real-Stack Corollaries for Section B.2 -/

namespace IsWholeGoodAssignment

variable {Buyer Good : Type*} [Fintype Buyer] [DecidableEq Buyer] [Fintype Good]
variable {v x : Buyer → Good → ℝ} {u : Buyer → ℝ} {p : Good → ℝ} {Δ : ℝ} {owner : Good → Buyer}

/-- **Private-good retention (Lemma I.3, line 3420; Section B.2, line 1504)**:
Any good `g` that buyer `i` alone values positively has positive equilibrium price and is
necessarily assigned to `i` (`owner g = i`). -/
theorem owner_eq_of_unique_pos_val
    (heq : IsEqualIncomeEquilibrium v x u p)
    (hown : IsWholeGoodAssignment v x u p Δ owner)
    {i : Buyer} {g : Good} (hpos : 0 < v i g) (hzero : ∀ j : Buyer, j ≠ i → v j g = 0) :
    0 < p g ∧ owner g = i := by
  have hpg_pos : 0 < p g := (heq.unique_pos_val_props hpos hzero).1
  refine ⟨hpg_pos, ?_⟩
  by_contra hne
  have hatt := hown.attains_of_price_pos g hpg_pos
  rw [hzero (owner g) hne, zero_div] at hatt
  linarith

/-- For any subset `Z` of buyer `i`'s assigned goods (`∀ g ∈ Z, owner g = i`), buyer `i` values `Z`
at `u i * (∑ g ∈ Z, p g)` and every buyer `h` values `Z` at most `u h * (∑ g ∈ Z, p g)`
(Section B.2, line 1506). -/
theorem stack_val_eq_and_le
    (heq : IsEqualIncomeEquilibrium v x u p)
    (hown : IsWholeGoodAssignment v x u p Δ owner)
    (i : Buyer) (Z : Finset Good) (hZ : ∀ g ∈ Z, owner g = i) :
    (∑ g ∈ Z, v i g = (∑ g ∈ Z, p g) * u i) ∧
      (∀ h : Buyer, ∑ g ∈ Z, v h g ≤ (∑ g ∈ Z, p g) * u h) := by
  constructor
  · calc
      ∑ g ∈ Z, v i g = ∑ g ∈ Z, u i * p g := by
        refine Finset.sum_congr rfl fun g hg => ?_
        have h1 := hown.val_owner_eq g
        rwa [hZ g hg] at h1
      _ = u i * ∑ g ∈ Z, p g := (Finset.mul_sum _ _ _).symm
      _ = (∑ g ∈ Z, p g) * u i := mul_comm _ _
  · intro h
    calc
      ∑ g ∈ Z, v h g ≤ ∑ g ∈ Z, u h * p g :=
        Finset.sum_le_sum fun g _ => heq.val_le_util_mul_price h g
      _ = u h * ∑ g ∈ Z, p g := (Finset.mul_sum _ _ _).symm
      _ = (∑ g ∈ Z, p g) * u h := mul_comm _ _

/-- Removing buyer `i`'s private good `g_priv` from her assigned whole-good bundle leaves a
real stack `Z_i` whose price `g_i` satisfies `1 - Δ - p g_priv ≤ g_i ≤ 1 + Δ - p g_priv`
(Section B.2, lines 1504–1506; Lemma I.3, lines 3420–3421). -/
theorem real_stack_price_after_removing_private_good [DecidableEq Good]
    (heq : IsEqualIncomeEquilibrium v x u p)
    (hown : IsWholeGoodAssignment v x u p Δ owner)
    {i : Buyer} {g_priv : Good}
    (hpos : 0 < v i g_priv) (hzero : ∀ j : Buyer, j ≠ i → v j g_priv = 0) :
    let Z_i : Finset Good := (Finset.univ.filter fun g => owner g = i).erase g_priv
    1 - Δ - p g_priv ≤ (∑ g ∈ Z_i, p g) ∧ (∑ g ∈ Z_i, p g) ≤ 1 + Δ - p g_priv := by
  intro Z_i
  have hown_priv : owner g_priv = i := (hown.owner_eq_of_unique_pos_val heq hpos hzero).2
  have hmem : g_priv ∈ Finset.univ.filter (fun g => owner g = i) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ g_priv, hown_priv⟩
  have hsum_erase : (∑ g ∈ Z_i, p g) + p g_priv = ∑ g with owner g = i, p g :=
    Finset.sum_erase_add _ _ hmem
  exact ⟨by linarith [hown.spending_lower i], by linarith [hown.spending_upper i]⟩

end IsWholeGoodAssignment

end LeanCubic.AppendixI
