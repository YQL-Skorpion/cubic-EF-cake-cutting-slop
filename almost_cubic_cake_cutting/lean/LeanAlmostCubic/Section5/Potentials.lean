import Mathlib

/-!
# Section 5: potentials and the total cost

We formalize the two potential arguments of Section 5 of `near_cubic.tex`, namely
"Stages that keep the population together" and "The cost of dividing a group",
together with the resulting bounds on the total cost of the protocol.

* The cubic potential `∑ kⱼ³` (null buyers count as singleton leaves). A division whose
  largest positive child has size at most `k - s` decreases it by at least `k² s`
  (`cube_drop`). After restarts with `u` final designated pairs, the attempts use
  `O(u)` budget units in total (`restart_budget_sum`), and the immediate prescribed
  division of the large child `C` decreases the potential by at least `(3/32) k² u`
  (`prescribed_drop_real`).
* The log-determinant potential `∑ log Z`. It bounds the number of retirements by
  `64 C_init n log(2n)` (`retirements_le`), which gives a static fuel for the
  retirements of any single group (`single_group_retirements_le`).
* Execution trees (`ExecTree`). A well-formed tree has at most `n - 1` divisions and at
  most `n` terminal leaves (`numDiv_le`, `numLeaves_le`), the protocol makes
  `O(n³ log(2n))` queries (`total_queries_le`) and `O(n^(d₀+2))` exact operations
  (`total_ops_le`), and `total_cost` assembles both bounds from the determinant labels.
-/

namespace LeanAlmostCubic.Section5

open Finset

/-! ## The cubic potential -/

/-- The cubic potential `∑ⱼ kⱼ³` of a list of group sizes. -/
def cubeSum (ps : List ℕ) : ℕ := (ps.map (· ^ 3)).sum

@[simp] theorem cubeSum_nil : cubeSum [] = 0 := rfl

@[simp] theorem cubeSum_cons (p : ℕ) (ps : List ℕ) :
    cubeSum (p :: ps) = p ^ 3 + cubeSum ps := by
  simp [cubeSum]

theorem cubeSum_append (ps qs : List ℕ) : cubeSum (ps ++ qs) = cubeSum ps + cubeSum qs := by
  simp [cubeSum]

/-- Counting `m` null buyers as singleton leaves adds `m` to the cubic potential. -/
theorem cubeSum_replicate_one (m : ℕ) : cubeSum (List.replicate m 1) = m := by
  induction m with
  | zero => rfl
  | succ m ih => rw [List.replicate_succ, cubeSum_cons, ih]; ring

/-- A group of size at most `m` contributes at most `m²` per buyer. -/
theorem pow_three_le (p m : ℕ) (h : p ≤ m) : p ^ 3 ≤ m ^ 2 * p :=
  calc p ^ 3 = p ^ 2 * p := by ring
    _ ≤ m ^ 2 * p := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h 2)

theorem cubeSum_le (ps : List ℕ) (m : ℕ) (h : ∀ p ∈ ps, p ≤ m) :
    cubeSum ps ≤ m ^ 2 * ps.sum := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    rw [cubeSum_cons, List.sum_cons, mul_add]
    exact Nat.add_le_add (pow_three_le p m (h p (by simp)))
      (ih fun q hq => h q (by simp [hq]))

theorem sum_cube_le {ι : Type*} (S : Finset ι) (f : ι → ℕ) (m : ℕ) (h : ∀ i ∈ S, f i ≤ m) :
    ∑ i ∈ S, f i ^ 3 ≤ m ^ 2 * ∑ i ∈ S, f i := by
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i hi => pow_three_le _ _ (h i hi)

/-- The arithmetic core of the decrease, `k² s + (k - s)² k ≤ k³` for `s ≤ k`. -/
theorem sq_mul_add_le_cube (k s : ℕ) (h : s ≤ k) : k ^ 2 * s + (k - s) ^ 2 * k ≤ k ^ 3 := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.add_sub_cancel_left,
    show (s + t) ^ 3 = (s + t) ^ 2 * s + t ^ 2 * (s + t) + s * t * (s + t) by ring]
  exact Nat.le_add_right _ _

theorem cube_drop_of_le {k s X : ℕ} (h : s ≤ k) (hX : X ≤ (k - s) ^ 2 * k) :
    k ^ 2 * s + X ≤ k ^ 3 := by
  have := sq_mul_add_le_cube k s h
  omega

/-- **The decrease of the cubic potential at a division.** A group of `k` buyers divides
into positive children of sizes `ps`, each of size at most `k - s`, and `sNull` null
buyers, which count as singleton leaves. Then the cubic potential decreases by at least
`k² s`. Each null leaf contributes `1 ≤ (k - s)²`, since `s < k`, so the bound holds
however many null buyers there are. -/
theorem cube_drop (k s sNull : ℕ) (ps : List ℕ) (hsk : s < k) (hsum : ps.sum + sNull = k)
    (hle : ∀ p ∈ ps, p ≤ k - s) : k ^ 2 * s + (cubeSum ps + sNull) ≤ k ^ 3 := by
  have h1 : 0 < (k - s) ^ 2 := pow_pos (by omega) 2
  refine cube_drop_of_le hsk.le ?_
  calc cubeSum ps + sNull ≤ (k - s) ^ 2 * ps.sum + (k - s) ^ 2 * sNull :=
        Nat.add_le_add (cubeSum_le ps _ hle) (Nat.le_mul_of_pos_left _ h1)
    _ = (k - s) ^ 2 * k := by rw [← mul_add, hsum]

/-- The decrease `k³ - ∑ⱼ kⱼ³ ≥ k² s`, written with the null buyers as singleton leaves. -/
theorem cube_drop_leaves (k s sNull : ℕ) (ps : List ℕ) (hsk : s < k)
    (hsum : ps.sum + sNull = k) (hle : ∀ p ∈ ps, p ≤ k - s) :
    k ^ 2 * s ≤ k ^ 3 - cubeSum (ps ++ List.replicate sNull 1) := by
  have := cube_drop k s sNull ps hsk hsum hle
  rw [cubeSum_append, cubeSum_replicate_one]
  omega

/-- The decrease for a division without null buyers. -/
theorem cube_drop_sizes (k s : ℕ) (sizes : List ℕ) (hsk : s < k) (hsum : sizes.sum = k)
    (hle : ∀ c ∈ sizes, c ≤ k - s) : k ^ 2 * s + cubeSum sizes ≤ k ^ 3 := by
  simpa using cube_drop k s 0 sizes hsk (by simpa using hsum) hle

/-! ## The budgets of the rounding attempts -/

/-- The budget of attempt `r` of a division, namely `8 (s + 1)` for the first attempt and
`2 uᵣ` for the restart at `uᵣ` designated pairs. -/
def budget (s : ℕ) (u : ℕ → ℕ) : ℕ → ℕ
  | 0 => 8 * (s + 1)
  | r + 1 => 2 * u (r + 1)

section Restarts

variable {s t : ℕ} {u : ℕ → ℕ}

theorem u_one_le (hdbl : ∀ r, 1 ≤ r → r < t → 2 * u r ≤ u (r + 1)) :
    ∀ j, j < t → u 1 ≤ u (j + 1) := by
  intro j
  induction j with
  | zero => intro _; exact le_rfl
  | succ j ih =>
    intro hj
    have := hdbl (j + 1) (by omega) hj
    have := ih (by omega)
    omega

theorem pow_mul_u_one_le (hdbl : ∀ r, 1 ≤ r → r < t → 2 * u r ≤ u (r + 1)) :
    ∀ j, j < t → 2 ^ j * u 1 ≤ u (j + 1) := by
  intro j
  induction j with
  | zero => intro _; simp
  | succ j ih =>
    intro hj
    have h1 := hdbl (j + 1) (by omega) hj
    have h2 := ih (by omega)
    rw [pow_succ]
    calc 2 ^ j * 2 * u 1 = 2 * (2 ^ j * u 1) := by ring
      _ ≤ 2 * u (j + 1) := Nat.mul_le_mul_left 2 h2
      _ ≤ u (j + 1 + 1) := h1

/-- The doubling makes the designated counts a geometric sequence, so their sum is at
most twice the last one. -/
theorem sum_u_add_le (hdbl : ∀ r, 1 ≤ r → r < t → 2 * u r ≤ u (r + 1)) :
    ∀ m, m + 1 ≤ t → ∑ j ∈ range (m + 1), u (j + 1) + u 1 ≤ 2 * u (m + 1) := by
  intro m
  induction m with
  | zero => intro _; simp; omega
  | succ m ih =>
    intro hm
    rw [Finset.sum_range_succ]
    have h1 := ih (by omega)
    have h2 := hdbl (m + 1) (by omega) (by omega)
    omega

/-- **The budgets of a division with restarts.** The first attempt has budget `8 (s + 1)`,
and restart `r = 1, …, t` happens at `uᵣ` designated pairs with budget `2 uᵣ`, where
`8 (s + 1) < u₁` and the counts at least double. Then `∑ᵣ (s + wᵣ + 1) ≤ 5 uₜ`. -/
theorem restart_budget_sum_le_five (ht : 1 ≤ t) (h1 : 8 * (s + 1) < u 1)
    (hdbl : ∀ r, 1 ≤ r → r < t → 2 * u r ≤ u (r + 1)) :
    ∑ r ∈ range (t + 1), (s + budget s u r + 1) ≤ 5 * u t := by
  obtain ⟨m, rfl⟩ : ∃ m, t = m + 1 := ⟨t - 1, by omega⟩
  rw [Finset.sum_range_succ']
  simp only [budget]
  have hg := sum_u_add_le hdbl m le_rfl
  have hA : ∑ j ∈ range (m + 1), 8 * (s + 1) ≤ ∑ j ∈ range (m + 1), u (j + 1) :=
    Finset.sum_le_sum fun j hj =>
      h1.le.trans (u_one_le hdbl j (by simpa using Finset.mem_range.1 hj))
  have hsplit : ∑ j ∈ range (m + 1), (s + 2 * u (j + 1) + 1)
      = (m + 1) * (s + 1) + 2 * ∑ j ∈ range (m + 1), u (j + 1) := by
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul,
      Finset.mul_sum]
    ring
  rw [Finset.sum_const, Finset.card_range, smul_eq_mul,
    show (m + 1) * (8 * (s + 1)) = 8 * ((m + 1) * (s + 1)) by ring] at hA
  rw [hsplit]
  omega

/-- The bound `∑ᵣ (s + wᵣ + 1) ≤ 12 u` of the restart budgets. -/
theorem restart_budget_sum (ht : 1 ≤ t) (h1 : 8 * (s + 1) < u 1)
    (hdbl : ∀ r, 1 ≤ r → r < t → 2 * u r ≤ u (r + 1)) :
    ∑ r ∈ range (t + 1), (s + budget s u r + 1) ≤ 12 * u t :=
  (restart_budget_sum_le_five ht h1 hdbl).trans (by omega)

/-- **The number of restarts.** Since the designated counts at least double, a division of a
group of `k` buyers restarts at most `k` times. More precisely, `16 · 2^(t-1) ≤ uₜ`. -/
theorem restart_count_le {k : ℕ} (hs : 1 ≤ s) (ht : 1 ≤ t) (h1 : 8 * (s + 1) < u 1)
    (hdbl : ∀ r, 1 ≤ r → r < t → 2 * u r ≤ u (r + 1)) (hk : 2 * u t ≤ k) :
    16 * 2 ^ (t - 1) ≤ u t ∧ t ≤ k := by
  have hp := pow_mul_u_one_le hdbl (t - 1) (by omega)
  rw [show t - 1 + 1 = t by omega] at hp
  have h16 : 16 * 2 ^ (t - 1) ≤ u t :=
    calc 16 * 2 ^ (t - 1) = 2 ^ (t - 1) * 16 := by ring
      _ ≤ 2 ^ (t - 1) * u 1 := Nat.mul_le_mul_left _ (by omega)
      _ ≤ u t := hp
  have htp : t - 1 < 2 ^ (t - 1) := Nat.lt_two_pow_self
  exact ⟨h16, by omega⟩

/-- **The cost of a division with restarts.** If attempt `r` costs at most
`C k² (s + wᵣ + 1) λ` queries, then all attempts together cost at most `5 C k² uₜ λ`. -/
theorem restart_cost_le (C k : ℕ) (lam : ℝ) (hlam : 0 ≤ lam) (cost : ℕ → ℝ)
    (ht : 1 ≤ t) (h1 : 8 * (s + 1) < u 1) (hdbl : ∀ r, 1 ≤ r → r < t → 2 * u r ≤ u (r + 1))
    (hcost : ∀ r ∈ range (t + 1), cost r ≤ C * k ^ 2 * (s + budget s u r + 1 : ℕ) * lam) :
    ∑ r ∈ range (t + 1), cost r ≤ 5 * C * k ^ 2 * u t * lam := by
  have hsum : ((∑ r ∈ range (t + 1), (s + budget s u r + 1) : ℕ) : ℝ) ≤ 5 * u t := by
    exact_mod_cast restart_budget_sum_le_five ht h1 hdbl
  have hck : (0 : ℝ) ≤ C * k ^ 2 * lam := by positivity
  calc ∑ r ∈ range (t + 1), cost r
      ≤ ∑ r ∈ range (t + 1), C * k ^ 2 * lam * ((s + budget s u r + 1 : ℕ) : ℝ) :=
        Finset.sum_le_sum fun r hr => (hcost r hr).trans_eq (by ring)
    _ = C * k ^ 2 * lam * ((∑ r ∈ range (t + 1), (s + budget s u r + 1) : ℕ) : ℝ) := by
        rw [← Finset.mul_sum, Nat.cast_sum]
    _ ≤ C * k ^ 2 * lam * (5 * u t) := mul_le_mul_of_nonneg_left hsum hck
    _ = 5 * C * k ^ 2 * u t * lam := by ring

end Restarts

/-! ## The prescribed division of the large child -/

/-- **The prescribed division of `C`.** The child `C` has `c > k/2` buyers and divides
immediately into positive children of sizes at most `c - s_C` and `sNull` null buyers,
where `s_C > 3u/8`. Then its decrease of the cubic potential pays for `3 k² u / 32`. -/
theorem prescribed_drop (k c sC sNull u : ℕ) (ps : List ℕ) (hkc : k < 2 * c) (hsC : sC < c)
    (hu : 3 * u < 8 * sC) (hsum : ps.sum + sNull = c) (hle : ∀ p ∈ ps, p ≤ c - sC) :
    3 * k ^ 2 * u ≤ 32 * (c ^ 2 * sC) ∧ c ^ 2 * sC + (cubeSum ps + sNull) ≤ c ^ 3 := by
  refine ⟨?_, cube_drop c sC sNull ps hsC hsum hle⟩
  have hk : k ^ 2 ≤ 4 * c ^ 2 :=
    calc k ^ 2 ≤ (2 * c) ^ 2 := Nat.pow_le_pow_left hkc.le 2
      _ = 4 * c ^ 2 := by ring
  calc 3 * k ^ 2 * u = k ^ 2 * (3 * u) := by ring
    _ ≤ (4 * c ^ 2) * (8 * sC) := Nat.mul_le_mul hk hu.le
    _ = 32 * (c ^ 2 * sC) := by ring

/-- The decrease at the prescribed division of `C` over the reals,
`c³ - ∑ⱼ cⱼ³ ≥ c² s_C ≥ (k/2)² (3u/8) = (3/32) k² u`. -/
theorem prescribed_drop_real (k c sC sNull u : ℕ) (ps : List ℕ) (hkc : k < 2 * c)
    (hsC : sC < c) (hu : 3 * u < 8 * sC) (hsum : ps.sum + sNull = c)
    (hle : ∀ p ∈ ps, p ≤ c - sC) :
    (3 / 32 : ℝ) * k ^ 2 * u ≤ (c : ℝ) ^ 2 * sC ∧
      (c : ℝ) ^ 2 * sC ≤ (c : ℝ) ^ 3 - ((cubeSum ps : ℝ) + sNull) := by
  obtain ⟨h1, h2⟩ := prescribed_drop k c sC sNull u ps hkc hsC hu hsum hle
  have h1' : (3 : ℝ) * k ^ 2 * u ≤ 32 * ((c : ℝ) ^ 2 * sC) := by exact_mod_cast h1
  have h2' : (c : ℝ) ^ 2 * sC + ((cubeSum ps : ℝ) + sNull) ≤ (c : ℝ) ^ 3 := by
    exact_mod_cast h2
  constructor <;> linarith

/-- The prescribed division in the form of the paper. It splits `C` into two sides of
`a` and `b` buyers, each with more than `3u/8` buyers, and every positive child lies
within one side. Then `s_C = min a b` works in `prescribed_drop`. -/
theorem prescribed_drop_sides (k c a b sNull u : ℕ) (psA psB : List ℕ) (hab : a + b = c)
    (hkc : k < 2 * c) (ha : 3 * u < 8 * a) (hb : 3 * u < 8 * b)
    (hsum : (psA ++ psB).sum + sNull = c) (hA : ∀ p ∈ psA, p ≤ a) (hB : ∀ p ∈ psB, p ≤ b) :
    3 * k ^ 2 * u + 32 * (cubeSum (psA ++ psB) + sNull) ≤ 32 * c ^ 3 := by
  obtain ⟨h1, h2⟩ := prescribed_drop k c (min a b) sNull u (psA ++ psB) hkc (by omega)
    (by omega) hsum (by
      intro p hp
      rcases List.mem_append.1 hp with hp | hp
      · have := hA p hp; omega
      · have := hB p hp; omega)
  omega

/-! ## The log-determinant potential -/

theorem log_64_63_ge : (1 / 64 : ℝ) ≤ Real.log (64 / 63) := by
  have := Real.one_sub_inv_le_log_of_pos (x := 64 / 63) (by norm_num)
  norm_num at this ⊢
  linarith

theorem log_64_63_pos : 0 < Real.log (64 / 63) :=
  lt_of_lt_of_le (by norm_num) log_64_63_ge

/-- A retirement leaves at most `63/64` of the determinant, so it removes at least
`log(64/63)` from its logarithm. -/
theorem log_retire_le {z z' : ℝ} (hz : 0 < z) (h' : 0 < z') (h : z' ≤ 63 / 64 * z) :
    Real.log (64 / 63) + Real.log z' ≤ Real.log z := by
  have h1 := Real.log_le_log h' h
  rw [Real.log_mul (by norm_num) hz.ne',
    show (63 / 64 : ℝ) = (64 / 63)⁻¹ by norm_num, Real.log_inv] at h1
  linarith

/-- The log-determinant potential, the sum of `log Z` over the active groups. -/
noncomputable def logPot (S : Multiset ℝ) : ℝ := (S.map Real.log).sum

theorem logPot_cons (z : ℝ) (S : Multiset ℝ) : logPot (z ::ₘ S) = Real.log z + logPot S := by
  simp [logPot]

theorem logPot_add (S T : Multiset ℝ) : logPot (S + T) = logPot S + logPot T := by
  simp [logPot]

theorem logPot_nonneg {S : Multiset ℝ} (h : ∀ z ∈ S, 1 ≤ z) : 0 ≤ logPot S :=
  Multiset.sum_nonneg fun x hx => by
    obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.1 hx
    exact Real.log_nonneg (h z hz)

/-- The potential of a factored determinant is the logarithm of the product. -/
theorem logPot_eq_log_prod {S : Multiset ℝ} (h : ∀ z ∈ S, 0 < z) :
    logPot S = Real.log S.prod := by
  induction S using Multiset.induction_on with
  | empty => simp [logPot]
  | cons a S ih =>
    have ha := h a (Multiset.mem_cons_self a S)
    have hS : ∀ z ∈ S, 0 < z := fun z hz => h z (Multiset.mem_cons_of_mem hz)
    rw [logPot_cons, ih hS, Multiset.prod_cons,
      Real.log_mul ha.ne' (Multiset.prod_pos hS).ne']

/-- One step on the multiset of determinants of the active groups. The index counts the
retirements. A retirement leaves at most `63/64` of a determinant, a division replaces a
determinant by child determinants with at most the same product, and a terminal group
is dropped. Every determinant is at least one. -/
inductive GroupStep : Multiset ℝ → Multiset ℝ → ℕ → Prop
  | retire {z z' : ℝ} (rest : Multiset ℝ) :
      1 ≤ z' → z' ≤ 63 / 64 * z → GroupStep (z ::ₘ rest) (z' ::ₘ rest) 1
  | divide {z : ℝ} (Zs rest : Multiset ℝ) :
      (∀ y ∈ Zs, 1 ≤ y) → Zs.prod ≤ z → GroupStep (z ::ₘ rest) (Zs + rest) 0
  | drop (z : ℝ) (rest : Multiset ℝ) : GroupStep (z ::ₘ rest) rest 0

/-- A finite sequence of group operations, indexed by its number of retirements. -/
inductive GroupRun : Multiset ℝ → Multiset ℝ → ℕ → Prop
  | refl (S : Multiset ℝ) : GroupRun S S 0
  | step {S T U : Multiset ℝ} {a b : ℕ} : GroupStep S T a → GroupRun T U b → GroupRun S U (a + b)

theorem GroupRun.trans {S T U : Multiset ℝ} {a b : ℕ} (h₁ : GroupRun S T a)
    (h₂ : GroupRun T U b) : GroupRun S U (a + b) := by
  induction h₁ with
  | refl => simpa using h₂
  | step hs _ ih => rw [Nat.add_assoc]; exact GroupRun.step hs (ih h₂)

theorem GroupStep.pot {S T : Multiset ℝ} {a : ℕ} (h : GroupStep S T a)
    (hS : ∀ z ∈ S, 1 ≤ z) :
    (∀ z ∈ T, 1 ≤ z) ∧ a * Real.log (64 / 63) + logPot T ≤ logPot S := by
  cases h with
  | @retire z z' rest h1 h =>
    have hz := hS z (Multiset.mem_cons_self z rest)
    refine ⟨fun y hy => ?_, ?_⟩
    · rcases Multiset.mem_cons.1 hy with rfl | hy
      · exact h1
      · exact hS y (Multiset.mem_cons_of_mem hy)
    · have := log_retire_le (by linarith) (by linarith) h
      rw [logPot_cons, logPot_cons]
      push_cast
      linarith
  | @divide z Zs rest h1 h =>
    have hz := hS z (Multiset.mem_cons_self z rest)
    refine ⟨fun y hy => ?_, ?_⟩
    · rcases Multiset.mem_add.1 hy with hy | hy
      · exact h1 y hy
      · exact hS y (Multiset.mem_cons_of_mem hy)
    · have hpos : ∀ y ∈ Zs, 0 < y := fun y hy => by linarith [h1 y hy]
      have := Real.log_le_log (Multiset.prod_pos hpos) h
      rw [logPot_add, logPot_cons, logPot_eq_log_prod hpos]
      push_cast
      linarith
  | drop z rest =>
    have hz := Real.log_nonneg (hS z (Multiset.mem_cons_self z _))
    refine ⟨fun y hy => hS y (Multiset.mem_cons_of_mem hy), ?_⟩
    rw [logPot_cons]
    push_cast
    linarith

theorem GroupRun.pot {S T : Multiset ℝ} {r : ℕ} (h : GroupRun S T r) (hS : ∀ z ∈ S, 1 ≤ z) :
    (∀ z ∈ T, 1 ≤ z) ∧ r * Real.log (64 / 63) + logPot T ≤ logPot S := by
  induction h with
  | refl => simpa using hS
  | step hs _ ih =>
    obtain ⟨h1, h2⟩ := hs.pot hS
    obtain ⟨h3, h4⟩ := ih h1
    refine ⟨h3, ?_⟩
    push_cast
    linarith

/-- **The number of retirements.** An execution that starts from one group with
determinant `Z₀ ≥ 1` and `log Z₀ ≤ C_init n log(2n)` retires at most
`64 C_init n log(2n)` times. -/
theorem retirements_le {Z₀ Cinit : ℝ} {T : Multiset ℝ} {r n : ℕ} (h : GroupRun {Z₀} T r)
    (hZ : 1 ≤ Z₀) (hlog : Real.log Z₀ ≤ Cinit * n * Real.log (2 * n)) :
    (r : ℝ) ≤ 64 * Cinit * n * Real.log (2 * n) := by
  obtain ⟨h1, h2⟩ := h.pot (by simpa using hZ)
  have h3 := logPot_nonneg h1
  have h4 : logPot {Z₀} = Real.log Z₀ := by simp [logPot]
  have h5 : (r : ℝ) / 64 ≤ r * Real.log (64 / 63) := by
    have := mul_le_mul_of_nonneg_left log_64_63_ge (Nat.cast_nonneg (α := ℝ) r)
    linarith
  linarith

/-- The retirement fuel `⌊64 C_init n log(2n)⌋`. -/
noncomputable def retireFuel (Cinit : ℝ) (n : ℕ) : ℕ :=
  ⌊64 * Cinit * n * Real.log (2 * n)⌋₊

theorem retirements_le_fuel {Z₀ Cinit : ℝ} {T : Multiset ℝ} {r n : ℕ}
    (h : GroupRun {Z₀} T r) (hZ : 1 ≤ Z₀)
    (hlog : Real.log Z₀ ≤ Cinit * n * Real.log (2 * n)) : r ≤ retireFuel Cinit n :=
  Nat.le_floor (retirements_le h hZ hlog)

/-- **The fuel of a single group.** A group with determinant `z` that the execution has
reached after `r₁` retirements retires at most `retireFuel C_init n - r₁` more times before
it divides or terminates. Here `zs j` is its determinant after `j` of these
retirements. -/
theorem single_group_retirements_le {Z₀ Cinit z : ℝ} {rest : Multiset ℝ} {r₁ m n : ℕ}
    (hrun : GroupRun {Z₀} (z ::ₘ rest) r₁) (hZ : 1 ≤ Z₀)
    (hlog : Real.log Z₀ ≤ Cinit * n * Real.log (2 * n)) (zs : ℕ → ℝ) (h0 : zs 0 = z)
    (hone : ∀ j ≤ m, 1 ≤ zs j) (hstep : ∀ j < m, zs (j + 1) ≤ 63 / 64 * zs j) :
    r₁ + m ≤ retireFuel Cinit n := by
  have hchain : ∀ j ≤ m, GroupRun (z ::ₘ rest) (zs j ::ₘ rest) j := by
    intro j
    induction j with
    | zero => intro _; rw [h0]; exact GroupRun.refl _
    | succ j ih =>
      intro hj
      exact (ih (by omega)).trans
        (GroupRun.step (GroupStep.retire rest (hone (j + 1) hj) (hstep j hj))
          (GroupRun.refl _))
  exact retirements_le_fuel (hrun.trans (hchain m le_rfl)) hZ hlog

/-- The polynomial retirement fuel `128 C_init n²`, which does not involve logarithms. -/
def retireFuelNat (Cinit n : ℕ) : ℕ := 128 * Cinit * n ^ 2

theorem log_two_mul_le (n : ℕ) : Real.log (2 * n) ≤ 2 * n :=
  Real.log_le_self (by positivity)

theorem le_retireFuelNat {Cinit n r : ℕ} (h : (r : ℝ) ≤ 64 * Cinit * n * Real.log (2 * n)) :
    r ≤ retireFuelNat Cinit n := by
  have h1 : (64 * Cinit * n : ℝ) * Real.log (2 * n) ≤ 64 * Cinit * n * (2 * n) :=
    mul_le_mul_of_nonneg_left (log_two_mul_le n) (by positivity)
  have : (r : ℝ) ≤ (retireFuelNat Cinit n : ℕ) := by
    unfold retireFuelNat
    push_cast
    nlinarith
  exact_mod_cast this

theorem retirements_le_fuelNat {Z₀ : ℝ} {T : Multiset ℝ} {r n Cinit : ℕ}
    (h : GroupRun {Z₀} T r) (hZ : 1 ≤ Z₀)
    (hlog : Real.log Z₀ ≤ Cinit * n * Real.log (2 * n)) : r ≤ retireFuelNat Cinit n :=
  le_retireFuelNat (retirements_le h hZ hlog)

/-! ## Execution trees -/

/-- The execution of an active group of `k` buyers. A `terminal` leaf finishes the group,
and a `retire` node runs a stage that keeps the group together. A division splits the
group into positive children and `sNull` null buyers. In `divideFirst`, the first
rounding attempt succeeds, and every positive child has at most `k - s` buyers. In
`divideRestart`, the attempt succeeds after restarts with `u` final designated pairs, and
its large child `pres` (the group `C`) immediately runs the prescribed division. -/
inductive ExecTree : Type
  | terminal (k : ℕ)
  | retire (k : ℕ) (next : ExecTree)
  | divideFirst (k s sNull r : ℕ) (child : Fin r → ExecTree)
  | divideRestart (k s u sNull r : ℕ) (pres : ExecTree) (child : Fin r → ExecTree)

namespace ExecTree

/-- The number of buyers of the group at the root. -/
def size : ExecTree → ℕ
  | terminal k => k
  | retire k _ => k
  | divideFirst k .. => k
  | divideRestart k .. => k

/-- The guaranteed gap `s` of a division, i.e., every positive child has at most `k - s`
buyers. It is `0` at the other nodes. -/
def gap : ExecTree → ℕ
  | divideFirst _ s .. => s
  | divideRestart _ s .. => s
  | _ => 0

/-- Well-formedness. Every group is nonempty, a retirement keeps the group, and the sizes
of the children of a division add up correctly. In `divideRestart`, the child `C` has more
than `k/2` buyers and immediately divides with gap `s_C > 3u/8`. -/
def WF : ExecTree → Prop
  | terminal k => 1 ≤ k
  | retire k next => next.size = k ∧ next.WF
  | divideFirst k s sNull _ child =>
      1 ≤ s ∧ s < k ∧ ∑ i, (child i).size + sNull = k ∧
        ∀ i, (child i).size ≤ k - s ∧ (child i).WF
  | divideRestart k s u sNull _ pres child =>
      1 ≤ s ∧ s < k ∧ pres.size + ∑ i, (child i).size + sNull = k ∧
        pres.size ≤ k - s ∧ k < 2 * pres.size ∧ 3 * u < 8 * pres.gap ∧ pres.WF ∧
        ∀ i, (child i).size ≤ k - s ∧ (child i).WF

/-- The sum of `f` over all nodes of the tree. -/
def nodeSum {M : Type*} [AddCommMonoid M] (f : ExecTree → M) : ExecTree → M
  | t@(terminal _) => f t
  | t@(retire _ next) => f t + nodeSum f next
  | t@(divideFirst _ _ _ _ child) => f t + ∑ i, nodeSum f (child i)
  | t@(divideRestart _ _ _ _ _ pres child) => f t + nodeSum f pres + ∑ i, nodeSum f (child i)

/-- `P` holds at every node of the tree. -/
def AllNodes (P : ExecTree → Prop) : ExecTree → Prop
  | t@(terminal _) => P t
  | t@(retire _ next) => P t ∧ AllNodes P next
  | t@(divideFirst _ _ _ _ child) => P t ∧ ∀ i, AllNodes P (child i)
  | t@(divideRestart _ _ _ _ _ pres child) => P t ∧ AllNodes P pres ∧ ∀ i, AllNodes P (child i)

def leafInd : ExecTree → ℕ
  | terminal _ => 1
  | _ => 0

def retInd : ExecTree → ℕ
  | retire .. => 1
  | _ => 0

def divInd : ExecTree → ℕ
  | divideFirst .. => 1
  | divideRestart .. => 1
  | _ => 0

def numLeaves (t : ExecTree) : ℕ := t.nodeSum leafInd
def numRetire (t : ExecTree) : ℕ := t.nodeSum retInd
def numDiv (t : ExecTree) : ℕ := t.nodeSum divInd
def numNodes (t : ExecTree) : ℕ := t.nodeSum fun _ => 1

/-- The guaranteed decrease `k² s` of the cubic potential at a division. -/
def rootDrop (t : ExecTree) : ℕ := t.size ^ 2 * t.gap

/-- The sum of the guaranteed decreases over all divisions. -/
def dropSum (t : ExecTree) : ℕ := t.nodeSum rootDrop

/-- The rounding work of a division, measured in units of `C_round log(2n)` queries,
namely `k² (s + 1)` after a first success and `k² u` after restarts. -/
def charge : ExecTree → ℕ
  | divideFirst k s .. => k ^ 2 * (s + 1)
  | divideRestart k _ u .. => k ^ 2 * u
  | _ => 0

def chargeSum (t : ExecTree) : ℕ := t.nodeSum charge

/-! ### Sums over the nodes -/

theorem nodeSum_add {M : Type*} [AddCommMonoid M] (f g : ExecTree → M) (t : ExecTree) :
    t.nodeSum (fun v => f v + g v) = t.nodeSum f + t.nodeSum g := by
  induction t with
  | terminal k => simp [nodeSum]
  | retire k nx ih => simp only [nodeSum, ih]; abel
  | divideFirst k s sn r ch ih => simp only [nodeSum, ih, Finset.sum_add_distrib]; abel
  | divideRestart k s u sn r p ch ihp ih =>
    simp only [nodeSum, ih, ihp, Finset.sum_add_distrib]; abel

theorem nodeSum_mul_left {R : Type*} [NonUnitalNonAssocSemiring R] (c : R) (f : ExecTree → R)
    (t : ExecTree) : t.nodeSum (fun v => c * f v) = c * t.nodeSum f := by
  induction t with
  | terminal k => simp [nodeSum]
  | retire k nx ih => simp only [nodeSum, ih, mul_add]
  | divideFirst k s sn r ch ih => simp only [nodeSum, ih, mul_add, Finset.mul_sum]
  | divideRestart k s u sn r p ch ihp ih => simp only [nodeSum, ih, ihp, mul_add, Finset.mul_sum]

theorem nodeSum_natCast (f : ExecTree → ℕ) (t : ExecTree) :
    t.nodeSum (fun v => (f v : ℝ)) = ((t.nodeSum f : ℕ) : ℝ) := by
  induction t with
  | terminal k => simp [nodeSum]
  | retire k nx ih => simp [nodeSum, ih]
  | divideFirst k s sn r ch ih => simp [nodeSum, ih]
  | divideRestart k s u sn r p ch ihp ih => simp [nodeSum, ih, ihp]

theorem nodeSum_mono {M : Type*} [AddCommMonoid M] [PartialOrder M] [IsOrderedAddMonoid M]
    {f g : ExecTree → M} {t : ExecTree} (h : t.AllNodes fun v => f v ≤ g v) :
    t.nodeSum f ≤ t.nodeSum g := by
  induction t with
  | terminal k => exact h
  | retire k nx ih => exact add_le_add h.1 (ih h.2)
  | divideFirst k s sn r ch ih =>
    exact add_le_add h.1 (Finset.sum_le_sum fun i _ => ih i (h.2 i))
  | divideRestart k s u sn r p ch ihp ih =>
    exact add_le_add (add_le_add h.1 (ihp h.2.1)) (Finset.sum_le_sum fun i _ => ih i (h.2.2 i))

theorem AllNodes.mono₂ {P Q R : ExecTree → Prop} {t : ExecTree} (hP : t.AllNodes P)
    (hQ : t.AllNodes Q) (h : ∀ v, P v → Q v → R v) : t.AllNodes R := by
  induction t with
  | terminal k => exact h _ hP hQ
  | retire k nx ih => exact ⟨h _ hP.1 hQ.1, ih hP.2 hQ.2⟩
  | divideFirst k s sn r ch ih => exact ⟨h _ hP.1 hQ.1, fun i => ih i (hP.2 i) (hQ.2 i)⟩
  | divideRestart k s u sn r p ch ihp ih =>
    exact ⟨h _ hP.1 hQ.1, ihp hP.2.1 hQ.2.1, fun i => ih i (hP.2.2 i) (hQ.2.2 i)⟩

theorem numNodes_eq (t : ExecTree) : t.numNodes = t.numLeaves + t.numRetire + t.numDiv := by
  have h : (fun _ : ExecTree => (1 : ℕ)) = fun v => (leafInd v + retInd v) + divInd v := by
    funext v; cases v <;> rfl
  rw [numNodes, h, nodeSum_add, nodeSum_add]
  rfl

/-! ### Counting the nodes -/

theorem WF.size_pos {t : ExecTree} (h : t.WF) : 1 ≤ t.size := by
  cases t with
  | terminal k => exact h
  | retire k nx =>
    simp only [WF] at h
    show 1 ≤ k
    rw [← h.1]
    exact h.2.size_pos
  | divideFirst k s sn r ch =>
    simp only [WF] at h
    show 1 ≤ k
    omega
  | divideRestart k s u sn r p ch =>
    simp only [WF] at h
    show 1 ≤ k
    omega

/-- Every node of a well-formed tree has at most as many buyers as the root. -/
theorem allNodes_size_le {t : ExecTree} {n : ℕ} (h : t.WF) (hn : t.size ≤ n) :
    t.AllNodes fun v => v.size ≤ n := by
  induction t with
  | terminal k => exact hn
  | retire k nx ih =>
    simp only [WF] at h
    change k ≤ n at hn
    exact ⟨hn, ih h.2 (by omega)⟩
  | divideFirst k s sn r ch ih =>
    simp only [WF] at h
    change k ≤ n at hn
    exact ⟨hn, fun i => ih i (h.2.2.2 i).2 (by have := (h.2.2.2 i).1; omega)⟩
  | divideRestart k s u sn r p ch ihp ih =>
    simp only [WF] at h
    change k ≤ n at hn
    obtain ⟨_, _, _, hp, _, _, hpw, hc⟩ := h
    exact ⟨hn, ihp hpw (by omega), fun i => ih i (hc i).2 (by have := (hc i).1; omega)⟩

theorem numDiv_add_one_le {t : ExecTree} (h : t.WF) : t.numDiv + 1 ≤ t.size := by
  induction t with
  | terminal k => exact h
  | retire k nx ih =>
    simp only [WF] at h
    have := ih h.2
    show 0 + nx.numDiv + 1 ≤ k
    omega
  | divideFirst k s sn r ch ih =>
    simp only [WF] at h
    obtain ⟨hs1, hsk, hsum, hc⟩ := h
    have hle : ∑ i, ((ch i).numDiv + 1) ≤ ∑ i, (ch i).size :=
      Finset.sum_le_sum fun i _ => ih i (hc i).2
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, mul_one] at hle
    show 1 + ∑ i, (ch i).numDiv + 1 ≤ k
    rcases Nat.lt_or_ge r 2 with hr | hr
    · interval_cases r
      · simp only [Finset.univ_eq_empty, Finset.sum_empty] at hsum ⊢
        omega
      · have := (hc 0).1
        simp only [Fin.sum_univ_one] at hle hsum ⊢
        omega
    · omega
  | divideRestart k s u sn r p ch ihp ih =>
    simp only [WF] at h
    obtain ⟨hs1, hsk, hsum, hp, -, -, hpw, hc⟩ := h
    have hle : ∑ i, ((ch i).numDiv + 1) ≤ ∑ i, (ch i).size :=
      Finset.sum_le_sum fun i _ => ih i (hc i).2
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, mul_one] at hle
    have := ihp hpw
    show 1 + p.numDiv + ∑ i, (ch i).numDiv + 1 ≤ k
    rcases Nat.eq_zero_or_pos r with hr | hr
    · subst hr
      simp only [Finset.univ_eq_empty, Finset.sum_empty] at hsum ⊢
      omega
    · omega

/-- **At most `n - 1` divisions.** -/
theorem numDiv_le {t : ExecTree} {n : ℕ} (h : t.WF) (hn : t.size ≤ n) : t.numDiv ≤ n - 1 := by
  have := numDiv_add_one_le h
  omega

theorem numLeaves_le_size {t : ExecTree} (h : t.WF) : t.numLeaves ≤ t.size := by
  induction t with
  | terminal k => exact h
  | retire k nx ih =>
    simp only [WF] at h
    have := ih h.2
    show 0 + nx.numLeaves ≤ k
    omega
  | divideFirst k s sn r ch ih =>
    simp only [WF] at h
    have hle : ∑ i, (ch i).numLeaves ≤ ∑ i, (ch i).size :=
      Finset.sum_le_sum fun i _ => ih i (h.2.2.2 i).2
    show 0 + ∑ i, (ch i).numLeaves ≤ k
    omega
  | divideRestart k s u sn r p ch ihp ih =>
    simp only [WF] at h
    have hle : ∑ i, (ch i).numLeaves ≤ ∑ i, (ch i).size :=
      Finset.sum_le_sum fun i _ => ih i (h.2.2.2.2.2.2.2 i).2
    have := ihp h.2.2.2.2.2.2.1
    show 0 + p.numLeaves + ∑ i, (ch i).numLeaves ≤ k
    omega

/-- **At most `n` terminal leaves.** -/
theorem numLeaves_le {t : ExecTree} {n : ℕ} (h : t.WF) (hn : t.size ≤ n) :
    t.numLeaves ≤ n :=
  (numLeaves_le_size h).trans hn

/-! ### The cubic potential on the tree -/

/-- **The decreases sum to at most `n³`.** -/
theorem dropSum_le {t : ExecTree} (h : t.WF) : t.dropSum ≤ t.size ^ 3 := by
  induction t with
  | terminal k => show k ^ 2 * 0 ≤ k ^ 3; simp
  | retire k nx ih =>
    simp only [WF] at h
    have := ih h.2
    rw [h.1] at this
    show k ^ 2 * 0 + nx.dropSum ≤ k ^ 3
    omega
  | divideFirst k s sn r ch ih =>
    simp only [WF] at h
    obtain ⟨_, hsk, hsum, hc⟩ := h
    have hle : ∑ i, (ch i).dropSum ≤ ∑ i, (ch i).size ^ 3 :=
      Finset.sum_le_sum fun i _ => ih i (hc i).2
    have hcube := sum_cube_le Finset.univ (fun i => (ch i).size) (k - s) fun i _ => (hc i).1
    have hX : ∑ i, (ch i).size ^ 3 ≤ (k - s) ^ 2 * k :=
      hcube.trans (Nat.mul_le_mul_left _ (by omega))
    have := cube_drop_of_le hsk.le hX
    show k ^ 2 * s + ∑ i, (ch i).dropSum ≤ k ^ 3
    omega
  | divideRestart k s u sn r p ch ihp ih =>
    simp only [WF] at h
    obtain ⟨_, hsk, hsum, hp, -, -, hpw, hc⟩ := h
    have hle : ∑ i, (ch i).dropSum ≤ ∑ i, (ch i).size ^ 3 :=
      Finset.sum_le_sum fun i _ => ih i (hc i).2
    have hpd := ihp hpw
    have hcube := sum_cube_le Finset.univ (fun i => (ch i).size) (k - s) fun i _ => (hc i).1
    have hpc := pow_three_le _ _ hp
    have hX : p.size ^ 3 + ∑ i, (ch i).size ^ 3 ≤ (k - s) ^ 2 * k :=
      calc p.size ^ 3 + ∑ i, (ch i).size ^ 3
          ≤ (k - s) ^ 2 * p.size + (k - s) ^ 2 * ∑ i, (ch i).size := Nat.add_le_add hpc hcube
        _ = (k - s) ^ 2 * (p.size + ∑ i, (ch i).size) := by ring
        _ ≤ (k - s) ^ 2 * k := Nat.mul_le_mul_left _ (by omega)
    have := cube_drop_of_le hsk.le hX
    show k ^ 2 * s + p.dropSum + ∑ i, (ch i).dropSum ≤ k ^ 3
    omega

/-- **The charging.** Each first success is paid by its own decrease, and each division with
restarts by the decrease of the prescribed division of `C`. Every division pays for at most
its own first attempt and the work of its immediate parent. -/
theorem charge_le {t : ExecTree} (h : t.WF) :
    3 * t.chargeSum + 32 * t.rootDrop ≤ 38 * t.dropSum := by
  induction t with
  | terminal k => show 3 * 0 + 32 * (k ^ 2 * 0) ≤ 38 * (k ^ 2 * 0); simp
  | retire k nx ih =>
    simp only [WF] at h
    have := ih h.2
    show 3 * (0 + nx.chargeSum) + 32 * (k ^ 2 * 0) ≤ 38 * (k ^ 2 * 0 + nx.dropSum)
    omega
  | divideFirst k s sn r ch ih =>
    simp only [WF] at h
    obtain ⟨hs1, -, -, hc⟩ := h
    have hle : ∑ i, 3 * (ch i).chargeSum ≤ ∑ i, 38 * (ch i).dropSum :=
      Finset.sum_le_sum fun i _ => by have := ih i (hc i).2; omega
    rw [← Finset.mul_sum, ← Finset.mul_sum] at hle
    have hks : k ^ 2 ≤ k ^ 2 * s := Nat.le_mul_of_pos_right _ hs1
    show 3 * (k ^ 2 * (s + 1) + ∑ i, (ch i).chargeSum) + 32 * (k ^ 2 * s) ≤
      38 * (k ^ 2 * s + ∑ i, (ch i).dropSum)
    nlinarith
  | divideRestart k s u sn r p ch ihp ih =>
    simp only [WF] at h
    obtain ⟨-, -, -, -, hkp, hu, hpw, hc⟩ := h
    have hle : ∑ i, 3 * (ch i).chargeSum ≤ ∑ i, 38 * (ch i).dropSum :=
      Finset.sum_le_sum fun i _ => by have := ih i (hc i).2; omega
    rw [← Finset.mul_sum, ← Finset.mul_sum] at hle
    have hp : 3 * p.chargeSum + 32 * (p.size ^ 2 * p.gap) ≤ 38 * p.dropSum := ihp hpw
    have hk : k ^ 2 ≤ 4 * p.size ^ 2 :=
      calc k ^ 2 ≤ (2 * p.size) ^ 2 := Nat.pow_le_pow_left hkp.le 2
        _ = 4 * p.size ^ 2 := by ring
    have hku : 3 * (k ^ 2 * u) ≤ 32 * (p.size ^ 2 * p.gap) :=
      calc 3 * (k ^ 2 * u) = k ^ 2 * (3 * u) := by ring
        _ ≤ (4 * p.size ^ 2) * (8 * p.gap) := Nat.mul_le_mul hk hu.le
        _ = 32 * (p.size ^ 2 * p.gap) := by ring
    show 3 * (k ^ 2 * u + p.chargeSum + ∑ i, (ch i).chargeSum) + 32 * (k ^ 2 * s) ≤
      38 * (k ^ 2 * s + p.dropSum + ∑ i, (ch i).dropSum)
    nlinarith

/-- **The rounding work of all divisions** is at most `13 n³` units of `C_round log(2n)`. -/
theorem chargeSum_le {t : ExecTree} {n : ℕ} (h : t.WF) (hn : t.size ≤ n) :
    t.chargeSum ≤ 13 * n ^ 3 := by
  have h1 := charge_le h
  have h2 := dropSum_le h
  have h3 : t.size ^ 3 ≤ n ^ 3 := Nat.pow_le_pow_left hn 3
  omega

/-! ### The log-determinant potential on the tree -/

/-- The tree `t` runs from a group with determinant `Z`. A terminal group has `Z ≥ 1`, a
retirement leaves at most `63/64` of the determinant, and a division factors the
determinant that remains after the crossing edges are deleted. -/
inductive RunsFrom : ExecTree → ℝ → Prop
  | terminal {k : ℕ} {Z : ℝ} : 1 ≤ Z → RunsFrom (terminal k) Z
  | retire {k : ℕ} {next : ExecTree} {Z Z' : ℝ} :
      Z' ≤ 63 / 64 * Z → RunsFrom next Z' → RunsFrom (retire k next) Z
  | divideFirst {k s sNull r : ℕ} {child : Fin r → ExecTree} {Z : ℝ} (Zc : Fin r → ℝ) :
      ∏ i, Zc i ≤ Z → (∀ i, RunsFrom (child i) (Zc i)) →
        RunsFrom (divideFirst k s sNull r child) Z
  | divideRestart {k s u sNull r : ℕ} {pres : ExecTree} {child : Fin r → ExecTree} {Z : ℝ}
      (ZP : ℝ) (Zc : Fin r → ℝ) : ZP * ∏ i, Zc i ≤ Z → RunsFrom pres ZP →
        (∀ i, RunsFrom (child i) (Zc i)) → RunsFrom (divideRestart k s u sNull r pres child) Z

theorem RunsFrom.pot {t : ExecTree} {Z : ℝ} (h : t.RunsFrom Z) :
    1 ≤ Z ∧ (t.numRetire : ℝ) * Real.log (64 / 63) ≤ Real.log Z := by
  have hc := log_64_63_pos
  induction h with
  | terminal hZ =>
    exact ⟨hZ, by simpa [numRetire, nodeSum, retInd] using Real.log_nonneg hZ⟩
  | @retire k next Z Z' hle _ ih =>
    obtain ⟨h1, h2⟩ := ih
    have hZ : 1 ≤ Z := by linarith
    have := log_retire_le (by linarith) (by linarith) hle
    refine ⟨hZ, ?_⟩
    simp only [numRetire, nodeSum, retInd] at h2 ⊢
    push_cast
    linarith
  | @divideFirst k s sNull r child Z Zc hprod _ ih =>
    have h1 : ∀ i, 1 ≤ Zc i := fun i => (ih i).1
    have hpos : ∀ i ∈ Finset.univ, Zc i ≠ 0 := fun i _ => by linarith [h1 i]
    have hP1 : 1 ≤ ∏ i, Zc i := Finset.one_le_prod₀ fun i _ => h1 i
    refine ⟨hP1.trans hprod, ?_⟩
    have hlog := Real.log_le_log (by linarith) hprod
    rw [Real.log_prod hpos] at hlog
    have hsum : ∑ i, ((child i).numRetire : ℝ) * Real.log (64 / 63) ≤ ∑ i, Real.log (Zc i) :=
      Finset.sum_le_sum fun i _ => (ih i).2
    rw [← Finset.sum_mul] at hsum
    simp only [numRetire, nodeSum, retInd] at hsum ⊢
    push_cast
    linarith
  | @divideRestart k s u sNull r pres child Z ZP Zc hprod _ _ ihp ih =>
    have h1 : ∀ i, 1 ≤ Zc i := fun i => (ih i).1
    have hpos : ∀ i ∈ Finset.univ, Zc i ≠ 0 := fun i _ => by linarith [h1 i]
    have hP1 : 1 ≤ ∏ i, Zc i := Finset.one_le_prod₀ fun i _ => h1 i
    obtain ⟨hZP, hlogP⟩ := ihp
    have hprod1 : 1 ≤ ZP * ∏ i, Zc i := one_le_mul_of_one_le_of_one_le hZP hP1
    refine ⟨hprod1.trans hprod, ?_⟩
    have hlog := Real.log_le_log (by linarith) hprod
    rw [Real.log_mul (by linarith) (by linarith), Real.log_prod hpos] at hlog
    have hsum : ∑ i, ((child i).numRetire : ℝ) * Real.log (64 / 63) ≤ ∑ i, Real.log (Zc i) :=
      Finset.sum_le_sum fun i _ => (ih i).2
    rw [← Finset.sum_mul] at hsum
    simp only [numRetire, nodeSum, retInd] at hsum hlogP ⊢
    push_cast
    linarith

/-- **The number of retirements in a tree** is at most `64 C_init n log(2n)`. -/
theorem numRetire_le {t : ExecTree} {Z₀ Cinit : ℝ} {n : ℕ} (h : t.RunsFrom Z₀)
    (hlog : Real.log Z₀ ≤ Cinit * n * Real.log (2 * n)) :
    (t.numRetire : ℝ) ≤ 64 * Cinit * n * Real.log (2 * n) := by
  have h1 := (h.pot).2
  have h2 : (t.numRetire : ℝ) / 64 ≤ t.numRetire * Real.log (64 / 63) := by
    have := mul_le_mul_of_nonneg_left log_64_63_ge (Nat.cast_nonneg (α := ℝ) t.numRetire)
    linarith
  linarith

/-! ### The total cost -/

/-- The bound on the queries of the root operation of `t`, with `L = log(2n)`. -/
noncomputable def queryBound (Cterm Cstage Cround : ℕ) (L : ℝ) : ExecTree → ℝ
  | terminal k => Cterm * (k : ℝ) ^ 2
  | retire k _ => Cstage * (k : ℝ) ^ 2
  | divideFirst k s .. => Cstage * (k : ℝ) ^ 2 + Cround * ((k : ℝ) ^ 2 * (s + 1)) * L
  | divideRestart k _ u .. => Cstage * (k : ℝ) ^ 2 + Cround * ((k : ℝ) ^ 2 * u) * L

/-- The bound on the exact operations of the root operation of `t`. -/
def opsBound (Aterm Astage Adiv n d₀ : ℕ) : ExecTree → ℕ
  | terminal _ => Aterm * n ^ d₀
  | retire .. => Astage * n ^ d₀
  | divideFirst .. => Adiv * n ^ d₀
  | divideRestart .. => Adiv * n ^ d₀

/-- The constant of the query bound. -/
def queryConst (Csetup Cterm Cstage Cround Cret : ℕ) : ℕ :=
  2 * Csetup + 2 * Cterm + 2 * Cstage + Cstage * Cret + 13 * Cround

/-- The constant of the bound on the exact operations. -/
def opsConst (Asetup Aterm Astage Adiv Cret : ℕ) : ℕ :=
  Asetup + Aterm + Adiv + 2 * Astage * Cret

theorem one_le_two_mul_log {n : ℕ} (hn : 1 ≤ n) : 1 ≤ 2 * Real.log (2 * n) := by
  have h1 : Real.log 2 ≤ Real.log (2 * n) :=
    Real.log_le_log (by norm_num) (by
      have : (1 : ℝ) ≤ n := by exact_mod_cast hn
      linarith)
  have := Real.log_two_gt_d9
  linarith

theorem numRetire_le_sq {t : ExecTree} {n Cret : ℕ}
    (h : (t.numRetire : ℝ) ≤ Cret * n * Real.log (2 * n)) : t.numRetire ≤ 2 * Cret * n ^ 2 := by
  have h1 : (Cret * n : ℝ) * Real.log (2 * n) ≤ Cret * n * (2 * n) :=
    mul_le_mul_of_nonneg_left (log_two_mul_le n) (by positivity)
  have : (t.numRetire : ℝ) ≤ ((2 * Cret * n ^ 2 : ℕ) : ℝ) := by
    push_cast
    nlinarith
  exact_mod_cast this

/-- **The number of nodes**, i.e., of terminal calls, divisions and retirements, is
`O(n²)`. -/
theorem numNodes_le {t : ExecTree} {n Cret : ℕ} (h : t.WF) (hn : t.size ≤ n) (hn1 : 1 ≤ n)
    (hret : (t.numRetire : ℝ) ≤ Cret * n * Real.log (2 * n)) :
    t.numNodes ≤ (2 + 2 * Cret) * n ^ 2 := by
  have h1 := numLeaves_le h hn
  have h2 := numDiv_le h hn
  have h3 := numRetire_le_sq hret
  have h2' : t.numDiv ≤ n := by omega
  have h4 : n ≤ n ^ 2 := by nlinarith
  rw [numNodes_eq]
  linarith

/-- **The total number of queries** is at most `C n³ log(2n)`, with the explicit constant
`queryConst`. -/
theorem total_queries_le {n : ℕ} (hn1 : 1 ≤ n) {t : ExecTree} (h : t.WF) (hn : t.size ≤ n)
    (Csetup Cterm Cstage Cround Cret : ℕ) (setup : ℝ) (cost : ExecTree → ℝ)
    (hsetup : setup ≤ Csetup * n)
    (hcost : t.AllNodes fun v => cost v ≤ queryBound Cterm Cstage Cround (Real.log (2 * n)) v)
    (hret : (t.numRetire : ℝ) ≤ Cret * n * Real.log (2 * n)) :
    setup + t.nodeSum cost ≤
      queryConst Csetup Cterm Cstage Cround Cret * (n : ℝ) ^ 3 * Real.log (2 * n) := by
  set L := Real.log (2 * n)
  have hL : 1 ≤ 2 * L := one_le_two_mul_log hn1
  have hn1' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  -- the pointwise bound by node kind
  have hpt : t.AllNodes fun v => cost v ≤
      (Cterm * (n : ℝ) ^ 2) * (leafInd v : ℝ) +
        (Cstage * (n : ℝ) ^ 2) * ((retInd v + divInd v : ℕ) : ℝ) +
          (Cround * L) * (charge v : ℝ) := by
    refine hcost.mono₂ (allNodes_size_le h hn) fun v hv hs => hv.trans ?_
    cases v with
    | terminal k =>
      simp only [size] at hs
      have : (k : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 := by gcongr
      simp only [queryBound, leafInd, retInd, divInd, charge]
      push_cast
      nlinarith [(Nat.cast_nonneg Cterm : (0 : ℝ) ≤ Cterm)]
    | retire k nx =>
      simp only [size] at hs
      have : (k : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 := by gcongr
      simp only [queryBound, leafInd, retInd, divInd, charge]
      push_cast
      nlinarith [(Nat.cast_nonneg Cstage : (0 : ℝ) ≤ Cstage)]
    | divideFirst k s sn r ch =>
      simp only [size] at hs
      have : (k : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 := by gcongr
      simp only [queryBound, leafInd, retInd, divInd, charge]
      push_cast
      nlinarith [(Nat.cast_nonneg Cstage : (0 : ℝ) ≤ Cstage)]
    | divideRestart k s u sn r p ch =>
      simp only [size] at hs
      have : (k : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 := by gcongr
      simp only [queryBound, leafInd, retInd, divInd, charge]
      push_cast
      nlinarith [(Nat.cast_nonneg Cstage : (0 : ℝ) ≤ Cstage)]
  have hsum := nodeSum_mono hpt
  rw [nodeSum_add, nodeSum_add, nodeSum_mul_left, nodeSum_mul_left, nodeSum_mul_left,
    nodeSum_natCast, nodeSum_natCast, nodeSum_natCast, nodeSum_add] at hsum
  -- the counts
  have hNL : (t.numLeaves : ℝ) ≤ n := by exact_mod_cast numLeaves_le h hn
  have hND : (t.numDiv : ℝ) ≤ n := by exact_mod_cast (numDiv_le h hn).trans (Nat.sub_le n 1)
  have hCS : (t.chargeSum : ℝ) ≤ 13 * (n : ℝ) ^ 3 := by exact_mod_cast chargeSum_le h hn
  simp only [Nat.cast_add] at hsum
  change t.nodeSum cost ≤ Cterm * (n : ℝ) ^ 2 * t.numLeaves +
    Cstage * (n : ℝ) ^ 2 * ((t.numRetire : ℝ) + t.numDiv) + Cround * L * t.chargeSum at hsum
  -- collect the terms
  have hN3 : (n : ℝ) ≤ (n : ℝ) ^ 3 := by nlinarith
  have hX : (n : ℝ) ^ 3 ≤ 2 * ((n : ℝ) ^ 3 * L) := by nlinarith
  have hCs := (Nat.cast_nonneg Csetup : (0 : ℝ) ≤ Csetup)
  have hCt := (Nat.cast_nonneg Cterm : (0 : ℝ) ≤ Cterm)
  have hCst := (Nat.cast_nonneg Cstage : (0 : ℝ) ≤ Cstage)
  have hCr := (Nat.cast_nonneg Cround : (0 : ℝ) ≤ Cround)
  have hn0 : (0 : ℝ) ≤ n := by positivity
  have hL0 : 0 ≤ L := by linarith
  have e1 : (Csetup : ℝ) * n ≤ 2 * Csetup * ((n : ℝ) ^ 3 * L) := by
    nlinarith [mul_le_mul_of_nonneg_left (hN3.trans hX) hCs]
  have e2 : Cterm * (n : ℝ) ^ 2 * t.numLeaves ≤ 2 * Cterm * ((n : ℝ) ^ 3 * L) := by
    have : (n : ℝ) ^ 2 * t.numLeaves ≤ (n : ℝ) ^ 3 := by
      calc (n : ℝ) ^ 2 * t.numLeaves ≤ (n : ℝ) ^ 2 * n := by gcongr
        _ = (n : ℝ) ^ 3 := by ring
    nlinarith [mul_le_mul_of_nonneg_left (this.trans hX) hCt]
  have e3 : Cstage * (n : ℝ) ^ 2 * t.numDiv ≤ 2 * Cstage * ((n : ℝ) ^ 3 * L) := by
    have : (n : ℝ) ^ 2 * t.numDiv ≤ (n : ℝ) ^ 3 := by
      calc (n : ℝ) ^ 2 * t.numDiv ≤ (n : ℝ) ^ 2 * n := by gcongr
        _ = (n : ℝ) ^ 3 := by ring
    nlinarith [mul_le_mul_of_nonneg_left (this.trans hX) hCst]
  have e4 : Cstage * (n : ℝ) ^ 2 * t.numRetire ≤ Cstage * Cret * ((n : ℝ) ^ 3 * L) := by
    have : (n : ℝ) ^ 2 * t.numRetire ≤ (n : ℝ) ^ 2 * (Cret * n * L) := by gcongr
    nlinarith [mul_le_mul_of_nonneg_left this hCst]
  have e5 : Cround * L * t.chargeSum ≤ 13 * Cround * ((n : ℝ) ^ 3 * L) := by
    have : L * t.chargeSum ≤ L * (13 * (n : ℝ) ^ 3) := by gcongr
    nlinarith [mul_le_mul_of_nonneg_left this hCr]
  unfold queryConst
  push_cast
  linarith

/-- **The total number of exact operations** is at most `C n^(d₀+2)`, with the explicit
constant `opsConst`. -/
theorem total_ops_le {n : ℕ} (d₀ : ℕ) (hn1 : 1 ≤ n) {t : ExecTree} (h : t.WF)
    (hn : t.size ≤ n) (Asetup Aterm Astage Adiv Cret : ℕ) (setupOps : ℕ)
    (ops : ExecTree → ℕ) (hsetup : setupOps ≤ Asetup * n)
    (hops : t.AllNodes fun v => ops v ≤ opsBound Aterm Astage Adiv n d₀ v)
    (hret : (t.numRetire : ℝ) ≤ Cret * n * Real.log (2 * n)) :
    setupOps + t.nodeSum ops ≤ opsConst Asetup Aterm Astage Adiv Cret * n ^ (d₀ + 2) := by
  have hb : opsBound Aterm Astage Adiv n d₀ =
      fun v => n ^ d₀ * (Aterm * leafInd v + Astage * retInd v + Adiv * divInd v) := by
    funext v; cases v <;> simp [opsBound, leafInd, retInd, divInd] <;> ring
  have hsum := nodeSum_mono hops
  rw [hb, nodeSum_mul_left, nodeSum_add, nodeSum_add, nodeSum_mul_left, nodeSum_mul_left,
    nodeSum_mul_left] at hsum
  change t.nodeSum ops ≤ n ^ d₀ * (Aterm * t.numLeaves + Astage * t.numRetire +
    Adiv * t.numDiv) at hsum
  have hNL := numLeaves_le h hn
  have hND := (numDiv_le h hn).trans (Nat.sub_le n 1)
  have hNR := numRetire_le_sq hret
  have hp1 : n ≤ n ^ (d₀ + 2) :=
    calc n = n ^ 1 := (pow_one n).symm
      _ ≤ n ^ (d₀ + 2) := Nat.pow_le_pow_right hn1 (by omega)
  have hp2 : n ^ d₀ * n ≤ n ^ (d₀ + 2) :=
    calc n ^ d₀ * n = n ^ (d₀ + 1) := (pow_succ n d₀).symm
      _ ≤ n ^ (d₀ + 2) := Nat.pow_le_pow_right hn1 (by omega)
  have hp3 : n ^ d₀ * n ^ 2 = n ^ (d₀ + 2) := (pow_add n d₀ 2).symm
  calc setupOps + t.nodeSum ops
      ≤ Asetup * n + n ^ d₀ * (Aterm * n + Astage * (2 * Cret * n ^ 2) + Adiv * n) := by
        gcongr
        exact hsum.trans (by gcongr)
    _ = Asetup * n + Aterm * (n ^ d₀ * n) + 2 * Astage * Cret * (n ^ d₀ * n ^ 2) +
          Adiv * (n ^ d₀ * n) := by ring
    _ ≤ Asetup * n ^ (d₀ + 2) + Aterm * n ^ (d₀ + 2) + 2 * Astage * Cret * n ^ (d₀ + 2) +
          Adiv * n ^ (d₀ + 2) := by
        rw [hp3]; gcongr
    _ = opsConst Asetup Aterm Astage Adiv Cret * n ^ (d₀ + 2) := by unfold opsConst; ring

/-- **The total cost of the protocol.** The execution tree starts from a group of at most
`n` buyers whose determinant satisfies `log Z₀ ≤ C_init n log(2n)`. Then the protocol makes
`O(n³ log(2n))` queries and `O(n^(d₀+2))` exact operations, with the retirements bounded by
the log-determinant potential. -/
theorem total_cost {n : ℕ} (d₀ : ℕ) (hn1 : 1 ≤ n) {t : ExecTree} (h : t.WF)
    (hn : t.size ≤ n) {Z₀ : ℝ} (hrun : t.RunsFrom Z₀) (Cinit : ℕ)
    (hZ : Real.log Z₀ ≤ Cinit * n * Real.log (2 * n))
    (Csetup Cterm Cstage Cround : ℕ) (setup : ℝ) (cost : ExecTree → ℝ)
    (hsetup : setup ≤ Csetup * n)
    (hcost : t.AllNodes fun v => cost v ≤ queryBound Cterm Cstage Cround (Real.log (2 * n)) v)
    (Asetup Aterm Astage Adiv : ℕ) (setupOps : ℕ) (ops : ExecTree → ℕ)
    (hsetupOps : setupOps ≤ Asetup * n)
    (hops : t.AllNodes fun v => ops v ≤ opsBound Aterm Astage Adiv n d₀ v) :
    t.numDiv ≤ n - 1 ∧ t.numLeaves ≤ n ∧
      (t.numRetire : ℝ) ≤ 64 * Cinit * n * Real.log (2 * n) ∧
      setup + t.nodeSum cost ≤
        queryConst Csetup Cterm Cstage Cround (64 * Cinit) * (n : ℝ) ^ 3 * Real.log (2 * n) ∧
      setupOps + t.nodeSum ops ≤ opsConst Asetup Aterm Astage Adiv (64 * Cinit) * n ^ (d₀ + 2) := by
  have hret := numRetire_le hrun hZ
  have hret' : (t.numRetire : ℝ) ≤ ((64 * Cinit : ℕ) : ℝ) * n * Real.log (2 * n) := by
    push_cast; linarith
  exact ⟨numDiv_le h hn, numLeaves_le h hn, hret,
    total_queries_le hn1 h hn Csetup Cterm Cstage Cround _ setup cost hsetup hcost hret',
    total_ops_le d₀ hn1 h hn Asetup Aterm Astage Adiv _ setupOps ops hsetupOps hops hret'⟩

end ExecTree

end LeanAlmostCubic.Section5
