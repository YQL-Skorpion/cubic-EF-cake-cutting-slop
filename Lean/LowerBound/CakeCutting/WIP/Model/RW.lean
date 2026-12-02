import CakeCutting.Prerequisites

/-!
# The Robertson–Webb query model (shared model, owned by track T1)

Namespace `CakeCutting.Model`.  Other tracks import this file; changes are backward compatible.

## API summary

* `Valuation` — an agent's valuation, given by its **cumulative function** `V : ℝ → ℝ`
  (`V x = v([0,x])`): monotone, continuous (no atoms), `V x = 0` for `x ≤ 0`, `V x = 1` for
  `1 ≤ x` (normalized, supported on `[0,1]`).  `v.ival a b = V b - V a` is the value of `[a,b]`.
  `Valuation.uniform` is the Lebesgue (length) valuation.
* `Piece := List (ℝ × ℝ)` — a finite union of intervals `[a,b]`; `v.piece P` is its value
  (the sum over the listed intervals; meant for non-overlapping lists).
* `Allocation n` — a complete allocation to agents `Fin n` whose bundles are arbitrary finite unions
  of intervals: breakpoints `0 = pts 0 ≤ pts 1 ≤ … ≤ pts m = 1` and an owner for each of the `m`
  cells `[pts c, pts (c+1)]`.  `A.value v j` = value under `v` of the bundle of agent `j`;
  `A.share j : Piece` is the bundle as a list of intervals (`A.value_eq_piece`).
  `A.len j` is the length of the bundle (value under `uniform`).
* `Profile n := Fin n → Valuation`; `EnvyFree prof A : ∀ i j, A.value (prof i) j ≤ A.value (prof i) i`.
* `Query` — RW queries `eval a b` (answer `V b - V a`) and `cut a x` (answer: a point `y` with
  `clamp01 a ≤ y ≤ 1` and `V y = min (V a + max x 0) 1`; i.e. a point where the value of
  `[a,y]` is `x`, clipped to the feasible range; on plateaus *any* such `y` is legal).
  `LegalAnswer v q r` is the relation; `exists_legalAnswer` shows one always exists.
* `Oracle n := Fin n → Query → ℝ`; `Legal prof O` — every answer is legal for the asked agent.
* `Protocol n` — deterministic protocols as (well-founded) query trees:
  `output A` or `query i q k` (ask agent `i` query `q`, continue with `k answer`).
  `run P O : Allocation n`, `cost P O : ℕ` (number of RW queries on the path).
  `Correct P cls` : on every profile in `cls`, with every legal oracle, the output is envy-free.
* `run_congr`/`cost_congr` + `AgreesOn`: two oracles agreeing on the queries actually asked
  give the same run and cost.
* `StrictMonoOn01 v`: `V` strictly increasing on `[0,1]`; then cut answers are unique
  (`legalAnswer_unique`), so all legal oracles give the same run (`run_unique_of_strict`).
  `canonicalOracle prof` is a legal oracle for any profile (`canonicalOracle_legal`).
-/

namespace CakeCutting.Model

open Finset

/-- Clamp a real to `[0,1]`. -/
def clamp01 (x : ℝ) : ℝ := max 0 (min x 1)

lemma clamp01_mem (x : ℝ) : 0 ≤ clamp01 x ∧ clamp01 x ≤ 1 := by
  unfold clamp01; constructor
  · exact le_max_left _ _
  · exact max_le (by norm_num) (min_le_right _ _)

lemma clamp01_of_mem {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : clamp01 x = x := by
  unfold clamp01; rw [min_eq_left h1, max_eq_right h0]

/-- A normalized valuation on `[0,1]`, given by its cumulative function `V x = v([0,x])`. -/
structure Valuation where
  V : ℝ → ℝ
  mono : Monotone V
  cont : Continuous V
  zero_of_le : ∀ x, x ≤ 0 → V x = 0
  one_of_ge : ∀ x, 1 ≤ x → V x = 1

namespace Valuation

/-- Value of the interval `[a,b]`. -/
def ival (v : Valuation) (a b : ℝ) : ℝ := v.V b - v.V a

lemma V_zero (v : Valuation) : v.V 0 = 0 := v.zero_of_le 0 le_rfl
lemma V_one (v : Valuation) : v.V 1 = 1 := v.one_of_ge 1 le_rfl

lemma V_clamp01 (v : Valuation) (x : ℝ) : v.V (clamp01 x) = v.V x := by
  unfold clamp01
  rcases le_total x 0 with h | h
  · rw [v.zero_of_le x h, v.zero_of_le]; exact max_le le_rfl ((min_le_left _ _).trans h)
  · rcases le_total x 1 with h' | h'
    · rw [min_eq_left h', max_eq_right h]
    · rw [min_eq_right h', max_eq_right zero_le_one, v.one_of_ge x h', v.one_of_ge 1 le_rfl]

lemma V_nonneg (v : Valuation) (x : ℝ) : 0 ≤ v.V x := by
  rcases le_total x 0 with h | h
  · rw [v.zero_of_le x h]
  · rw [← v.V_zero]; exact v.mono h

lemma V_le_one (v : Valuation) (x : ℝ) : v.V x ≤ 1 := by
  rcases le_total x 1 with h | h
  · rw [← v.V_one]; exact v.mono h
  · rw [v.one_of_ge x h]

/-- The uniform (length) valuation. -/
noncomputable def uniform : Valuation where
  V := clamp01
  mono := fun x y h => by unfold clamp01; exact max_le_max le_rfl (min_le_min h le_rfl)
  cont := by unfold clamp01; fun_prop
  zero_of_le := fun x h => by unfold clamp01; exact max_eq_left ((min_le_left _ _).trans h)
  one_of_ge := fun x h => by unfold clamp01; rw [min_eq_right h]; norm_num

lemma uniform_V (x : ℝ) : uniform.V x = clamp01 x := rfl

/-- `V` strictly increasing on `[0,1]` (e.g. positive density). -/
def StrictMonoOn01 (v : Valuation) : Prop := StrictMonoOn v.V (Set.Icc 0 1)

end Valuation

/-- A piece: a finite union of intervals `[a,b]`, listed. -/
abbrev Piece := List (ℝ × ℝ)

/-- Value of a piece (sum over its listed intervals). -/
def Valuation.piece (v : Valuation) (P : Piece) : ℝ := (P.map fun ab => v.V ab.2 - v.V ab.1).sum

/-- A complete allocation of `[0,1]` to agents `Fin n`: breakpoints
`0 = pts 0 ≤ … ≤ pts m = 1` and an owner of each cell `[pts c, pts (c+1)]`. Every complete
allocation with bundles that are finite unions of intervals has this form. -/
structure Allocation (n : ℕ) where
  m : ℕ
  pts : Fin (m + 1) → ℝ
  mono : Monotone pts
  first : pts 0 = 0
  last : pts (Fin.last m) = 1
  owner : Fin m → Fin n

namespace Allocation

variable {n : ℕ}

/-- Value under `v` of the bundle of agent `j`. -/
def value (A : Allocation n) (v : Valuation) (j : Fin n) : ℝ :=
  ∑ c : Fin A.m, if A.owner c = j then v.V (A.pts c.succ) - v.V (A.pts c.castSucc) else 0

/-- Length of the bundle of agent `j`. -/
noncomputable def len (A : Allocation n) (j : Fin n) : ℝ := A.value Valuation.uniform j

/-- The bundle of agent `j` as a list of intervals. -/
def share (A : Allocation n) (j : Fin n) : Piece :=
  ((List.finRange A.m).filter (fun c => A.owner c = j)).map
    (fun c => (A.pts c.castSucc, A.pts c.succ))

lemma value_eq_piece (A : Allocation n) (v : Valuation) (j : Fin n) :
    A.value v j = v.piece (A.share j) := by
  unfold value Valuation.piece share
  rw [List.map_map, Finset.sum_ite, Finset.sum_const_zero, add_zero]
  rw [← List.sum_toFinset _ ((List.nodup_finRange A.m).filter _)]
  · congr 1
    ext c; simp
  -- (the list is duplicate-free)

end Allocation

/-- A profile: one valuation per agent. -/
abbrev Profile (n : ℕ) := Fin n → Valuation

/-- Envy-freeness of a complete allocation. -/
def EnvyFree {n : ℕ} (prof : Profile n) (A : Allocation n) : Prop :=
  ∀ i j : Fin n, A.value (prof i) j ≤ A.value (prof i) i

/-- Robertson–Webb queries. -/
inductive Query where
  /-- value of `[a,b]` -/
  | eval (a b : ℝ)
  /-- a point `y ≥ a` with value of `[a,y]` equal to `x` (clipped to the feasible range) -/
  | cut (a x : ℝ)

/-- Legal answers to a query under valuation `v`. -/
def LegalAnswer (v : Valuation) : Query → ℝ → Prop
  | .eval a b, r => r = v.V b - v.V a
  | .cut a x, y => clamp01 a ≤ y ∧ y ≤ 1 ∧ v.V y = min (v.V a + max x 0) 1

/-- A legal answer always exists (intermediate value theorem). -/
theorem exists_legalAnswer (v : Valuation) (q : Query) : ∃ r, LegalAnswer v q r := by
  cases q with
  | eval a b => exact ⟨_, rfl⟩
  | cut a x =>
    obtain ⟨h0, h1⟩ := clamp01_mem a
    have hlo : v.V (clamp01 a) ≤ min (v.V a + max x 0) 1 := by
      rw [v.V_clamp01]
      exact le_min (le_add_of_nonneg_right (le_max_right _ _)) (v.V_le_one a)
    have hhi : min (v.V a + max x 0) 1 ≤ v.V 1 := by rw [v.V_one]; exact min_le_right _ _
    obtain ⟨y, hy, hyv⟩ := intermediate_value_Icc h1 v.cont.continuousOn ⟨hlo, hhi⟩
    exact ⟨y, hy.1, hy.2, hyv⟩

/-- For strictly increasing `V`, legal answers are unique. -/
theorem legalAnswer_unique {v : Valuation} (hv : v.StrictMonoOn01) {q : Query} {r r' : ℝ}
    (h : LegalAnswer v q r) (h' : LegalAnswer v q r') : r = r' := by
  cases q with
  | eval a b => exact h.trans h'.symm
  | cut a x =>
    obtain ⟨h1, h2, h3⟩ := h
    obtain ⟨h1', h2', h3'⟩ := h'
    have ha := (clamp01_mem a).1
    exact hv.injOn ⟨ha.trans h1, h2⟩ ⟨ha.trans h1', h2'⟩ (h3.trans h3'.symm)

/-- Oracles: an answer for each agent and query. -/
abbrev Oracle (n : ℕ) := Fin n → Query → ℝ

/-- An oracle is legal for a profile if all its answers are legal. -/
def Legal {n : ℕ} (prof : Profile n) (O : Oracle n) : Prop :=
  ∀ i q, LegalAnswer (prof i) q (O i q)

/-- A legal oracle for any profile (chosen answers). -/
noncomputable def canonicalOracle {n : ℕ} (prof : Profile n) : Oracle n :=
  fun i q => Classical.choose (exists_legalAnswer (prof i) q)

theorem canonicalOracle_legal {n : ℕ} (prof : Profile n) : Legal prof (canonicalOracle prof) :=
  fun i q => Classical.choose_spec (exists_legalAnswer (prof i) q)

/-- Deterministic RW protocols as query trees. -/
inductive Protocol (n : ℕ) where
  | output : Allocation n → Protocol n
  | query : Fin n → Query → (ℝ → Protocol n) → Protocol n

namespace Protocol

variable {n : ℕ}

/-- The output of the protocol against an oracle. -/
def run : Protocol n → Oracle n → Allocation n
  | output A, _ => A
  | query i q k, O => run (k (O i q)) O

/-- The number of RW queries asked against an oracle. -/
def cost : Protocol n → Oracle n → ℕ
  | output _, _ => 0
  | query i q k, O => cost (k (O i q)) O + 1

/-- `O'` agrees with `O` on every query asked when running `P` against `O`. -/
def AgreesOn : Protocol n → Oracle n → Oracle n → Prop
  | output _, _, _ => True
  | query i q k, O, O' => O' i q = O i q ∧ AgreesOn (k (O i q)) O O'

theorem run_congr (P : Protocol n) (O O' : Oracle n) (h : AgreesOn P O O') :
    run P O' = run P O := by
  induction P with
  | output A => rfl
  | query i q k ih =>
    obtain ⟨h1, h2⟩ := h
    simp only [run, h1]; exact ih _ h2

theorem cost_congr (P : Protocol n) (O O' : Oracle n) (h : AgreesOn P O O') :
    cost P O' = cost P O := by
  induction P with
  | output A => rfl
  | query i q k ih =>
    obtain ⟨h1, h2⟩ := h
    simp only [cost, h1]; rw [ih _ h2]

theorem agreesOn_of_legal {prof : Profile n} (hs : ∀ i, (prof i).StrictMonoOn01)
    (P : Protocol n) (O O' : Oracle n) (hO : Legal prof O) (hO' : Legal prof O') :
    AgreesOn P O O' := by
  induction P with
  | output A => trivial
  | query i q k ih => exact ⟨legalAnswer_unique (hs i) (hO' i q) (hO i q), ih _⟩

/-- On a profile of strictly increasing valuations, all legal oracles give the same run. -/
theorem run_unique_of_strict {prof : Profile n} (hs : ∀ i, (prof i).StrictMonoOn01)
    (P : Protocol n) (O O' : Oracle n) (hO : Legal prof O) (hO' : Legal prof O') :
    run P O' = run P O ∧ cost P O' = cost P O :=
  ⟨run_congr P O O' (agreesOn_of_legal hs P O O' hO hO'),
    cost_congr P O O' (agreesOn_of_legal hs P O O' hO hO')⟩

end Protocol

/-- A protocol is correct on a class of profiles if, on every profile of the class and with every
legal oracle (any legal answers), it outputs an envy-free allocation. -/
def Correct {n : ℕ} (P : Protocol n) (cls : Set (Profile n)) : Prop :=
  ∀ prof ∈ cls, ∀ O : Oracle n, Legal prof O → EnvyFree prof (P.run O)

end CakeCutting.Model
