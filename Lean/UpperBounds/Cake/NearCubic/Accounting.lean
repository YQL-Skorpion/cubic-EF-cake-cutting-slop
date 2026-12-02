import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Certificate and query accounting for near-cubic envy-free division

This module counts finite execution trees after mandatory component splits have been
contracted. The input to a split is a product inequality for the certificate counts.
`split_count_of_restriction` obtains that inequality from a gluing construction whose
restriction recovers the chosen child certificates. No execution tree is postulated.
-/

namespace Cake.NearCubic.Accounting

open scoped BigOperators

/-- A parent certificate restricts back to the child certificates used to construct it. -/
theorem split_count_of_restriction {ι Parent : Type*} [Fintype ι] [Fintype Parent]
    {Child : ι → Type*} [∀ i, Fintype (Child i)]
    (glue : (∀ i, Child i) → Parent) (restrict : Parent → ∀ i, Child i)
    (h : Function.LeftInverse restrict glue) :
    ∏ i, Fintype.card (Child i) ≤ Fintype.card Parent := by
  classical
  simpa [Fintype.card_pi] using Fintype.card_le_of_injective glue h.injective

/-- A parent need only admit a restriction on glued certificates. -/
theorem split_count_of_glue {ι Parent : Type*} [Fintype ι] [Fintype Parent]
    {Child : ι → Type*} [∀ i, Fintype (Child i)] (glue : (∀ i, Child i) → Parent)
    (h : Function.Injective glue) : ∏ i, Fintype.card (Child i) ≤ Fintype.card Parent := by
  classical
  simpa [Fintype.card_pi] using Fintype.card_le_of_injective glue h

/-- Each of the other children uses at least one member of the parent population. -/
theorem child_add_others_le {t k : ℕ} (sizes : Fin t → ℕ) (hpos : ∀ i, 0 < sizes i)
    (htotal : ∑ i, sizes i = k) (i : Fin t) : sizes i + (t-1) ≤ k := by
  classical
  have hsum := Finset.sum_erase_add (s := Finset.univ) sizes (Finset.mem_univ i)
  have hmin : (Finset.univ.erase i).card ≤ ∑ j ∈ Finset.univ.erase i, sizes j := by
    simpa using Finset.sum_le_sum (s := Finset.univ.erase i) (f := fun _ => 1)
      (g := sizes) (fun j _ => hpos j)
  simp at hmin
  omega

/-- The cubic potential pays the whole charge `k²(t-1)` at a split, with coefficient one. -/
theorem split_cubic {t k : ℕ} (sizes : Fin t → ℕ) (hpos : ∀ i, 0 < sizes i)
    (htotal : ∑ i, sizes i = k) :
    (∑ i, (sizes i)^3) + k^2 * (t-1) ≤ k^3 := by
  have single (i : Fin t) : sizes i ^ 3 + sizes i * (k * (t-1)) ≤ sizes i * k^2 := by
    have hi := child_add_others_le sizes hpos htotal i
    have h1 : sizes i ≤ k := by omega
    have h2 : sizes i * sizes i ≤ sizes i * k := Nat.mul_le_mul_left _ h1
    have h3 := Nat.mul_le_mul_right k hi
    have h4 : sizes i^2 + k*(t-1) ≤ k^2 := by nlinarith
    simpa [Nat.mul_add, pow_succ, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using
      Nat.mul_le_mul_left (sizes i) h4
  have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ => single i)
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, htotal] at h
  simpa [pow_succ, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using h

/-- Counts accumulated by a finite run. `splitWork` is the sum of `k²(t−1)`. -/
structure Counts where
  paid : ℕ
  splits : ℕ
  leaves : ℕ
  splitWork : ℕ

def terminal : Counts := ⟨0,0,1,0⟩
def afterPaid (a : Counts) : Counts := {a with paid := a.paid + 1}
def afterSplit {t : ℕ} (k : ℕ) (a : Fin t → Counts) : Counts :=
  ⟨∑ i, (a i).paid, (∑ i, (a i).splits) + 1, ∑ i, (a i).leaves,
    (∑ i, (a i).splitWork) + k^2*(t-1)⟩

/-- `Run ρ k c a` records an elementary population of size `k` with `c` certificates.
A continuing retirement retains at most the fraction `ρ` of its certificates. Each
split partitions the population into at least two nonempty elementary descendants. -/
inductive Run (ρ : ℝ) : ℕ → ℕ → Counts → Prop
  | finish {k c : ℕ} (hk : 0 < k) (hc : 0 < c) : Run ρ k c terminal
  | pay {k c c' : ℕ} {a : Counts} (hc : 0 < c) (hc' : 0 < c')
      (shrink : (c' : ℝ) ≤ ρ * c) (rest : Run ρ k c' a) : Run ρ k c (afterPaid a)
  | split {k c t : ℕ} {sizes certs : Fin t → ℕ} {a : Fin t → Counts}
      (ht : 2 ≤ t) (hp : ∀ i, 0 < sizes i) (hc : ∀ i, 0 < certs i)
      (pop : ∑ i, sizes i = k) (counts : ∏ i, certs i ≤ c)
      (rest : ∀ i, Run ρ (sizes i) (certs i) (a i)) : Run ρ k c (afterSplit k a)

/-- The logarithmic potential drops once per paid stage and never grows on a split. -/
theorem Run.paid_bound {ρ : ℝ} (hρ : 0 < ρ) {k c : ℕ} {a : Counts} (run : Run ρ k c a) :
    (a.paid : ℝ) * (-Real.log ρ) ≤ Real.log c := by
  induction run with
  | finish hk hc => simpa [terminal] using Real.log_nonneg (show 1 ≤ (↑_ : ℝ) by exact_mod_cast hc)
  | @pay k c c' a hc hc' shrink rest ih =>
    have hs := Real.log_le_log (by exact_mod_cast hc' : (0:ℝ) < c') shrink
    rw [Real.log_mul hρ.ne' (by exact_mod_cast hc.ne' : (c:ℝ) ≠ 0)] at hs
    simp only [afterPaid, Nat.cast_add, Nat.cast_one]
    nlinarith
  | @split k c t sizes certs a ht hp hc pop counts rest ih =>
    have hp' : 0 < ∏ i, certs i := Finset.prod_pos (fun i _ => hc i)
    have hlog := Real.log_le_log (by exact_mod_cast hp' : (0:ℝ) < (∏ i, certs i : ℕ))
      (by exact_mod_cast counts : ((∏ i, certs i : ℕ) : ℝ) ≤ c)
    have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ => ih i)
    rw [← Finset.sum_mul] at hs
    push_cast at hlog
    rw [Real.log_prod (fun i _ => by exact_mod_cast (hc i).ne')] at hlog
    simpa [afterSplit, Nat.cast_sum] using hs.trans hlog

/-- Terminal calls partition the buyers, and at most one fewer split calls occur. -/
theorem Run.population_bound {ρ : ℝ} {k c : ℕ} {a : Counts} (run : Run ρ k c a) :
    a.leaves ≤ k ∧ a.splits + 1 ≤ a.leaves := by
  induction run with
  | finish hk hc => simp [terminal]; omega
  | pay hc hc' shrink rest ih => exact ih
  | @split k c t sizes certs a ht hp hc pop counts rest ih =>
    have hl := Finset.sum_le_sum (s := Finset.univ) (fun i _ => (ih i).1)
    have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ => (ih i).2)
    rw [pop] at hl
    simpa [afterSplit] using And.intro hl (show (∑ i, (a i).splits) + 1 + 1 ≤ ∑ i, (a i).leaves by
      simpa [Finset.sum_add_distrib] using
        (show (∑ i, (a i).splits) + 1 + 1 ≤ ∑ i, (a i).leaves by
          simp [Finset.sum_add_distrib] at hs; omega))

/-- All size-dependent split fees telescope over the entire arbitrary recursion. -/
theorem Run.split_work_bound {ρ : ℝ} {k c : ℕ} {a : Counts} (run : Run ρ k c a) :
    a.splitWork ≤ k^3 := by
  induction run with
  | finish hk hc => simp [terminal]
  | pay hc hc' shrink rest ih => exact ih
  | @split k c t sizes certs a ht hp hc pop counts rest ih =>
    exact (Nat.add_le_add_right (Finset.sum_le_sum (s := Finset.univ) (fun i _ => ih i)) _).trans
      (split_cubic sizes hp pop)

/-- Enumerate a small finite set with optional padding. No ordering of its elements is required. -/
private noncomputable def slots {α : Type*} (s : Finset α) (n : ℕ) (i : Fin n) : Option α :=
  if hi : i.val < s.card then some (((Fintype.equivFin s).symm ⟨i.val, by simpa using hi⟩).val)
  else none

private theorem slots_cover {α : Type*} (s : Finset α) {n : ℕ} (hs : s.card ≤ n) (x : α) :
    x ∈ s ↔ ∃ i : Fin n, slots s n i = some x := by
  classical
  constructor
  · intro hx
    let z := Fintype.equivFin s ⟨x,hx⟩
    have hz : z.val < s.card := by simpa using z.isLt
    refine ⟨⟨z.val, lt_of_lt_of_le hz hs⟩, ?_⟩
    simp [slots, hz, z]
  · rintro ⟨i,hi⟩
    unfold slots at hi
    split at hi
    · rename_i hl
      have eq := Option.some.inj hi
      rw [← eq]
      exact Subtype.property _
    · contradiction

/-- Count any family whose certificates are *determined* by a matching and a small set
of marked edges. This also bounds proper subfamilies satisfying graph constraints. -/
theorem certificate_count_bound {Cert : Type*} [Fintype Cert] {k : ℕ} (hk : 0 < k)
    (matching : Cert → Fin k → Fin k) (extra : Cert → Finset (Fin k × Fin k))
    (determined : ∀ x y, matching x = matching y → extra x = extra y → x = y)
    (size : ∀ x, (extra x).card ≤ 2*k) :
    Fintype.card Cert ≤ (2*k)^(5*k) := by
  classical
  let encode (c : Cert) : (Fin k → Fin k) × (Fin (2*k) → Option (Fin k × Fin k)) :=
    (matching c, slots (extra c) (2*k))
  have hi : Function.Injective encode := by
    intro x y h
    apply determined x y (congrArg Prod.fst h)
    ext e
    rw [slots_cover (extra x) (size x) e, slots_cover (extra y) (size y) e]
    rw [show slots (extra x) (2*k) = slots (extra y) (2*k) from congrArg Prod.snd h]
  have enc := Fintype.card_le_of_injective encode hi
  have h1 : k^k ≤ (2*k)^k := Nat.pow_le_pow_left (by omega) _
  have h2 : (k*k+1)^(2*k) ≤ ((2*k)^2)^(2*k) := Nat.pow_le_pow_left (by nlinarith) _
  calc
    Fintype.card Cert ≤ k^k * (k*k+1)^(2*k) := by simpa [Fintype.card_option] using enc
    _ ≤ (2*k)^k * ((2*k)^2)^(2*k) := Nat.mul_le_mul h1 h2
    _ = (2*k)^(5*k) := by rw [← pow_mul, ← pow_add]; congr 1; omega

/-- Real logarithmic bound from the elementary combinatorial encoding, using the same binary
logarithm as the discrete query bound. -/
theorem log_certificate_budget {n c : ℕ} (hn : 0 < n) (hc : 0 < c)
    (bound : c ≤ (2*n)^(5*n)) : Real.log c ≤ 10 * n * (1 + (n.log2 : ℝ)) := by
  have hlog := Real.log_le_log (by exact_mod_cast hc : (0:ℝ) < c)
    (by exact_mod_cast bound : (c:ℝ) ≤ (2*(n:ℝ))^(5*n))
  rw [Real.log_pow] at hlog
  have hbase : n < 2^(n.log2+1) := Nat.lt_log2_self
  have hpow : (2 : ℝ) * n ≤ 2^(n.log2+2) := by
    exact_mod_cast (show 2*n ≤ 2^(n.log2+2) by
      rw [show n.log2+2 = (n.log2+1)+1 by omega, pow_succ]; omega)
  have hb := Real.log_le_log (by positivity : 0 < (2:ℝ)*n) hpow
  rw [Real.log_pow] at hb
  have ht : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have ha : ((n.log2+2:ℕ):ℝ)*Real.log 2 ≤ (n.log2+2:ℕ) :=
    mul_le_of_le_one_right (by positivity) ht
  push_cast at hlog hb ha
  have hz := mul_le_mul_of_nonneg_left (hb.trans ha) (show (0:ℝ) ≤ 5*n by positivity)
  have hnn : 0 ≤ (n:ℝ)*(n.log2:ℝ) := by positivity
  nlinarith

/-- Explicit global cost bound. The local charging model allows one base charge per stage
and extra normalized split cost already charged by the cubic telescope. -/
theorem Run.query_bound {ρ base fee Q : ℝ} {n c : ℕ} {a : Counts}
    (hρ : 0 < ρ) (hlt : ρ < 1) (hb : 0 ≤ base) (hf : 0 ≤ fee)
    (hn : 0 < n) (hc : 0 < c) (enc : c ≤ (2*n)^(5*n)) (run : Run ρ n c a)
    (charge : Q ≤ base * (n:ℝ)^2 * (a.paid + (a.splits:ℝ) + a.leaves) +
      fee * (1 + (n.log2:ℝ))^2 * a.splitWork) :
    Q ≤ (base * (10 / (-Real.log ρ) + 2) + fee) * (n:ℝ)^3 * (1 + (n.log2:ℝ))^2 := by
  let L : ℝ := 1 + (n.log2:ℝ)
  have hL : 1 ≤ L := by dsimp [L]; linarith [Nat.cast_nonneg n.log2 (α := ℝ)]
  have hd : 0 < - Real.log ρ := neg_pos.mpr (Real.log_neg hρ hlt)
  have hp := (run.paid_bound hρ).trans (log_certificate_budget hn hc enc)
  have hpaid : (a.paid:ℝ) ≤ (10/(-Real.log ρ)) * n * L := by
    have h := (le_div_iff₀ hd).mpr hp
    calc
      (a.paid:ℝ) ≤ 10*n*(1+(n.log2:ℝ)) / (-Real.log ρ) := h
      _ = 10/(-Real.log ρ)*n*L := by dsimp [L]; ring
  have stats := run.population_bound
  have hw : (a.splitWork:ℝ) ≤ (n:ℝ)^3 := by exact_mod_cast run.split_work_bound
  have hsl : (a.splits:ℝ) + a.leaves ≤ 2*(n:ℝ) := by exact_mod_cast (show a.splits+a.leaves ≤ 2*n by omega)
  have hfactor : (a.paid:ℝ)+a.splits+a.leaves ≤ (10/(-Real.log ρ)+2)*n*L^2 := by
    have hn' : (0:ℝ) ≤ n := Nat.cast_nonneg _
    have ha := mul_le_mul_of_nonneg_left hL (show (0:ℝ) ≤ 2*n by positivity)
    have hc' : 0 ≤ (10/(-Real.log ρ)+2)*(n:ℝ) := by positivity
    have hl2 : L ≤ L^2 := by nlinarith
    have hh := mul_le_mul_of_nonneg_left hl2 hc'
    nlinarith
  have hh := mul_le_mul_of_nonneg_left hfactor (show 0≤base*(n:ℝ)^2 by positivity)
  have hw' := mul_le_mul_of_nonneg_left hw (show 0≤fee*L^2 by positivity)
  dsimp [L] at hh hw'
  nlinarith

/-- A costed tree charges each stage where it is performed, before amortization.
The extra split charge here uses `t`, exactly as in the paper's final application. -/
inductive Costed (ρ base fee : ℝ) : ℕ → ℕ → ℝ → Prop
  | finish {k c : ℕ} {q : ℝ} (hk : 0 < k) (hc : 0 < c)
      (localCost : q ≤ base*(k:ℝ)^2) : Costed ρ base fee k c q
  | pay {k c c' : ℕ} {step sub : ℝ} (hc : 0 < c) (hc' : 0 < c')
      (shrink : (c':ℝ) ≤ ρ*c) (localCost : step ≤ base*(k:ℝ)^2)
      (rest : Costed ρ base fee k c' sub) : Costed ρ base fee k c (step+sub)
  | split {k c t : ℕ} {sizes certs : Fin t → ℕ} {q : Fin t → ℝ} {step : ℝ}
      (ht : 2 ≤ t) (hp : ∀ i, 0 < sizes i) (hc : ∀ i, 0 < certs i)
      (pop : ∑ i, sizes i = k) (counts : ∏ i, certs i ≤ c)
      (localCost : step ≤ base*(k:ℝ)^2 + fee*(k:ℝ)^2*t*(1+(k.log2:ℝ))^2)
      (rest : ∀ i, Costed ρ base fee (sizes i) (certs i) (q i)) :
      Costed ρ base fee k c (step+∑ i, q i)

private def ledger (n : ℕ) (base fee : ℝ) (a : Counts) : ℝ :=
  base*(n:ℝ)^2*(a.paid+(a.splits:ℝ)+a.leaves) + 2*fee*(1+(n.log2:ℝ))^2*a.splitWork

private theorem Costed.collect {ρ base fee : ℝ} {k c n : ℕ} {Q : ℝ}
    (hb : 0 ≤ base) (hf : 0 ≤ fee) (hkn : k ≤ n) (r : Costed ρ base fee k c Q) :
    ∃ a, Run ρ k c a ∧ Q ≤ ledger n base fee a := by
  induction r with
  | @finish k c q hk hc hq =>
    refine ⟨terminal,.finish hk hc,?_⟩
    exact hq.trans (by simpa [terminal,ledger] using
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity : (0:ℝ)≤k)
        (by exact_mod_cast hkn : (k:ℝ)≤n) 2) hb)
  | @pay k c c' q sub hc hc' shrink hq r ih =>
    obtain ⟨a,hr,ha⟩ := ih hkn
    refine ⟨afterPaid a,.pay hc hc' shrink hr,?_⟩
    have h := hq.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity : (0:ℝ)≤k)
      (by exact_mod_cast hkn : (k:ℝ)≤n) 2) hb)
    unfold ledger at *
    simp only [afterPaid,Nat.cast_add,Nat.cast_one]
    nlinarith
  | @split k c t sizes certs q step ht hp hc pop counts hq r ih =>
    classical
    have hk (i : Fin t) : sizes i ≤ n := by
      have hi := child_add_others_le sizes hp pop i; omega
    choose a hr ha using fun i => ih i (hk i)
    refine ⟨afterSplit k a,.split ht hp hc pop counts hr,?_⟩
    have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ => ha i)
    have hB := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity : (0:ℝ)≤k)
      (by exact_mod_cast hkn : (k:ℝ)≤n) 2) hb
    have hl : 1+(k.log2:ℝ) ≤ 1+(n.log2:ℝ) := by
      by_cases zero : k = 0
      · simp [zero]
      have nz : n ≠ 0 := by omega
      exact_mod_cast Nat.add_le_add_left ((Nat.le_log2 nz).mpr ((Nat.log2_self_le zero).trans hkn)) 1
    have hL := pow_le_pow_left₀ (by positivity : (0:ℝ)≤1+(k.log2:ℝ)) hl 2
    have hT : (t:ℝ) ≤ 2*((t-1:ℕ):ℝ) := by exact_mod_cast (show t ≤ 2*(t-1) by omega)
    have hF : fee*(k:ℝ)^2*t*(1+(k.log2:ℝ))^2 ≤
        2*fee*(1+(n.log2:ℝ))^2*((k^2*(t-1):ℕ):ℝ) := by
      calc
        _ ≤ (fee*(k:ℝ)^2) * (2*((t-1:ℕ):ℝ)) * (1+(n.log2:ℝ))^2 :=
          mul_le_mul (mul_le_mul_of_nonneg_left hT (by positivity)) hL (by positivity) (by positivity)
        _ = _ := by push_cast; ring
    have hsum : (∑ i, ledger n base fee (a i)) + base*(n:ℝ)^2 +
        2*fee*(1+(n.log2:ℝ))^2*((k^2*(t-1):ℕ):ℝ) = ledger n base fee (afterSplit k a) := by
      simp only [ledger,afterSplit,Nat.cast_sum,Nat.cast_add,Nat.cast_one,Finset.sum_add_distrib,
        mul_add,← Finset.mul_sum]; ring
    rw [← hsum]
    linarith

/-- Endgame of Theorem 1. It suffices to provide a finite costed stage execution with
the paper's local costs, multiplicative certificate progress, and the small root code. -/
theorem Costed.nearCubic {ρ base fee Q : ℝ} {n c : ℕ}
    (hρ : 0 < ρ) (hlt : ρ < 1) (hb : 0 ≤ base) (hf : 0 ≤ fee)
    (hn : 0 < n) (hc : 0 < c) (enc : c ≤ (2*n)^(5*n)) (r : Costed ρ base fee n c Q) :
    Q ≤ (base*(10/(-Real.log ρ)+2)+2*fee)*(n:ℝ)^3*(1+(n.log2:ℝ))^2 := by
  obtain ⟨a,run,h⟩ := r.collect hb hf le_rfl
  exact run.query_bound hρ hlt hb (by positivity) hn hc enc h

/-- Compressing a chain of mandatory component splits into one elementary frontier
is valid even for its query bill. If that frontier has t leaves, the total raw charge
Σ kᵥ²(arityᵥ−1) for the intervening splits is at most k²(t−1). Charges using arityᵥ
in place of arityᵥ−1 cost at most twice this amount. -/
theorem Run.frontier_split_work {ρ : ℝ} {k c : ℕ} {a : Counts} (r : Run ρ k c a) :
    a.splitWork ≤ k^2*(a.leaves-1) := by
  induction r with
  | finish hk hc => simp [terminal]
  | pay hc hc' shrink r ih => exact ih
  | @split k c t sizes certs a ht hp hc pop counts rs ih =>
    have row (i : Fin t) : (a i).splitWork ≤ k^2*((a i).leaves-1) := by
      have hi := child_add_others_le sizes hp pop i
      exact (ih i).trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega : sizes i ≤ k) 2))
    have pos (i : Fin t) : (a i).leaves-1+1 = (a i).leaves := by
      have := (rs i).population_bound.2; omega
    have hs := Finset.sum_congr (s₁ := Finset.univ) (s₂ := Finset.univ) rfl (fun i _ => pos i)
    simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
      nsmul_eq_mul,Nat.cast_id,mul_one] at hs
    calc
      _ = (∑ i, (a i).splitWork) + k^2*(t-1) := rfl
      _ ≤ (∑ i, k^2*((a i).leaves-1)) + k^2*(t-1) :=
        Nat.add_le_add_right (Finset.sum_le_sum (fun i _ => row i)) _
      _ = _ := by
        rw [← Finset.mul_sum,← Nat.mul_add]
        change k^2 * _ = k^2 * ((∑ i, (a i).leaves)-1)
        congr 1; omega

end Cake.NearCubic.Accounting
