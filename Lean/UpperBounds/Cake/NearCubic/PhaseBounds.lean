import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Error and query accumulation across rounding rounds and doubling restarts.
The phase count is logarithmic and the sum of frozen class counts is at most
twice the final count. -/
namespace Cake.NearCubic.Rounding
noncomputable section

theorem median_decay (s : ℕ) : (3/4 : ℝ)^(3*s) ≤ 1/(2:ℝ)^s := by
  rw [pow_mul,one_div,←inv_pow]
  exact pow_le_pow_left₀ (by norm_num) (by norm_num) _

theorem leaf_error {m k : ℕ} {x : ℝ} (j : ℕ)
    (mass : x ≤ k*(3/4:ℝ)^(3*j)) :
    m*x ≤ (m:ℝ)*k/(2:ℝ)^j := by
  have h := (mul_le_mul_of_nonneg_left (median_decay j) (Nat.cast_nonneg k))
  have hh := mul_le_mul_of_nonneg_left (mass.trans h) (Nat.cast_nonneg m)
  calc _ ≤ _ := hh
       _ = _ := by simp [div_eq_mul_inv,mul_assoc]

theorem accumulated_error (f : ℕ → ℝ) (J : ℕ) {e : ℝ}
    (steps : ∀ a < J, |f (a+1) - f a| ≤ e) :
    |f J - f 0| ≤ J*e := by
  induction J with
  | zero => simp
  | succ j ih =>
    have h := ih (fun a ha => steps a (Nat.lt_succ_of_lt ha))
    calc |f (j+1)-f 0| = |(f (j+1)-f j)+(f j-f 0)| := by ring_nf
         _ ≤ |f (j+1)-f j|+|f j-f 0| := abs_add_le .. 
         _ ≤ (j+1:ℕ)*e := by push_cast; linarith [steps j (Nat.lt_succ_self j)]

/-- Every cons is an abandoned attempt at frozen count t. The singleton is
the last successful attempt. -/
inductive Doublings : ℕ → List ℕ → ℕ → Prop where
  | last (t) : Doublings t [t] t
  | restart {t t' ts last} (twice : 2*t ≤ t') (tail : Doublings t' ts last) :
      Doublings t (t::ts) last

theorem Doublings.pay {t last : ℕ} {ts} (d : Doublings t ts last) :
    ts.sum + t ≤ 2*last := by
  induction d with
  | last => simp; omega
  | restart twice tail ih => simp only [List.sum_cons]; omega

theorem Doublings.depth {t last : ℕ} {ts} (d : Doublings t ts last) :
    2^(ts.length-1)*t ≤ last := by
  induction d with
  | last => simp
  | @restart t t' ts last h tail ih =>
    have nonempty : 0 < ts.length := by cases tail <;> simp
    have hle := Nat.mul_le_mul_left (2^(ts.length-1)) h
    simp only [List.length_cons,Nat.add_sub_cancel]
    rw [show ts.length=(ts.length-1)+1 by omega,pow_succ]
    calc _ = 2^(ts.length-1)*(2*t) := by ring
         _ ≤ _ := hle.trans ih

theorem Doublings.log_depth {t last n : ℕ} {ts} (d : Doublings t ts last)
    (positive : 0 < t) (cap : last ≤ n) : ts.length ≤ 1 + Nat.log2 n := by
  have h := d.depth.trans cap
  have lo : 2^(ts.length-1) ≤ 2^(ts.length-1)*t := Nat.le_mul_of_pos_right _ positive
  have pos : 0 < n := (Nat.pow_pos (by decide : 0<2)).trans_le (lo.trans h)
  have bound := (Nat.le_log2 pos.ne').mpr (lo.trans h)
  omega

theorem Doublings.queries {t last n B : ℕ} {ts} (d : Doublings t ts last)
    (q : ℕ → ℕ) (bill : ∀ a ∈ ts, q a ≤ B*n^2*a*(1+n.log2)^2) :
    (ts.map q).sum ≤ 2*B*n^2*last*(1+n.log2)^2 := by
  have addCosts (u : List ℕ) (h : ∀ a ∈ u, q a ≤ B*n^2*a*(1+n.log2)^2) :
      (u.map q).sum ≤ B*n^2*(1+n.log2)^2*u.sum := by
    induction u with
    | nil => simp
    | cons a u ih =>
      have ha := h a (by simp)
      have rest := ih (fun b hb => h b (List.mem_cons_of_mem _ hb))
      simp only [List.map_cons,List.sum_cons,Nat.mul_add]
      have ha' : q a ≤ B*n^2*(1+n.log2)^2*a := by convert ha using 1; ring
      exact Nat.add_le_add ha' rest
  have h := addCosts ts bill
  have h' := Nat.mul_le_mul_left (B*n^2*(1+n.log2)^2) (show ts.sum ≤ 2*last by have := d.pay; omega)
  calc _ ≤ _ := h.trans h'
       _ = _ := by ring

end
end Cake.NearCubic.Rounding
