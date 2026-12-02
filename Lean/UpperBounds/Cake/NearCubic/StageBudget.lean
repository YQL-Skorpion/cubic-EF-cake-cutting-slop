import Cake.NearCubic.PrecisionScale
import Cake.NearCubic.Fine
import Cake.NearCubic.ExchangeScale

/-! Uniform local rate bounds. The oracle costs count physical scalar
queries rather than chart operations or matching computations. -/
namespace Cake.NearCubic.Stage
noncomputable section

theorem scale_log (n : ℕ) : Nat.log 2 (1000*n) ≤ n.log2+16 := by
  have h := Nat.log_mono_right (b:=2) (Rounding.scale_base n)
  simpa using h

/-- At any fixed inverse-polynomial accuracy, a private bisection costs
at most a constant times k. Thus charging one such search per row is quadratic. -/
theorem private_search_cost {n : ℕ} (hn : 0<n) (exponent : ℕ) :
    3*Nat.log 2 ((1000*n)^exponent)+9 ≤ (54*exponent+9)*n := by
  have h := (Fine.dyadic_depth (1000*n) exponent (by omega)).2.2
  have l : Nat.log 2 (1000*n)+1 ≤ 18*n := by
    have := scale_log n; have := Nat.log2_le_self n; omega
  have hl := Nat.mul_le_mul_left exponent l
  nlinarith

theorem stock_search_cost {n m : ℕ} (hn : 0<n) (count : m+1=1000*n) :
    2*n*(m+1) + 2*n*(((n*m^2)^3).log2+1) ≤ 2400*n^2 := by
  let N := 1000*n
  have nN : n≤N := by dsimp [N]; omega
  have mN : m≤N := by dsimp [N]; omega
  have inner : n*m^2 ≤ N^3 := by
    calc _ ≤ N*N^2 := Nat.mul_le_mul nN (Nat.pow_le_pow_left mN 2)
         _ = _ := by ring
  have bigger : (n*m^2)^3 ≤ N^9 := by
    simpa only [←pow_mul] using Nat.pow_le_pow_left inner 3
  have logB := Nat.log_mono_right (b:=2) bigger
  have search := (Fine.dyadic_depth N 9 (by dsimp [N]; omega)).2.2
  have l := scale_log n
  have index : ((n*m^2)^3).log2+1 ≤ 200*n := by
    rw [Nat.log2_eq_log_two]; dsimp [N] at logB search
    have := Nat.log2_le_self n; omega
  have ch := Nat.mul_le_mul_left (2*n) index
  rw [count]; nlinarith

theorem ordinary_menu_cost {n m : ℕ} (hn : 0<n) (size : m≤1004*n) :
    n*(m*2)+n*(n+1) ≤ 2010*n^2 := by
  have z := Nat.mul_le_mul_left n size; nlinarith

theorem localize_rows_cost {n : ℕ} (hn : 0<n) :
    n*(4*(1000*n)+14) ≤ 4014*n^2 := by nlinarith [Nat.mul_le_mul_left n hn]

theorem group_price_bound {n c b t setup d : ℕ} (hn : 0<n) (ht : 0<t) (color : c≤2*n+1)
    (cache : setup≤4*n^2) (depth : b+1≤d*(1+n.log2)) :
    2*(setup+200*(b+1)^2*(2*c+1)*n)*t ≤ (2800*d^2+8)*n^2*t*(1+n.log2)^2 := by
  have L : 1≤(1+n.log2)^2 := Nat.one_le_pow _ _ (by omega)
  have base : 2*c+1 ≤ 5*n+2 := by omega
  have five : 2*c+1≤7*n := by omega
  have sp := Nat.pow_le_pow_left depth 2
  have per := Nat.mul_le_mul sp five
  have measure := Nat.mul_le_mul_right n per
  have cache' := Nat.mul_le_mul_left (n^2) L
  have a : 2*setup*t ≤ 8*n^2*t*(1+n.log2)^2 := by
    have cost := Nat.mul_le_mul_right t cache
    have bound := Nat.mul_le_mul_right t cache'
    nlinarith
  have paid := Nat.mul_le_mul_right t measure
  nlinarith

end
end Cake.NearCubic.Stage
