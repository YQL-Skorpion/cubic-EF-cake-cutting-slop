import Cake.NearCubic.Comparable
import Cake.NearCubic.PhysicalCut

/-! Cash bounds, the physical two-parent placement, and the P3 decision
in the identical/comparable cases of Section 4.3. -/
namespace Cake.NearCubic.Stage
open Physical Matching Exchange Finset
noncomputable section
variable {n : ℕ}

/-- Parents P and Q retain their true physical intervals when the scatter
permutation is chosen. Each parent goes whole to exactly one bundle. -/
def foreground (P Q : Fin n → List (Cell n)) (π : Equiv.Perm (Fin n)) (b : Fin n → Bool)
    (j : Fin n) : List (Cell n) :=
  (if b j then Q j else P j) ++ (if b (π.symm j) then P (π.symm j) else Q (π.symm j))

theorem foreground_value (P Q : Fin n → List (Cell n)) (fixed : Fin n → Fin n → ℝ)
    (π : Equiv.Perm (Fin n)) (b : Fin n → Bool) (i j : Fin n) :
    fixed i j + total i (foreground P Q π b j) =
      placedTable fixed (fun t i => total i (P t)) (fun t i => total i (Q t)) π b i j := by
  change _ = fixed i j + (if b j then total i (Q j) else total i (P j)) +
    (if b (π.symm j) then total i (P (π.symm j)) else total i (Q (π.symm j)))
  have add (x y : List (Cell n)) : total i (x++y) = total i x + total i y := by simp [total]
  rw [foreground,add]
  cases h : b j <;> cases h₂ : b (π.symm j) <;> simp [h,h₂,add_assoc]

theorem foreground_conservation (P Q : Fin n → List (Cell n))
    (π : Equiv.Perm (Fin n)) (b : Fin n → Bool) (f : List (Cell n) → ℕ)
    (app : ∀ a d, f (a++d)=f a+f d) :
    ∑ j, f (foreground P Q π b j) = ∑ j, (f (P j)+f (Q j)) := by
  let left j := if b j then Q j else P j
  let right j := if b j then P j else Q j
  change (∑ j, f (left j ++ right (π.symm j))) = _
  simp_rw [app]
  rw [sum_add_distrib,π.symm.sum_comp (fun j => f (right j)),←sum_add_distrib]
  apply sum_congr rfl; intro j _
  dsimp only [left,right]; cases eq : b j <;> simp [Nat.add_comm]

theorem comparable_cash {k N : ℝ} (hk : 2≤k) (defN : N=1000*k) :
    let q := Slots.coarseRate N
    let η := Slots.fineRate N
    let t := N^25*q
    let u := η/(4*k)/k
    0 < u/k ∧ 1/N^3165 ≤ u/k ∧
      k^3*(8*N*t+4*q+u/k) ≤ 1/4 := by
  have Nlo : 1000≤N := by linarith
  have N1 : 1≤N := by linarith
  have N0 : 0<N := by linarith
  have k0 : 0<k := by linarith
  let q := Slots.coarseRate N
  let η := Slots.fineRate N
  let t := N^25*q
  let z := η/(4*k)/k/k
  have qp : 0<q := by dsimp [q,Slots.coarseRate]; positivity
  have ep : 0<η := by dsimp [η,Slots.fineRate,Slots.coarseRate]; positivity
  have zp : 0<z := by dsimp [z]; positivity
  have eq : η≤q := by exact div_le_self qp.le (one_le_pow₀ N1)
  have zq : z≤q := by
    have h := div_le_self ep.le (by linarith : 1≤4*k)
    have h' := div_le_self (show 0≤η/(4*k) by positivity) (by linarith : 1≤k)
    exact (div_le_self (by positivity) (by linarith : 1≤k)).trans ((h'.trans h).trans eq)
  have qt : q≤t := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (one_le_pow₀ N1 (n:=25)) qp.le
  have tz : t=1/N^2975 := by
    dsimp only [t,q,Slots.coarseRate]
    rw [show (3000:ℕ)=25+2975 by decide,pow_add]; field_simp
  have tiny : t ≤ 1/N^5 := by
    rw [tz]; exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ N1 (by decide : 5≤2975))
  have Nk : k≤N := by linarith
  have large (a : ℝ) (h : 0≤a) : a ≤ N*a := by simpa using mul_le_mul_of_nonneg_right N1 h
  have error : 8*N*t+4*q+z ≤ 13*N*t := by linarith [large t (qp.le.trans qt)]
  have tinybill : (N^3)*(13*N*(1/N^5)) ≤ 1/4 := by
    field_simp; linarith
  have price := mul_le_mul (pow_le_pow_left₀ k0.le Nk 3)
    (error.trans (mul_le_mul_of_nonneg_left tiny (by positivity))) (by positivity : 0≤8*N*t+4*q+z) (by positivity)
  have denominator : 4*k*k*k ≤ N^5 := by
    have h := pow_le_pow_left₀ k0.le Nk 3
    have n4 : 4 ≤ N^2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right n4 (by positivity : 0≤N^3)]
  have floor : 1/N^3165 ≤ z := by
    have eEq : η=1/N^3160 := by
      dsimp [η,Slots.fineRate,Slots.coarseRate]
      rw [show (3160:ℕ)=3000+160 by decide,pow_add]; ring
    dsimp only [z]; rw [eEq,show (3165:ℕ)=3160+5 by decide,pow_add]
    field_simp; nlinarith
  exact ⟨zp,floor,price.trans tinybill⟩

/-- On identical stock C is empty. Failure to find a witness with positive
discrepancy certifies the trial matching as an open favorite in every row. -/
theorem exact_stock (G : Fin n → Fin n → Prop) (A : Fin n → Fin n → ℝ) (M : Equiv.Perm (Fin n))
    (D : Fin n → ℝ) (N : ℝ) (hN : 0≤N)
    (invoice : ∀ i j, G i j → A i j-A i (M i) ≤ 8*N*D i) :
    (∃ i, 0<D i) ∨ NearFavorite G A M 0 := by
  classical
  by_cases found : ∃ i, 0<D i
  · exact .inl found
  · refine .inr (fun i j edge => ?_)
    have small : D i ≤ 0 := le_of_not_gt (fun p => found ⟨i,p⟩)
    have bound := mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ 8*N) small
    linarith [invoice i j edge]

end
end Cake.NearCubic.Stage
