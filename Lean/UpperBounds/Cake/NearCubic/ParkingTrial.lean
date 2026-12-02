import Cake.NearCubic.Parking
import Cake.NearCubic.ProofRules

/-! Issue the physical payment trial with the concrete slot, offset, and
withdrawal requests of the balanced parking. Closed edges with a negative
old deficit generate a zero request. -/
namespace Cake.NearCubic.Parking
open Physical Trial Matching
noncomputable section
open Classical
variable {S : Type*} [Fintype S] {n d h : ℕ}

theorem leftover_shortfall (G : Fin n → Fin n → Prop) (A : Fin n → Fin n → ℝ) (M : Equiv.Perm (Fin n))
    (leftover : Fin n → ℝ) (recipient : Fin n) {e cap : ℝ} (old : NearFavorite G A M e)
    (positive : ∀ i, 0≤leftover i) (bound : ∀ i, leftover i≤cap) :
    NearFavorite G (fun i j => A i j+if j=recipient then leftover i else 0) M (e+cap) := by
  intro i j edge; have h := old i j edge
  have extra (l : Fin n) : 0 ≤ (if l=recipient then leftover i else 0) ∧
      (if l=recipient then leftover i else 0) ≤ cap := by
    by_cases x : l=recipient
    · simpa [x] using And.intro (positive i) (bound i)
    · simpa [x] using (positive i).trans (bound i)
  change A i j+(if j=recipient then leftover i else 0) ≤ A i (M i)+(if M i=recipient then leftover i else 0)+(e+cap)
  linarith [(extra j).2,(extra (M i)).1]

structure Ready (x : Fin n → Fin (Fintype.card (Request S n h)) → ℝ)
    (B : Equiv.Perm (Fin n)) (F N : ℝ) where
  nonneg : ∀ i z, 0≤x i z
  fits : ∀ i z, x i z ≤ F/N^3
  old : ∀ (p : Fin d × Fin n ≃ S) i, x i ((menu p).offset i (B i)) ≤ F/N^8
  small : ∀ (p : Fin d × Fin n ≃ S) i j z, z∈(menu p).debits i j → x i z ≤ F/N^10

theorem menu_ready (F N : ℝ) (stock : S → List (Cell n)) (crop : Fin h → Fin n → List (Cell n))
    (offset : Fin n → Fin n → ℝ) (B : Equiv.Perm (Fin n)) (F0 : 0<F) (N1 : 1≤N)
    (minted : ∀ i s, 0 ≤ F-total i (stock s) ∧ F-total i (stock s) ≤ F/N^10)
    (withdrawn : ∀ i a j, 0 ≤ total i (crop a j) ∧ total i (crop a j) ≤ F/N^10)
    (short : ∀ i, offset i (B i) ≤ F/N^8) :
    Ready (d:=d) (amounts (fun _ => F) stock offset crop (F/N^3)) B F N := by
  have N0 : 0<N := by linarith
  have le : F/N^10 ≤ F/N^3 := div_le_div_of_nonneg_left F0.le (by positivity) (pow_le_pow_right₀ N1 (by decide))
  constructor
  · intro i z
    unfold amounts
    split
    · exact (minted _ _).1
    · exact le_min (by positivity) (le_max_left ..)
    · exact (withdrawn ..).1
  · intro i z
    unfold amounts
    split
    · exact (minted _ _).2.trans le
    · exact min_le_left ..
    · exact (withdrawn ..).2.trans le
  · intro p i
    simp only [menu,amounts,Equiv.symm_apply_apply]
    exact (min_le_right ..).trans (max_le (by positivity) (short i))
  · intro p i j z hz
    rcases List.mem_append.mp hz with slot|extra
    · obtain ⟨a,rfl⟩ := List.mem_ofFn.mp slot
      simpa [amounts] using (minted i (p (a,j))).2
    · obtain ⟨a,rfl⟩ := List.mem_ofFn.mp extra
      simpa [amounts] using (withdrawn i a j).2

theorem physical_fits {n N F : ℝ} (n1 : 1≤n) (large : N=1000*n) (F0 : 0<F) :
    F/N^3 ≤ F/2 ∧ n*(n^2*(3*F/N^8)) ≤ F/2 := by
  have Nbig : 1000≤N := by linarith
  have Npos : 0<N := by linarith
  have powN (k : ℕ) (p : 1≤k) : N≤N^k := by
    simpa using (pow_le_pow_right₀ (by linarith : 1≤N) p)
  constructor
  · exact div_le_div_of_nonneg_left F0.le (by norm_num) (by linarith [powN 3 (by decide)])
  · have c := pow_le_pow_left₀ (by linarith : 0≤n) (by linarith : n≤N) 3
    have p : 6*N^3 ≤ N^8 := by
      have v := powN 5 (by decide)
      calc _ ≤ N^5*N^3 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
           _ = _ := by ring
    field_simp; nlinarith [mul_le_mul_of_nonneg_right c F0.le,mul_le_mul_of_nonneg_right p F0.le]

end
end Cake.NearCubic.Parking
