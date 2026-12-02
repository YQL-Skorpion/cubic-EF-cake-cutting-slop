import Cake.NearCubic.PrivateFee
import Cake.NearCubic.ExchangeRetirement

/-! Observable choice in the fine case. A small nominal pair distance gives a
measured private experiment. If no selected pair is small, scattering yields
a numerical layout with an inverse-polynomial protected margin on edges
that meet at least one sixth of all certificates. -/
namespace Cake.NearCubic.FineScatter
open Cake.NearCubic.Physical Cake.NearCubic.Witness Cake.NearCubic.PrivateFee
open Cake.NearCubic.Matching Cake.NearCubic.Certificates Cake.NearCubic.Exchange Cake.NearCubic.Trial
open scoped BigOperators
noncomputable section
open Classical
variable {n m : ℕ} [NeZero n]

omit [NeZero n] in
/-- The two input foreground slots of each pair correspond to two request
IDs in the already queried template table. A cap witness makes its own
slot cost zero, and all other nominal cap costs on that row are nonnegative. -/
theorem scatter_or_small (x : Fin n → Fin m → ℝ) (tab : Fin n → Fin m → Invoice)
    (l r : Fin n → Fin m) (b : Fin n → ℝ) {q g : ℝ} (_bp : ∀ i, 0<b i) (_qp : 0<q)
    (far : ∀ s, ∃ i, q*b i ≤ |x i (l s)-x i (r s)|)
    (zeroL : ∀ s, ∃ i, x i (l s)=0) (zeroR : ∀ s, ∃ i, x i (r s)=0)
    (nn : ∀ i j, 0 ≤ x i j)
    (mono : ∀ i j h, x i j ≤ x i h → (tab i j).price ≤ (tab i h).price) :
    (∃ s i, q*b i ≤ |x i (l s)-x i (r s)| ∧ |(tab i (l s)).price-(tab i (r s)).price| < g) ∨
    ∀ s, ∃ i j, g ≤ |(-(tab i (l s)).price-(-(tab i (r s)).price))-(-(tab j (l s)).price-(-(tab j (r s)).price))| := by
  by_cases small : ∃ s i, q*b i ≤ |x i (l s)-x i (r s)| ∧ |(tab i (l s)).price-(tab i (r s)).price| < g
  · exact Or.inl small
  · right; intro s
    obtain ⟨i,raw⟩ := far s
    obtain ⟨up,zu⟩ := zeroL s
    obtain ⟨down,zd⟩ := zeroR s
    have ul := mono up (l s) (r s) (zu.trans_le (nn up (r s)))
    have dl := mono down (r s) (l s) (zd.trans_le (nn down (l s)))
    have high : g ≤ |(tab i (l s)).price-(tab i (r s)).price| := le_of_not_gt fun bad => small ⟨s,i,raw,bad⟩
    by_cases positive : (tab i (r s)).price ≤ (tab i (l s)).price
    · rw [abs_of_nonneg (by linarith)] at high
      exact ⟨up,i,by rw [abs_of_nonneg (by linarith)]; linarith⟩
    · rw [abs_of_nonpos (by linarith)] at high
      exact ⟨i,down,by rw [abs_of_nonneg (by linarith)]; linarith⟩

/-- Printed thresholds for the marked support test. The smaller forcing
threshold is used to keep the cyclic payments inside their private parents. -/
theorem marked_scatter (G : Fin n → Fin n → Prop) (base L R : Fin n → Fin n → ℝ) (B : Equiv.Perm (Fin n))
    {N F H q : ℝ} (hk : 2 ≤ (n:ℝ)) (hn : N=1000*(n:ℝ)) (F0 : 0<F) (H0 : 0<H) (HF : H≤F) (q0 : 0<q) (q1 : q≤1)
    (feas : Feasible G B) (cheap : ∀ π bits, NearFavorite G (placedTable base L R π bits) B (3*F/N^8))
    (osc : ∀ s, ∃ i j, q*H/N^6 ≤ |(L s i-R s i)-(L s j-R s j)|) :
    ∃ (π : Equiv.Perm (Fin n)) (bits : Fin n → Bool) (O : Equiv.Perm (Fin n)) (p : Fin n → ℝ),
    let A := placedTable base L R π bits
    let u := q*H/N^14
    Optimal G A O ∧ (∀ j, 0≤p j) ∧ Supports G A O p ∧
      ((n:ℝ)*((n:ℝ)^3*(3*F/N^8+u/n)) < F/2) ∧ (∀ j, p j ≤ (n:ℝ)^3*(3*F/N^8+u/n)) ∧
      (∀ i j, G i j → LossAtLeast G A O u i j → q*H/N^20 ≤ slack A O p i j) ∧
      Fintype.card (Certificate G) ≤ 6*(Finset.univ.filter (Broken G A O u)).card := by
  classical
  let k : ℝ := n
  let g := q*H/N^6
  let u := q*H/N^14
  have kp : 0<k := by change 2 ≤ k at hk; linarith
  have N0 : 0<N := by linarith
  have n1 : 1≤N := by linarith
  have up : 0<u := by dsimp [u]; positivity
  have gp : 0<g := by dsimp [g]; positivity
  obtain ⟨π,bits,count⟩ := scatter_common_threshold G base L R gp osc
  let A := placedTable base L R π bits
  obtain ⟨O,best⟩ := optimal_exists G A feas
  obtain ⟨p,p0,sup,bill,margin⟩ := simultaneous_credits G A O B best feas (by positivity) up (cheap π bits)
  have size := count O p best sup
  simp only [Fintype.card_fin] at size bill margin
  have tariff : u ≤ g/(4*k)/k := by
    dsimp [g,u]; field_simp
    have c : 4*k^2 ≤ N^8 := calc
      _ ≤ N*N^2 := by gcongr <;> change _ ≤ N <;> linarith
      _ = N^3 := by ring
      _ ≤ _ := pow_le_pow_right₀ n1 (by decide)
    nlinarith only [c]
  have threshold : q*H/N^20 ≤ u/k := by
    dsimp [u]; field_simp; have N6 : N ≤ N^6 := by simpa using pow_le_pow_right₀ n1 (show 1 ≤ 6 by decide)
    dsimp [k]; linarith
  refine ⟨π,bits,O,p,best,p0,sup,(cyclic_room hk hn F0 H0.le HF q0.le q1).1,?_,?_,?_⟩
  · intro j; exact (Finset.single_le_sum (fun j _ => p0 j) (Finset.mem_univ j)).trans bill
  · intro i j ij loss; exact threshold.trans (margin i j ij loss)
  · apply size.trans (Nat.mul_le_mul_left _ (Finset.card_le_card ?_))
    intro cert yes; obtain ⟨M,hm,j,loss⟩ := (Finset.mem_filter.mp yes).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,M,hm,j,fun z openZ atJ => tariff.trans (loss z openZ atJ)⟩

end
end Cake.NearCubic.FineScatter
