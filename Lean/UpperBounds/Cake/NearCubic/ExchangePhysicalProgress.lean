import Cake.NearCubic.ExchangeParents
import Cake.NearCubic.ExchangeProgress

/-! Bringing the actual two-parent placements and the certificate/credit
arguments together. The remaining stage following this theorem pays the
returned numerical credits from the measured bank. -/
namespace Cake.NearCubic.Exchange
open Finset Certificates Matching
open scoped BigOperators
open Classical
noncomputable section
variable {T L : Type*} [Fintype T] [DecidableEq T] [Fintype L] [DecidableEq L] [Nonempty L]

/-- Numerical and additive physical parts of Lemma 8. The returned true table
comes from a permutation of the two modified parents together with the other
whole parents. One common affordable credit attains the retirement threshold
on an edge of at least half of the actual sparse certificates. -/
theorem physical_half (owner : T → L) (onto : Function.Surjective owner)
    (fixed : L → L → ℝ) (v : L → T → ℝ) (z : L → ℝ) (A B : T) (ab : A ≠ B)
    {η t g cap u : ℝ} (nn : 0 ≤ η) (ht : 0 ≤ t) (hg : 0 < g)
    (diam : ∀ i s l, |v i s-v i l| ≤ η)
    (osc : ∃ r i, z r = 0 ∧ g ≤ |z i|) (bounded : ∀ i, |z i| ≤ cap)
    (hu : u = g/(16*(Fintype.card L : ℝ)^2))
    (small : 20*(Fintype.card L : ℝ)*η ≤ g/(4*Fintype.card L))
    (bill : (Fintype.card L : ℝ)^3*(t+2*cap+10*η+u) ≤ 1/4)
    (G : L → L → Prop) (M : Equiv.Perm L) (feas : Feasible G M)
    (near : NearFavorite G (fun i j => fixed i j+parked owner v (.refl T) i j) M t) :
    ∃ (a' : L → L → ℝ) (O : Equiv.Perm L) (p : L → ℝ),
      (a' = (fun i j => fixed i j+parked owner v (.refl T) i j) ∨
        ∃ π : Equiv.Perm T, a' = (fun i j => fixed i j + parked owner (modified v z A B) π i j)) ∧
      Optimal G a' O ∧ (∀ j, 0 ≤ p j) ∧ Supports G a' O p ∧ (∑ j, p j) ≤ 1/4 ∧
      Fintype.card (Certificate G) ≤ 2*(univ.filter (Broken G a' O u)).card ∧
      ∀ c, Broken G a' O u c → ∃ J ∈ admissible c, ∃ j,
        u/(Fintype.card L : ℝ) ≤ slack a' O p (J j) j := by
  let a := fun i j => fixed i j+parked owner v (.refl T) i j
  have options (j l : L) (b : Bool) : ∃ (π : Equiv.Perm T) (e : L → L → ℝ),
      j ≠ l → (∀ i h, |e i h| ≤ 5*η) ∧
      ∀ i h, fixed i h+parked owner (modified v z A B) π i h = individualTable a e z j l b i h := by
    by_cases ne : j ≠ l
    · obtain ⟨π,e,he⟩ := parent_orientations owner onto fixed v z A B ab nn diam j l ne b
      exact ⟨π,e,fun _ => he⟩
    · exact ⟨.refl T,fun _ _ => 0,fun h => (ne h).elim⟩
  choose π e eq using options
  obtain ⟨a',O,physical,opt,nr,count⟩ := half_certificates G a M feas ht nn hg near z osc bounded hu small
    e (fun j l ne b => (eq j l b ne).1)
  have cp : 0 ≤ cap := (abs_nonneg _).trans (bounded (Classical.arbitrary L))
  have up : 0 < u := by rw [hu]; positivity
  obtain ⟨p,hp,sup,limit,expensive⟩ := affordable_credits G a' O M opt feas (by linarith) up nr bill
  refine ⟨a',O,p,?_,opt,hp,sup,limit,count,expensive⟩
  rcases physical with base|⟨j,l,ne,b,tab⟩
  · exact Or.inl base
  · refine Or.inr ⟨π j l b,?_⟩
    rw [tab]; funext i h; exact ((eq j l b ne).2 i h).symm

end
end Cake.NearCubic.Exchange
