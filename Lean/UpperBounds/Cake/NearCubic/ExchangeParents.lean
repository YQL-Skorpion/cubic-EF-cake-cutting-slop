import Cake.NearCubic.ExchangeIndividual

/-! Physical finite-partition bookkeeping for the two orientations of Lemma 8.
Slots are on fixed labels. A permutation sends a slot to the identity of its
new occupant. Each orientation is a complete disposition of the same parents. -/
namespace Cake.NearCubic.Exchange
open Finset
open scoped BigOperators
open Classical
noncomputable section
variable {T L : Type*} [Fintype T] [DecidableEq T] [DecidableEq L]

/-- Simultaneously place two distinct named parents in two distinct designated
slots. At most four occupied slots can change. -/
theorem place_two (s t A B : T) (st : s ≠ t) (ab : A ≠ B) :
    ∃ (π : Equiv.Perm T) (U : Finset T), π s = A ∧ π t = B ∧ U.card ≤ 4 ∧
      ∀ i, i ∉ U → π i = i := by
  let ρ := Equiv.swap s A
  let x := ρ.symm B
  have rs : ρ s = A := Equiv.swap_apply_left _ _
  have sx : s ≠ x := by
    intro eq
    have v := congrArg ρ eq
    simp [x,rs] at v
    exact ab v
  let π := (Equiv.swap t x).trans ρ
  let U : Finset T := {s,A,t,x}
  refine ⟨π,U,?_,?_,?_,?_⟩
  · change ρ (Equiv.swap t x s) = A
    rw [Equiv.swap_apply_of_ne_of_ne st sx,rs]
  · simp [π,x]
  · calc U.card ≤ ({A,t,x} : Finset T).card+1 := card_insert_le _ _
         _ ≤ (({t,x} : Finset T).card+1)+1 := Nat.add_le_add_right (card_insert_le A ({t,x} : Finset T)) 1
         _ ≤ 4 := by have h2 : ({t,x} : Finset T).card ≤ 2 := card_le_two; omega
  · intro i hi
    have hs : i ≠ s ∧ i ≠ A ∧ i ≠ t ∧ i ≠ x := by simpa [U] using hi
    simp [π,ρ,Equiv.swap_apply_of_ne_of_ne hs.2.2.1 hs.2.2.2,
      Equiv.swap_apply_of_ne_of_ne hs.1 hs.2.1]

/-- Whole-parent contribution to the current value of a label. -/
def parked (owner : T → L) (v : L → T → ℝ) (π : Equiv.Perm T) (i j : L) : ℝ :=
  ∑ s, if owner s = j then v i (π s) else 0

/-- Moving at most four slots changes every buyer's value for a label by at
most four times the per-row whole-parent diameter. -/
theorem parked_error (owner : T → L) (v : L → T → ℝ) (π : Equiv.Perm T)
    (U : Finset T) (small : U.card ≤ 4) (fixed : ∀ s, s ∉ U → π s = s)
    {η : ℝ} (nn : 0 ≤ η) (diam : ∀ i s t, |v i s-v i t| ≤ η) (i j : L) :
    |parked owner v π i j-parked owner v (Equiv.refl T) i j| ≤ 4*η := by
  let d (s : T) := (if owner s = j then v i (π s) else 0) - (if owner s = j then v i s else 0)
  have he : parked owner v π i j-parked owner v (Equiv.refl T) i j = ∑ s ∈ U, d s := by
    unfold parked
    simp only [Equiv.refl_apply,← sum_sub_distrib]
    apply Eq.symm
    exact sum_subset (subset_univ U) fun s _ hs => by simp [d,fixed s hs]
  rw [he]
  calc |∑ s ∈ U, d s| ≤ ∑ s ∈ U, |d s| := Finset.abs_sum_le_sum_abs _ _
       _ ≤ ∑ _ ∈ U, η := sum_le_sum fun s _ => by by_cases h : owner s = j <;> simp [d,h,nn,diam]
       _ = U.card*η := by simp
       _ ≤ 4*η := mul_le_mul_of_nonneg_right (by exact_mod_cast small) nn

/-- `X` is removed from A and added to B, while `Y` moves the other way.
Additivity gives `z i = v_i(X)-v_i(Y)`. -/
def modified (v : L → T → ℝ) (z : L → ℝ) (A B : T) (i : L) (s : T) :=
  v i s + (if s = B then z i else 0) - (if s = A then z i else 0)

private theorem parked_modified (owner : T → L) (v : L → T → ℝ) (z : L → ℝ)
    (A B s t : T) (π : Equiv.Perm T) (ha : π s = A) (hb : π t = B) (i j : L) :
    parked owner (modified v z A B) π i j = parked owner v π i j +
      (if j = owner t then z i else 0) - (if j = owner s then z i else 0) := by
  have rewriteSum (u : T) : (∑ x, if owner x = j ∧ x = u then z i else 0) =
      if j = owner u then z i else 0 := by
    calc (∑ x, if owner x = j ∧ x=u then z i else 0) =
           ∑ x, if x = u then (if j = owner u then z i else 0) else 0 := by
             apply sum_congr rfl; intro x _
             by_cases hx : x = u
             · subst x; by_cases h : j = owner u <;> simp [h,eq_comm]
             · simp [hx]
         _ = _ := by simp
  unfold parked
  rw [← rewriteSum t,← rewriteSum s,← sum_add_distrib,← sum_sub_distrib]
  apply sum_congr rfl
  intro x _
  have hjA : π x = A ↔ x=s := by rw [← ha]; exact π.injective.eq_iff
  have hjB : π x = B ↔ x=t := by rw [← hb]; exact π.injective.eq_iff
  by_cases h : owner x = j <;> simp [modified,h,hjA,hjB]

/-- The error arrays in `half_certificates` are furnished by actual permutations
of parents. In each orientation the subpieces are exchanged exactly once.
The two independent placements even have error at most `4η`. -/
theorem parent_orientations (owner : T → L) (onto : Function.Surjective owner)
    (fixed : L → L → ℝ) (v : L → T → ℝ) (z : L → ℝ) (A B : T) (ab : A ≠ B)
    {η : ℝ} (nn : 0 ≤ η) (diam : ∀ i s t, |v i s-v i t| ≤ η)
    (j l : L) (ne : j ≠ l) (b : Bool) :
    let original := fun i h => fixed i h + parked owner v (Equiv.refl T) i h
    ∃ (π : Equiv.Perm T) (err : L → L → ℝ), (∀ i h, |err i h| ≤ 5*η) ∧
      ∀ i h, fixed i h + parked owner (modified v z A B) π i h =
        individualTable original err z j l b i h := by
  obtain ⟨s,hs⟩ := onto j
  obtain ⟨t,ht⟩ := onto l
  have st : s ≠ t := fun e => ne (hs.symm.trans ((congrArg owner e).trans ht))
  let finish (π : Equiv.Perm T) := fun i h => parked owner v π i h-parked owner v (Equiv.refl T) i h
  have small (π : Equiv.Perm T) (U : Finset T) (sz : U.card ≤ 4)
      (fix : ∀ a, a ∉ U → π a = a) (i h : L) : |finish π i h| ≤ 5*η := by
    have he := parked_error owner v π U sz fix nn diam i h
    dsimp [finish]; linarith
  cases b with
  | false =>
    obtain ⟨π,U,ps,pt,sz,fix⟩ := place_two s t A B st ab
    refine ⟨π,finish π,small π U sz fix,?_⟩
    intro i h
    rw [parked_modified owner v z A B s t π ps pt,hs,ht]
    simp [individualTable,finish]; ring
  | true =>
    obtain ⟨π,U,pt,ps,sz,fix⟩ := place_two t s A B st.symm ab
    refine ⟨π,finish π,small π U sz fix,?_⟩
    intro i h
    rw [parked_modified owner v z A B t s π pt ps,hs,ht]
    simp [individualTable,finish]; ring

end
end Cake.NearCubic.Exchange
