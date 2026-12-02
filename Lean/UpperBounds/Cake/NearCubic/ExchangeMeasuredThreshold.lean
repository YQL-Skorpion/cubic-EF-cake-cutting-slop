import Cake.NearCubic.ExchangeSearchDialogue

/-! The positive-target lists, matching tests, and certified measured prefix
of §3, as a single ordinary scalar-query tree. All values are in the buyers'
native units. The comparisons are invariant under a positive row rescaling. -/
namespace Cake.NearCubic.Slots
open Physical Dialogue Finset
open Classical
noncomputable section
variable {n : ℕ} {S : Type} [Fintype S] [DecidableEq S]

def targets (d : Fin n → S → S → ℝ) (q : ℝ) : Finset (Target n) :=
  ((univ : Finset (Fin n × (S × S))).filter (fun a => 0 < d a.1 a.2.1 a.2.2)).image
    fun a => (a.1,d a.1 a.2.1 a.2.2 / q)

theorem mem_targets {d : Fin n → S → S → ℝ} {q : ℝ} {a : Target n} :
    a ∈ targets d q ↔ ∃ s t, 0 < d a.1 s t ∧ a.2 = d a.1 s t/q := by
  constructor
  · rintro h
    obtain ⟨⟨i,s,t⟩,pos,eq⟩ := mem_image.mp h
    subst a; exact ⟨s,t,(mem_filter.mp pos).2,rfl⟩
  · rintro ⟨s,t,pos,rep⟩
    refine mem_image.mpr ⟨(a.1,(s,t)),mem_filter.mpr ⟨mem_univ _,pos⟩,?_⟩
    exact Prod.ext rfl rep.symm

theorem target_count (d : Fin n → S → S → ℝ) (q : ℝ) :
    (targets d q).card ≤ n*(Fintype.card S)^2 := by
  calc (targets d q).card ≤ _ := card_image_le
       _ ≤ _ := card_filter_le _ _
       _ = n*(Fintype.card S)^2 := by simp [pow_two]

def Many (R : S → S → Prop) (r : ℕ) := ∃ P, Pairing R P ∧ r ≤ P.card

def Border (d : Fin n → S → S → ℝ) (b : Fin n → ℝ) (q : ℝ) (r : ℕ) :=
  Many (Weak d b q) r ∧ ¬Many (Strict d b q) r

def matchingTest (d : Fin n → S → S → ℝ) (q : ℝ) (r : ℕ) (b : Fin n → ℝ) : Option Bool :=
  if Many (Strict d b q) r then some true
  else if Many (Weak d b q) r then none else some false

def measuredThreshold (C : List (Cell n)) (d : Fin n → S → S → ℝ) (q : ℝ) (r : ℕ) :
    Dialogue (Fin n) (ℝ × (Fin n → ℝ)) :=
  let T := targets d q
  markSearch C (matchingTest d q r) ((T.card^3).log2+1) T

/-- The search operates on the first mint slot as the search parent. It
returns both its physical coordinate and all its buyer readings. Every
branch has at most `2n (1+log₂(#targets³))` scalar queries. -/
theorem measuredThreshold_checked (v : Fin n → Valuation) (C : List (Cell n)) (sound : Sound v C)
    (d : Fin n → S → S → ℝ) {q : ℝ} (hq : 0 < q) {r : ℕ} (hr : 0 < r)
    (enough : Many (fun s t => ∃ i, 0 < d i s t) r)
    {w₀ : ℝ} (fits : ∀ i s t, 0 < d i s t →
      d i s t/q < chartPrefix (v i) C w₀ ∧ d i s t/q ≤ total i C) :
    Checked v (fun out => 0 < out.1 ∧ out.1 < w₀ ∧
      (∀ i, out.2 i = chartPrefix (v i) C out.1) ∧ Border d out.2 q r)
      (2*n*((((targets d q).card)^3).log2+1)) (measuredThreshold C d q r) := by
  let T := targets d q
  let b := fun i => chartPrefix (v i) C
  let answer := fun x => Border d (fun i => b i x) q r
  have room (a : Target n) (ha : a ∈ T) : 0 ≤ a.2 ∧ a.2 ≤ total a.1 C := by
    obtain ⟨s,t,pos,sz⟩ := mem_targets.mp ha
    rw [sz]; exact ⟨(div_pos pos hq).le,(fits _ _ _ pos).2⟩
  have inv : ContainsAnswer b T T answer := by
    intro m proper
    let marks := fun i s t => m (i,d i s t/q)
    have legal (i s t) (h : 0 < d i s t) : q*b i (marks i s t) = d i s t := by
      have key : (i,d i s t/q) ∈ T := mem_targets.mpr ⟨s,t,h,rfl⟩
      have read := proper _ key
      dsimp [marks]
      rw [read]
      field_simp
    obtain ⟨x,⟨i,s,t,pos,eq⟩,weak,strict⟩ := marked_threshold d q hq b
      (fun i => prefix_mono (v i) C) marks legal hr enough
    refine ⟨(i,d i s t/q),mem_targets.mpr ⟨s,t,pos,rfl⟩,?_⟩
    change Border d (fun i => b i (marks _ _ _)) q r
    rw [←eq]
    exact ⟨weak,fun ⟨P,hP,sz⟩ => (not_lt_of_ge sz) (strict _ hP)⟩
  have test (x : ℝ) : match matchingTest d q r (fun i => b i x) with
      | none => answer x
      | some side => ∀ y, answer y → if side then x < y else y < x := by
    by_cases heavy : Many (Strict d (fun i => b i x) q) r
    · simp only [matchingTest,if_pos heavy,if_true]
      intro y hy
      apply (locate_side d hq.le b (fun i => prefix_mono (v i) C) hy.1 ?_).1 heavy
      intro P hP; by_contra! h; exact hy.2 ⟨P,hP,h⟩
    · by_cases weak : Many (Weak d (fun i => b i x) q) r
      · simpa only [matchingTest,if_neg heavy,if_pos weak] using (show answer x from ⟨weak,heavy⟩)
      · simp only [matchingTest,if_neg heavy,if_neg weak,reduceCtorEq,if_false]
        intro y hy
        have sy : ∀ P, Pairing (Strict d (fun i => b i y) q) P → P.card < r := by
          intro P hP; by_contra! h; exact hy.2 ⟨P,hP,h⟩
        apply (locate_side d hq.le b (fun i => prefix_mono (v i) C) hy.1 sy).2
        intro P hP; by_contra! h; exact weak ⟨P,hP,h⟩
  have good := markSearch_checked v C sound (matchingTest d q r) answer T room test _ T
    (Subset.rfl) inv le_rfl
  apply checked_post good
  rintro out ⟨hx,values,a,ha,marked⟩
  obtain ⟨s,t,pos,sz⟩ := mem_targets.mp ha
  have v0 := prefix_zero (v a.1) C
  have endCap := (fits _ _ _ pos).1
  have zero : 0 < out.1 := by
    by_contra! neg
    have h := prefix_mono (v a.1) C neg
    linarith [div_pos pos hq]
  have interior : out.1 < w₀ := by
    by_contra! late
    have h := prefix_mono (v a.1) C late
    linarith
  exact ⟨zero,interior,values,(funext values).symm ▸ hx⟩

end
end Cake.NearCubic.Slots
