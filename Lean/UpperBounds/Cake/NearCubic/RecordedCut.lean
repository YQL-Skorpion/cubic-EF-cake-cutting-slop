import Cake.NearCubic.Boundary

/-! Split at an already recorded chart coordinate, using its cached vector
of readings. No scalar query is made. Earlier coordinates retain their
meaning in the left chart. -/
namespace Cake.NearCubic.Physical
noncomputable section
variable {n : ℕ}

def recordedCut : List (Cell n) → ℝ → (Fin n → ℝ) → List (Cell n) × List (Cell n)
  | [],_,_ => ([],[])
  | c::cs,x,vs => if x<2 then
      let y := boundedPoint c.interval x
      ([⟨⟨c.interval.left,y,le_max_left ..⟩,vs⟩],
        ⟨⟨y,c.interval.right,max_le c.interval.order (min_le_right ..)⟩,fun i => c.mass i-vs i⟩ :: cs)
    else let rest := recordedCut cs (x-2) (fun i => vs i-c.mass i)
         (c::rest.1,rest.2)

theorem recordedCut_boundary (v : Fin n → Valuation) (C : List (Cell n)) (s : Sound v C)
    (x : ℝ) (vs : Fin n → ℝ) (obs : ∀ i, vs i = chartPrefix (v i) C x) :
    Boundary v C x (recordedCut C x vs) := by
  induction C generalizing x vs with
  | nil => exact ⟨s,s,.start _,fun _ => ⟨rfl,by simp [total,recordedCut]⟩⟩
  | cons c cs ih =>
    have cell i := s c (by simp) i
    have tail : Sound v cs := fun d hd => s d (List.mem_cons_of_mem _ hd)
    by_cases here : x<2
    · simp only [recordedCut,here,if_true]
      let y := boundedPoint c.interval x
      have yl : c.interval.left.val ≤ y.val := le_max_left ..
      have yr : y.val ≤ c.interval.right.val := max_le c.interval.order (min_le_right ..)
      have lv i : vs i = (v i).mass c.interval.left y := by simpa [y,chartPrefix,here] using obs i
      refine ⟨?_,?_,.inside _ y yl yr _,?_⟩
      · intro d hd i; simp only [List.mem_singleton] at hd; subst d; exact lv i
      · intro d hd i
        rcases List.mem_cons.mp hd with rfl|h
        · change c.mass i-vs i = (v i).mass y c.interval.right
          have old : c.mass i=(v i).mass c.interval.left c.interval.right := cell i
          linarith [(v i).mass_add yl yr,lv i]
        · exact tail _ h i
      · intro i
        simp only [chartPrefix,here,if_true,total,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
        exact ⟨lv i,by ring⟩
    · let r := recordedCut cs (x-2) (fun i => vs i-c.mass i)
      have rr := ih tail (x-2) (fun i => vs i-c.mass i) (by
        intro i; rw [obs i,chartPrefix,if_neg here,←cell]; ring)
      change Boundary v cs (x-2) r at rr
      rcases rr with ⟨left,right,cut,am⟩
      simp only [recordedCut,here,if_false]
      refine ⟨?_,right,.head _ cut,?_⟩
      · intro d hd i
        rcases List.mem_cons.mp hd with rfl|h
        · exact cell i
        · exact left _ h i
      · intro i
        change c.mass i + total i r.1 = chartPrefix (v i) (c::cs) x ∧
          c.mass i + total i r.1 + total i r.2 = c.mass i + total i cs
        simp only [chartPrefix,here,if_false,←cell]
        exact ⟨by rw [(am i).1],by linarith [(am i).2]⟩

private theorem clamp_earlier (L R x y : ℝ) (h : y≤x) :
    max L (min y (max L (min x R))) = max L (min y R) := by
  simp only [min_def,max_def]; split_ifs <;> linarith

theorem recordedCut_earlier (v : Valuation) (C : List (Cell n)) {x y : ℝ} (vs : Fin n → ℝ) (order : y≤x) :
    chartPrefix v (recordedCut C x vs).1 y = chartPrefix v C y := by
  induction C generalizing x y vs with
  | nil => rfl
  | cons c cs ih =>
    by_cases cut : x<2
    · have before := order.trans_lt cut
      simp only [recordedCut,cut,if_true,chartPrefix,before,boundedPoint]
      rw [clamp_earlier _ _ _ _ order]
    · simp only [recordedCut,cut,if_false,chartPrefix]
      split
      · rfl
      · rw [ih _ (sub_le_sub_right order 2)]

end
end Cake.NearCubic.Physical
