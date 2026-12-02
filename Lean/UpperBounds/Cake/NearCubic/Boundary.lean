import Cake.NearCubic.LineChart
import Cake.NearCubic.Gather

/-! Realize a recorded chart coordinate on the physical cake. Only the two
parts of the single component containing the cut need new readings. -/
namespace Cake.NearCubic.Physical
noncomputable section
variable {n : ℕ}

def separate (C : List (Cell n)) (x : ℝ) :
    Dialogue (Fin n) (List (Cell n) × List (Cell n)) :=
  match C with
  | [] => .ret ([],[])
  | c::cs => if x < 2 then
      let y := boundedPoint c.interval x
      let splitLeft : Component := ⟨c.interval.left,y,le_max_left ..⟩
      let splitRight : Component := ⟨y,c.interval.right,max_le c.interval.order (min_le_right ..)⟩
      (Dialogue.gather n (fun i => readPrefix i [c] x)).bind fun vs =>
        .ret ([⟨splitLeft,vs⟩],⟨splitRight,fun i => c.mass i - vs i⟩ :: cs)
    else (separate cs (x-2)).bind fun out => .ret (c::out.1,out.2)

def Boundary (v : Fin n → Valuation) (C : List (Cell n)) (x : ℝ)
    (out : List (Cell n) × List (Cell n)) : Prop :=
  Sound v out.1 ∧ Sound v out.2 ∧
  Split (C.map Cell.interval) (out.1.map Cell.interval) (out.2.map Cell.interval) ∧
  ∀ i, total i out.1 = chartPrefix (v i) C x ∧ total i out.1 + total i out.2 = total i C

theorem separate_checked (v : Fin n → Valuation) (C : List (Cell n)) (s : Sound v C) (x : ℝ) :
    Dialogue.Checked v (Boundary v C x) n (separate C x) := by
  induction C generalizing x with
  | nil => exact .ret ⟨s,s,.start _,fun _ => ⟨rfl,by simp [total]⟩⟩
  | cons c cs ih =>
    have cell i := s c (by simp) i
    have tail : Sound v cs := fun d hd => s d (List.mem_cons_of_mem _ hd)
    have single : Sound v [c] := by
      intro a ha i; have eq : a=c := by simpa using ha
      exact eq ▸ cell i
    simp only [separate]
    split
    next here =>
      have gather := Dialogue.gather_checked v n 1 _ _
        (fun i => readPrefix_checked v i [c] single x)
      simp only [Nat.mul_one] at gather
      apply gather.bind (n := 0)
      intro vals h
      apply Dialogue.Checked.ret
      let y := boundedPoint c.interval x
      have yl : c.interval.left.val ≤ y.val := le_max_left ..
      have yr : y.val ≤ c.interval.right.val := max_le c.interval.order (min_le_right ..)
      have hv i : vals i = (v i).mass c.interval.left y := by simpa [chartPrefix,here,y] using h i
      refine ⟨?_,?_,.inside _ y yl yr _,?_⟩
      · intro d hd i
        simp only [List.mem_singleton] at hd; subst d
        exact hv i
      · intro d hd i
        rcases List.mem_cons.mp hd with rfl | mem
        · change c.mass i - vals i = (v i).mass y c.interval.right
          have a := (v i).mass_add yl yr
          have old : c.mass i = (v i).mass c.interval.left c.interval.right := cell i
          linarith [hv i]
        · exact tail _ mem i
      · intro i
        simp only [chartPrefix,here,if_true,total,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
        exact ⟨hv i,by ring⟩
    next later =>
      simpa using (ih tail (x-2)).bind (fun out => Dialogue.ret (c::out.1,out.2)) (n := 0)
        (p' := Boundary v (c::cs) x) (by
        rintro ⟨L,R⟩ ⟨sL,sR,hSplit,record⟩
        apply Dialogue.Checked.ret
        refine ⟨?_,sR,.head _ hSplit,?_⟩
        · intro d hd i
          rcases List.mem_cons.mp hd with rfl | ht
          · exact cell i
          · exact sL d ht i
        · intro i
          obtain ⟨left,cons⟩ := record i
          change c.mass i + total i L = chartPrefix (v i) (c::cs) x ∧
            c.mass i + total i L + total i R = c.mass i + total i cs
          simp only [chartPrefix,later,if_false]
          dsimp only at left cons
          rw [←cell i]; exact ⟨by rw [left],by linarith⟩)

end
end Cake.NearCubic.Physical
