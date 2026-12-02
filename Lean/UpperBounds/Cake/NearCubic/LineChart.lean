import Cake.NearCubic.PhysicalCut

/-! A virtual coordinate on a disconnected chart. Component number j occupies
the coordinates 2j+x, where x is its physical coordinate. The spaces between
components have constant prefix value. A private mark or prefix reading costs
at most one ordinary query, independent of the number of components. -/

namespace Cake.NearCubic.Physical
open Set IntervalRW
noncomputable section
variable {n : ℕ}

def boundedPoint (c : Component) (x : ℝ) : UnitPoint :=
  ⟨max c.left.val (min x c.right.val),
   c.left.property.1.trans (le_max_left ..), max_le c.left.property.2 ((min_le_right ..).trans c.right.property.2)⟩

private theorem bounds (c : Component) (x : ℝ) :
    c.left.val ≤ (boundedPoint c x).val ∧ (boundedPoint c x).val ≤ c.right.val :=
  ⟨le_max_left ..,max_le c.order (min_le_right ..)⟩

def chartPrefix (v : Valuation) : List (Cell n) → ℝ → ℝ
  | [], _ => 0
  | c::cs,x => if x < 2 then v.mass c.interval.left (boundedPoint c.interval x)
                else c.interval.value v + chartPrefix v cs (x-2)

theorem prefix_nonneg (v : Valuation) (C : List (Cell n)) (x : ℝ) : 0 ≤ chartPrefix v C x := by
  induction C generalizing x with
  | nil => rfl
  | cons c cs ih =>
    simp only [chartPrefix]
    split
    · exact v.mass_nonneg ..
    · exact add_nonneg (v.mass_nonneg ..) (ih _)

private theorem leftCap (v : Valuation) (c : Component) (x : ℝ) :
    v.mass c.left (boundedPoint c x) ≤ c.value v := by
  have b := bounds c x
  have a := v.mass_add b.1 b.2
  change _ ≤ v.mass c.left c.right
  linarith [v.mass_nonneg (boundedPoint c x) c.right]

theorem prefix_mono (v : Valuation) (C : List (Cell n)) : Monotone (chartPrefix v C) := by
  induction C with
  | nil => exact monotone_const
  | cons c cs ih =>
    intro x y order
    simp only [chartPrefix]
    split <;> rename_i h <;> split <;> rename_i h'
    · have p : (boundedPoint c.interval x).val ≤ (boundedPoint c.interval y).val :=
        max_le_max_left _ (min_le_min_right _ order)
      have a := v.mass_add (bounds c.interval x).1 p
      linarith [v.mass_nonneg (boundedPoint c.interval x) (boundedPoint c.interval y)]
    · exact (leftCap v _ _).trans (le_add_of_nonneg_right (prefix_nonneg ..))
    · linarith
    · exact add_le_add_right (ih (sub_le_sub_right order 2)) _

theorem prefix_zero (v : Valuation) (C : List (Cell n)) : chartPrefix v C 0 = 0 := by
  cases C with
  | nil => rfl
  | cons c cs =>
    have eq : (boundedPoint c.interval 0).val = c.interval.left.val :=
      max_eq_left ((min_le_left ..).trans c.interval.left.property.1)
    simp [chartPrefix,eq]

/-- Only the component meeting the coordinate may need a new evaluation. -/
def readPrefix (i : Fin n) : List (Cell n) → ℝ → Dialogue (Fin n) ℝ
  | [],_ => .ret 0
  | c::cs,x => if x < 2 then
      let y := boundedPoint c.interval x
      .ask (.eval i c.interval.left y (bounds c.interval x).1) (fun
        | .value t => .ret t | _ => .ret 0)
    else (readPrefix i cs (x-2)).bind fun t => .ret (c.mass i + t)

theorem readPrefix_checked (v : Fin n → Valuation) (i : Fin n) (C : List (Cell n))
    (s : Sound v C) (x : ℝ) :
    Dialogue.Checked v (fun t => t = chartPrefix (v i) C x) 1 (readPrefix i C x) := by
  induction C generalizing x with
  | nil => exact .ret rfl
  | cons c cs ih =>
    have tail : Sound v cs := fun d hd => s d (List.mem_cons_of_mem _ hd)
    simp only [readPrefix,chartPrefix]
    split
    · apply Dialogue.Checked.ask
      intro _ legal; cases legal; exact .ret rfl
    · simpa using (ih tail (x-2)).bind (fun t => Dialogue.ret (c.mass i + t)) (n := 0)
        (p' := fun t => t = c.interval.value (v i) + chartPrefix (v i) cs (x-2))
        (by rintro _ rfl; apply Dialogue.Checked.ret; rw [s c (by simp)])

def mark (i : Fin n) : List (Cell n) → ℝ → Dialogue (Fin n) ℝ
  | [],_ => .ret 0
  | c::cs,a =>
    if a ≤ 0 then .ret 0
    else if c.mass i ≤ a then
      (mark i cs (a-c.mass i)).bind (fun x => .ret (2+x))
    else .ask (.cut i c.interval.left ⟨max a 0,le_max_right ..⟩) (fun
      | .cut (some x) => .ret x | _ => .ret 0)

/-- The ordinary cut reply is never forced to be a chosen generalized inverse
of the measure. Every reply supplies the target and a valid chart coordinate. -/
theorem mark_checked (v : Fin n → Valuation) (i : Fin n) (C : List (Cell n))
    (s : Sound v C) (a : ℝ) (lo : 0 ≤ a) (fits : a ≤ total i C) :
    Dialogue.Checked v (fun x => 0 ≤ x ∧ chartPrefix (v i) C x = a) 1 (mark i C a) := by
  induction C generalizing a with
  | nil =>
    have zero : a = 0 := le_antisymm fits lo
    exact .ret ⟨le_rfl,zero.symm⟩
  | cons c cs ih =>
    have tail : Sound v cs := fun d hd => s d (List.mem_cons_of_mem _ hd)
    have cell := s c (by simp) i
    simp only [mark]
    split
    next h => exact .ret ⟨le_rfl,(prefix_zero ..).trans (le_antisymm lo h)⟩
    next h =>
      split
      next ge =>
        have lim : a-c.mass i ≤ total i cs := by
          change a ≤ c.mass i + total i cs at fits; linarith
        have recMark := ih tail _ (sub_nonneg.mpr ge) lim
        simpa using recMark.bind (fun x => Dialogue.ret (2+x)) (n := 0)
          (p' := fun x => 0 ≤ x ∧ chartPrefix (v i) (c::cs) x = a) (by
          rintro x ⟨hx,value⟩
          apply Dialogue.Checked.ret
          refine ⟨by linarith,?_⟩
          rw [chartPrefix,if_neg (by linarith),show 2+x-2=x by ring,value,←cell]; ring)
      next lt =>
        apply Dialogue.Checked.ask
        intro r legal
        have mx := max_eq_left lo
        obtain ⟨y,rfl,yl,yr,amount⟩ := interior_reply v i c.interval _
          (by simpa [mx] using lt_of_not_ge h)
          (by simpa [mx,←cell] using lt_of_not_ge lt) legal
        apply Dialogue.Checked.ret
        refine ⟨y.property.1,?_⟩
        have ylt : y.val < 2 := by linarith [y.property.2]
        simpa [chartPrefix,ylt,boundedPoint,min_eq_left yr.le,max_eq_right yl.le,mx] using amount

end
end Cake.NearCubic.Physical
