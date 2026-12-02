import Cake.NearCubic.Oracle

/-! How a cut on an ordered list of disjoint physical intervals uses at most
one ordinary cut after the endpoint readings have been tabulated. -/
namespace Cake.NearCubic
open Set Cake.IntervalRW
noncomputable section

structure Component where
  left : UnitPoint
  right : UnitPoint
  order : left.val ≤ right.val

abbrev Chart := List Component

def Component.value (v : Valuation) (c : Component) := v.mass c.left c.right
def Chart.value (v : Valuation) (C : Chart) := (C.map (Component.value v)).sum

theorem Chart.value_nonneg (v : Valuation) (C : Chart) : 0 ≤ Chart.value v C := by
  induction C with
  | nil => rfl
  | cons c Cs ih => exact add_nonneg (v.mass_nonneg ..) ih

theorem Chart.value_append (v : Valuation) (L R : Chart) :
    Chart.value v (L ++ R) = Chart.value v L + Chart.value v R := by simp [Chart.value]

/-- Search the *numbers* in the ledger. The first case needs no query. In
the second case the requested value is strictly inside a physical component. -/
theorem locate {C : Chart} (v : Valuation) {z : ℝ} (hz : 0 ≤ z) (fits : z ≤ Chart.value v C) :
    (∃ L R : Chart, C = L ++ R ∧ Chart.value v L = z) ∨
    ∃ (L : Chart) (c : Component) (R : Chart), C = L ++ c :: R ∧
      Chart.value v L < z ∧ z < Chart.value v L + c.value v := by
  induction C generalizing z with
  | nil =>
    exact Or.inl ⟨[],[],rfl,le_antisymm hz fits⟩
  | cons c C ih =>
    by_cases zero : z = 0
    · exact Or.inl ⟨[],c::C,rfl,zero.symm⟩
    by_cases inside : z < c.value v
    · exact Or.inr ⟨[],c,C,rfl,lt_of_le_of_ne hz (Ne.symm zero),by simpa [Chart.value] using inside⟩
    have ht : z - c.value v ≤ Chart.value v C := by
      change z ≤ c.value v + Chart.value v C at fits
      linarith
    rcases ih (sub_nonneg.mpr (le_of_not_gt inside)) ht with ⟨L,R,eq,hL⟩ | ⟨L,d,R,eq,lo,hi⟩
    · exact Or.inl ⟨c::L,R,by simp [eq],by change c.value v + Chart.value v L = z; linarith⟩
    · exact Or.inr ⟨c::L,d,R,by simp [eq],by change c.value v + Chart.value v L < z; linarith,
        by change z < c.value v + Chart.value v L + d.value v; linarith⟩

/-- On an interior target every legal physical reply lies in this component,
including when the valuation is flat at the requested ordinate. -/
theorem interior_reply {ι : Type*} (F : ι → Valuation) (i : ι) (c : Component)
    (a : RequestedValue) (positive : 0 < a.val) (fits : a.val < c.value (F i))
    {r : Reply} (legal : LegalReply F (.cut i c.left a) r) :
    ∃ y : UnitPoint, r = .cut (some (y : ℝ)) ∧ c.left.val < y.val ∧ y.val < c.right.val ∧
      (F i).mass c.left y = a.val := by
  cases legal with
  | cut _ _ _ y within amount =>
    have yl : c.left.val < y := by
      rcases within.1.eq_or_lt with eq | lt
      · rw [← eq, Valuation.mass_self] at amount; linarith
      · exact lt
    have yr : y < c.right.val := by
      by_contra! rev
      have add := (F i).mass_add c.order rev
      have nn := (F i).mass_nonneg c.right y
      change a.val < (F i).mass c.left c.right at fits
      linarith
    exact ⟨⟨y,c.left.property.1.trans within.1,within.2⟩,rfl,yl,yr,amount⟩
  | failed _ _ _ tooLarge =>
    have add := (F i).mass_add c.order c.right.property.2
    have nn := (F i).mass_nonneg c.right 1
    change a.val < (F i).mass c.left c.right at fits
    linarith

end
end Cake.NearCubic
