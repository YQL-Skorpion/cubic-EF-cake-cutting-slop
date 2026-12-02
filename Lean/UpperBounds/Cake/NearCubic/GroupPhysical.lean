import Cake.NearCubic.SpatialHistory
import Cake.NearCubic.GroupPlan

/-! # Returning the winning physical group division

Color errors in parent-bank units yield actual child-bank fractions, protection
against every allowed future use of a rival bank, and the unchanged open
favorite of each null buyer. -/
namespace Cake.NearCubic.GroupPlan
noncomputable section

/-- After rounding, every positive buyer's own bank is positive, the restricted
shortfall is at most τ in its units, and an outside label can be awarded all of
its bank without overtaking the buyer's matched label. -/
theorem rounded_division {γ δ τ ownPlan rivalPlan ownNow rivalNow ownBank rivalBank : ℝ}
    (hγ : 0 < γ) (hτ : 0 ≤ τ) (τ1 : τ ≤ 1)
    (hδ : 0 ≤ δ) (errorBudget : 20*δ ≤ τ*γ)
    (own : |ownNow-ownPlan| ≤ δ) (rival : |rivalNow-rivalPlan| ≤ δ)
    (bank : |ownBank-γ| ≤ δ) (other : |rivalBank-γ| ≤ δ) :
    0 < ownBank ∧
    (rivalPlan ≤ ownPlan → (rivalNow-ownNow)/ownBank ≤ τ) ∧
    (rivalPlan + 8*γ ≤ ownPlan → rivalNow + rivalBank ≤ ownNow) := by
  obtain ⟨ownL,ownU⟩ := abs_le.mp own
  obtain ⟨rivalL,rivalU⟩ := abs_le.mp rival
  obtain ⟨bankL,bankU⟩ := abs_le.mp bank
  obtain ⟨otherL,otherU⟩ := abs_le.mp other
  have err := mul_le_mul_of_nonneg_right τ1 hγ.le
  have small : 0 < ownBank := by linarith
  have scaled := mul_le_mul_of_nonneg_left (show γ-δ ≤ ownBank by linarith) hτ
  have shrink := mul_le_mul_of_nonneg_right τ1 hδ
  exact ⟨small,fun old => (div_le_iff₀ small).mpr (by nlinarith),fun gap => by linarith⟩

/-- A subgroup's stage tolerance is at least its parent's. -/
theorem tolerance_mono {j k : ℝ} (hj : 0 < j) (hjk : j ≤ k) :
    1/(1000*k)^12 ≤ 1/(1000*j)^12 :=
  one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ (by positivity)
    (mul_le_mul_of_nonneg_left hjk (by norm_num : (0:ℝ) ≤ 1000)) 12)

/-- Any portion of a null bank, including a disconnected portion of a global
mesh, has value zero to a buyer assigning the bank value zero. -/
theorem null_selection {T : Type*} {x y : ℝ} (m : Spatial.Mesh T x y) (v : Valuation)
    (bank part : T → Prop) (within : ∀ t, part t → bank t) (null : m.value v bank = 0) :
    m.value v part = 0 := by
  have none {a b : ℝ} (m' : Spatial.Mesh T a b) : m'.All (fun _ => ¬False) := by
    induction m' with
    | nil => trivial
    | tile t lt rest ih => exact ⟨id,ih⟩
  have lower := m.value_mono v (p := fun _ => False) (q := part) (fun _ h => h.elim)
  have upper := m.value_mono v within
  rw [m.value_of_none v (none m)] at lower
  rw [null] at upper
  exact le_antisymm upper lower

/-- A raw physical gap measured in parent-bank units converts back to the actual
future-bank domination inequality used by the persistent spatial ledger. -/
theorem unnormalize_protection {u oldBad oldGood bank : ℝ} (hu : 0 < u)
    (raw : oldBad/u + bank/u ≤ oldGood/u) : oldBad + bank ≤ oldGood := by
  rw [←add_div] at raw; exact (div_le_div_iff_of_pos_right hu).mp raw

/-- Return interface for the rounding procedure. The input errors concern measured
color totals in the original bank's units. The output holds in actual physical
values on every outside edge, and in the individual child's units inside. -/
theorem return_groups {T I L B : Type*} {x y : ℝ} (m : Spatial.Mesh T x y)
    (v : I → Valuation) (s : Spatial.Ledger T L B) (G : I → L → Prop) (assign : I → L)
    (group : I → B) (positive : I → Prop) (unit : I → ℝ) (plan : I → L → ℝ)
    {τ δ γ : ℝ} (hγ : 0 < γ) (hτ : 0 ≤ τ) (τ1 : τ ≤ 1) (hδ : 0 ≤ δ) (budget : 20*δ ≤ τ*γ)
    (feasible : ∀ i, G i (assign i)) (home : ∀ i, s.home (assign i) = group i)
    (units : ∀ i, positive i → 0 < unit i)
    (fixedError : ∀ i, positive i → ∀ j, |s.fixed m (v i) j/unit i-plan i j| ≤ δ)
    (bankError : ∀ i, positive i → ∀ b, |s.bank m (v i) b/unit i-γ| ≤ δ)
    (oldNear : ∀ i, positive i → ∀ j, G i j → group i = s.home j → plan i j ≤ plan i (assign i))
    (oldGap : ∀ i, positive i → ∀ j, G i j → group i ≠ s.home j → plan i j + 8*γ ≤ plan i (assign i))
    (nullBanks : ∀ i, ¬positive i → ∀ b, s.bank m (v i) b = 0)
    (nullFav : ∀ i, ¬positive i → ∀ j, G i j → s.fixed m (v i) j ≤ s.fixed m (v i) (assign i)) :
    Spatial.Protected m v s G (fun i j => G i j ∧ group i = s.home j) ∧
    (∀ i, positive i → 0 < s.bank m (v i) (group i)) ∧
    (∀ i, positive i → ∀ j, G i j → group i = s.home j →
      (s.fixed m (v i) j - s.fixed m (v i) (assign i)) / s.bank m (v i) (group i) ≤ τ) := by
  have step (i : I) (pos : positive i) (j : L) := rounded_division hγ hτ τ1 hδ budget
    (fixedError i pos (assign i)) (fixedError i pos j) (bankError i pos (group i)) (bankError i pos (s.home j))
  refine ⟨⟨fun _ _ h => h.1,?_⟩,?_,?_⟩
  · intro i j edge gone
    have out : group i ≠ s.home j := fun same => gone ⟨edge,same⟩
    refine ⟨assign i,⟨feasible i,(home i).symm⟩,?_⟩
    by_cases pos : positive i
    · exact unnormalize_protection (units i pos) ((step i pos j).2.2 (oldGap i pos j edge out))
    · rw [nullBanks i pos,add_zero]; exact nullFav i pos j edge
  · intro i pos
    have h := (step i pos (assign i)).1
    exact (div_pos_iff_of_pos_right (units i pos)).mp h
  · intro i pos j o same
    have h := (step i pos j).2.1 (oldNear i pos j o same)
    rw [←sub_div,div_div_div_cancel_right₀ (units i pos).ne'] at h
    exact h

end
end Cake.NearCubic.GroupPlan
