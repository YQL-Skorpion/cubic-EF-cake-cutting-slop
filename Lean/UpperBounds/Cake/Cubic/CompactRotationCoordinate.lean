import Cake.Cubic.CompactCouponValueLaw

/-! Numeric transport from a parent-rotated list back to the unrotated
owner-value coordinate used to measure a compact coupon's bad sets. -/

namespace Cake.Cubic

open NearCubic NearCubic.Physical
open scoped Classical BigOperators
noncomputable section

variable {n : ℕ}

theorem total_flatten_signed (owner : Fin n) (groups : List (PricedGroup n)) :
    total owner groups.flatten = signedTotal (total owner) groups := by
  induction groups with
  | nil => rfl
  | cons g rest ih => simp [signedTotal,total_append, ih]

set_option maxHeartbeats 1600000 in
theorem compactCycle_tagLower_eq (owner : Fin n) (groups : List (PricedGroup n))
    (j : Fin groups.length) (positive : 0 < total owner groups.flatten) :
    tagLower (compactCycleWeights owner groups) j * total owner groups.flatten =
      signedTotal (total owner) (groups.take j.val) := by
  unfold tagLower compactCycleWeights
  rw [← Finset.sum_div, div_mul_cancel₀ _ positive.ne']
  let taken := groups.take j.val
  have size : taken.length = j.val := by simp [taken,List.length_take]
  have sums : (∑ i ∈ Finset.Iio j, total owner (groups.get i)) =
      ∑ i : Fin taken.length, total owner (taken.get i) := by
    refine Finset.sum_bij (fun i hi => ⟨i.val,?bound⟩) ?inSet ?inj ?surj ?same
    · rw [size]
      exact (show i < j from Finset.mem_Iio.mp hi)
    · exact fun _ _ => Finset.mem_univ _
    · intro a _ b _ eq
      exact Fin.ext (congrArg (fun i : Fin taken.length => i.val) eq)
    · intro a _
      have inOriginal : a.val < groups.length := (a.isLt.trans_eq size).trans j.isLt
      exact ⟨⟨a.val,inOriginal⟩, Finset.mem_Iio.mpr (a.isLt.trans_eq size), Fin.ext rfl⟩
    · intro a ha
      have fits : a.val < (groups.take j.val).length := by
        change a.val < taken.length
        rw [size]
        exact (show a < j from Finset.mem_Iio.mp ha)
      simp only [List.get_eq_getElem]
      change total owner groups[a.val] = total owner ((groups.take j.val)[a.val]'fits)
      rw [List.getElem_take]
  rw [sums, ← Fin.sum_ofFn]
  unfold signedTotal
  change (List.ofFn (total owner ∘ taken.get)).sum = _
  rw [← List.map_ofFn,List.ofFn_get]

/-- If an item at a specified position lies in a left list, the left list
can be split at that item with an exact prefix. -/
private theorem split_at_get {G : Type*} (ls : List G) {j : ℕ} {g : G} (found : ls[j]? = some g) :
    ls = ls.take j ++ g :: ls.drop (j+1) := by
  obtain ⟨fit,value⟩ := List.getElem?_eq_some_iff.mp found
  calc
    ls = ls.take j ++ ls.drop j := (List.take_append_drop ..).symm
    _ = _ := by rw [List.drop_eq_getElem_cons fit, value]

set_option maxHeartbeats 2500000 in
theorem rotatedParent_coordinate {G : Type*} (price : G → ℝ) (stock : List G)
    (nonnegative : ∀ g ∈ stock, 0 ≤ price g) (j : Fin stock.length)
    (left right : List G) (g : G) (layout : stock.rotate j.val = left ++ g :: right)
    (y : ℝ) (ylo : 0 ≤ y) (yhi : y ≤ price g)
    (awaySeam : signedTotal price left + y ≠ signedTotal price (stock.drop j.val)) :
    ∃ before after, stock = before ++ g :: after ∧
      signedTotal price before + y =
        if signedTotal price (stock.take j.val) + (signedTotal price left + y) < signedTotal price stock then
          signedTotal price (stock.take j.val) + (signedTotal price left + y)
        else signedTotal price (stock.take j.val) + (signedTotal price left + y) - signedTotal price stock := by
  let P := stock.take j.val
  let Q := stock.drop j.val
  have original : stock = P ++ Q := (List.take_append_drop ..).symm
  have spun : Q ++ P = left ++ g :: right := by
    rwa [List.rotate_eq_drop_append_take j.isLt.le] at layout
  have left_eq : (Q ++ P).take left.length = left := by rw [spun]; simp
  have atG : (Q ++ P)[left.length]? = some g := by
    rw [spun, List.getElem?_append_right (by rfl), Nat.sub_self]
    rfl
  have basePrices : signedTotal price stock = signedTotal price P + signedTotal price Q := by
    rw [original,signedTotal_append]
  have sum_nonnegative (ls : List G) (contained : ∀ g ∈ ls, g ∈ stock) : 0 ≤ signedTotal price ls := by
    apply List.sum_nonneg
    intro x hx
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hx
    exact nonnegative _ (contained _ hp)
  change ∃ before after, stock = before ++ g :: after ∧
    signedTotal price before + y =
      if signedTotal price P + (signedTotal price left + y) < signedTotal price stock then
        signedTotal price P + (signedTotal price left + y)
      else signedTotal price P + (signedTotal price left + y) - signedTotal price stock
  by_cases front : left.length < Q.length
  · have qAt : Q[left.length]? = some g := by
      rwa [List.getElem?_append_left front] at atG
    have initialPart : left = Q.take left.length := by
      rw [List.take_append_of_le_length front.le] at left_eq
      exact left_eq.symm
    have qSplit := split_at_get Q qAt
    rw [← initialPart] at qSplit
    have final_nonneg : 0 ≤ signedTotal price (Q.drop (left.length+1)) :=
      sum_nonnegative _ fun k hk => List.mem_of_mem_drop (List.mem_of_mem_drop hk)
    have before : signedTotal price left + y ≤ signedTotal price Q := by
      rw [qSplit,signedTotal_append]
      change _ ≤ signedTotal price left + (price g + signedTotal price (Q.drop (left.length+1)))
      linarith only [yhi,final_nonneg]
    have flip : signedTotal price P + (signedTotal price left + y) < signedTotal price stock := by
      rw [basePrices]
      have strict := lt_of_le_of_ne before awaySeam
      linarith only [strict]
    refine ⟨P ++ left,Q.drop (left.length+1),?_,?_⟩
    · simpa only [List.append_assoc] using original.trans (congrArg (P ++ ·) qSplit)
    · simp only [if_pos flip,signedTotal_append,add_assoc]
  · have past := Nat.le_of_not_gt front
    let i := left.length-Q.length
    have pAt : P[i]? = some g := by rwa [List.getElem?_append_right past] at atG
    have pSplit := split_at_get P pAt
    have initialPart : left = Q ++ P.take i := by
      rw [List.take_append, List.take_of_length_le past] at left_eq
      exact left_eq.symm
    have prev_good : 0 ≤ signedTotal price (P.take i) :=
      sum_nonnegative _ fun k hk => List.mem_of_mem_take (List.mem_of_mem_take hk)
    have after : signedTotal price Q ≤ signedTotal price left + y := by
      rw [initialPart,signedTotal_append]
      linarith only [prev_good,ylo]
    have flip : ¬ signedTotal price P + (signedTotal price left + y) < signedTotal price stock := by
      rw [basePrices]
      linarith only [after]
    refine ⟨P.take i,P.drop (i+1) ++ Q,?_,?_⟩
    · simpa only [List.append_assoc,List.cons_append] using original.trans (congrArg (· ++ Q) pSplit)
    · rw [if_neg flip,basePrices,initialPart,signedTotal_append]
      ring

end
end Cake.Cubic
