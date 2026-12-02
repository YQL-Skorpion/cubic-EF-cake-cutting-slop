import Cake.Cubic.CertificateScan

/-! # Private groups and greedy whole-group payments

The same threshold scan used for signed pieces gives the private groups
when applied to nonnegative tight-cell prices. The remainder of a greedy
payment is strictly smaller than one unpaid group's price. -/
namespace Cake.Cubic

noncomputable section

variable {A I : Type*}

theorem signedTotal_mono {price value : A → ℝ} (items : List A)
    (bound : ∀ a ∈ items, value a ≤ price a) :
    signedTotal value items ≤ signedTotal price items := by
  induction items with
  | nil => exact le_rfl
  | cons a items ih =>
    exact add_le_add (bound a (by simp)) (ih (fun b hb => bound b (List.mem_cons_of_mem _ hb)))

/-- Group a list of tight cells, with each output group valued in
`[u,2u]` by the owner and no higher by any observer. All grouped pieces
are disjoint occurrences in the original list. -/
theorem private_groups (a : I → A → ℝ) (owner : I) (items : List A) (u : ℝ)
    (positive : 0 < u) (small : ∀ p ∈ items, a owner p ≤ u)
    (tight : ∀ i p, p ∈ items → a i p ≤ a owner p) :
    let out := excessScan (a owner) u items
    out.1.flatten ++ out.2 = items ∧
    (∀ group ∈ out.1,
      u ≤ signedTotal (a owner) group ∧ signedTotal (a owner) group ≤ 2 * u ∧
      ∀ i, signedTotal (a i) group ≤ signedTotal (a owner) group) ∧
    signedTotal (a owner) items - u < signedTotal (a owner) out.1.flatten := by
  let out := excessScan (a owner) u items
  have all : out.1.flatten ++ out.2 = items := excessScan_conserves (a owner) u items
  have certified := excessScan_bounds (a owner) u items positive small
  refine ⟨all, fun group h => ⟨(certified.1 group h).1, (certified.1 group h).2, fun i => ?_⟩, ?_⟩
  · apply signedTotal_mono
    intro p hp
    apply tight
    rw [← all]
    exact List.mem_append_left _ (List.mem_flatten.mpr ⟨group, h, hp⟩)
  · have sum : signedTotal (a owner) out.1.flatten + signedTotal (a owner) out.2 =
        signedTotal (a owner) items := signedTotal_append _ _ _ |>.symm.trans (congrArg _ all)
    linarith [certified.2]

/-- Take complete groups in order until the next would overspend. The
unallocated tail remains in its original order. -/
def payWholeGroups (price : A → ℝ) : ℝ → List A → List A × List A
  | _, [] => ([], [])
  | credit, x :: xs =>
    if price x ≤ credit then
      let next := payWholeGroups price (credit - price x) xs
      (x :: next.1, next.2)
    else ([], x :: xs)

/-- The greedy split preserves the input and retains a nonnegative unpaid
balance. If any group remains, the balance cannot purchase its first group. -/
theorem payWholeGroups_correct (price : A → ℝ) (credit : ℝ) (items : List A) (h : 0 ≤ credit) :
    let out := payWholeGroups price credit items
    out.1 ++ out.2 = items ∧
    0 ≤ credit - signedTotal price out.1 ∧
    (∀ x xs, out.2 = x :: xs → credit - signedTotal price out.1 < price x) := by
  induction items generalizing credit with
  | nil => simp [payWholeGroups, h]
  | cons a items ih =>
    by_cases yes : price a ≤ credit
    · let rest := payWholeGroups price (credit - price a) items
      have paid := ih (credit - price a) (sub_nonneg.mpr yes)
      have total : signedTotal price (a :: rest.1) = price a + signedTotal price rest.1 := rfl
      simp only [payWholeGroups, if_pos yes]
      refine ⟨congrArg (List.cons a) paid.1, ?_, ?_⟩
      · change 0 ≤ credit - signedTotal price (a :: rest.1)
        rw [total]
        linarith [paid.2.1]
      · intro x xs eq
        change credit - signedTotal price (a :: rest.1) < price x
        rw [total]
        linarith [paid.2.2 x xs eq]
    · simp [payWholeGroups, yes, h]
      exact lt_of_not_ge yes

/-- With more stock than the credit target, the balance is strictly
less than the cap on a group's price. -/
theorem payWholeGroups_balance (price : A → ℝ) (credit cap : ℝ) (items : List A)
    (h : 0 ≤ credit) (supply : credit < signedTotal price items)
    (size : ∀ x ∈ items, price x ≤ cap) :
    let out := payWholeGroups price credit items
    0 ≤ credit - signedTotal price out.1 ∧ credit - signedTotal price out.1 < cap := by
  let out := payWholeGroups price credit items
  have good := payWholeGroups_correct price credit items h
  refine ⟨good.2.1, ?_⟩
  cases ht : out.2 with
  | nil =>
    have reconstruct : out.1 ++ out.2 = items := good.1
    have all : out.1 = items := by simpa only [ht, List.append_nil] using reconstruct
    have nonnegative : 0 ≤ credit - signedTotal price out.1 := good.2.1
    rw [all] at nonnegative
    exact ((not_le_of_gt supply) (sub_nonneg.mp nonnegative)).elim
  | cons x xs =>
    have belongs : x ∈ items := by
      rw [← good.1, ht]
      exact List.mem_append_right _ (by simp)
    exact (good.2.2 x xs ht).trans_le (size x belongs)

end
end Cake.Cubic
