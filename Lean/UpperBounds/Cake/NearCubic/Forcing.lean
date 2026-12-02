import Cake.NearCubic.Matching
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! Forcing losses and simultaneous price support (Lemma 7). -/
namespace Cake.NearCubic.Matching
open Finset
noncomputable section
variable {α : Type*} [Fintype α] [Nonempty α]

def slack (a : α → α → ℝ) (M : Equiv.Perm α) (p : α → ℝ) (i j : α) : ℝ :=
  (a i (M i) + p (M i)) - (a i j + p j)

/-- Quantifying over all matchings containing an edge avoids choosing one of
several equally good forced matchings. -/
def LossAtLeast (G : α → α → Prop) (a : α → α → ℝ) (M : Equiv.Perm α)
    (u : ℝ) (i j : α) : Prop :=
  ∀ σ : Equiv.Perm α, Feasible G σ → σ i = j → u ≤ welfare a M - welfare a σ

omit [Nonempty α] in
theorem sum_slack (a : α → α → ℝ) (M σ : Equiv.Perm α) (p : α → ℝ) :
    ∑ i, slack a M p i (σ i) = welfare a M - welfare a σ := by
  simp only [slack, welfare, Finset.sum_sub_distrib, Finset.sum_add_distrib, Equiv.sum_comp]
  ring

omit [Nonempty α] in
theorem slack_bounds_forcing (G : α → α → Prop) (a : α → α → ℝ) (M : Equiv.Perm α)
    (p : α → ℝ) (support : Supports G a M p) (i j : α) :
    LossAtLeast G a M (slack a M p i j) i j := by
  rintro σ hσ rfl
  rw [← sum_slack a M σ p]
  exact Finset.single_le_sum (fun h _ => sub_nonneg.mpr (support h _ (hσ h))) (Finset.mem_univ i)

theorem loss_exposes_edge (G : α → α → Prop) (a : α → α → ℝ) (M σ : Equiv.Perm α)
    (p : α → ℝ) (support : Supports G a M p) {z : ℝ} (large : z ≤ welfare a M - welfare a σ) :
    ∃ i, LossAtLeast G a M (z / Fintype.card α) i (σ i) := by
  classical
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ
    (fun j => slack a M p j (σ j)) Finset.univ_nonempty
  have upper := Finset.sum_le_sum (s := Finset.univ) hi
  rw [sum_slack, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at upper
  have hdiv : z / Fintype.card α ≤ slack a M p i (σ i) :=
    (div_le_iff₀ (by exact_mod_cast Fintype.card_pos (α := α))).mpr
      (by simpa only [mul_comm] using large.trans upper)
  exact ⟨i, fun T f e => hdiv.trans (slack_bounds_forcing G a M p support i (σ i) T f e)⟩

theorem simultaneous_credits (G : α → α → Prop) (a : α → α → ℝ)
    (M B : Equiv.Perm α) (opt : Optimal G a M) (feas : Feasible G B)
    {t u : ℝ} (ht : 0 ≤ t) (hu : 0 < u) (near : NearFavorite G a B t) :
    ∃ p : α → ℝ, (∀ i, 0 ≤ p i) ∧ Supports G a M p ∧
      (∑ j, p j) ≤ (Fintype.card α : ℝ)^3 * (t + u / Fintype.card α) ∧
      ∀ i j, G i j → LossAtLeast G a M u i j → u / Fintype.card α ≤ slack a M p i j := by
  classical
  let k : ℝ := Fintype.card α
  have hk : 0 < k := by dsimp [k]; exact_mod_cast Fintype.card_pos (α := α)
  let fee := u / k
  have hfee : 0 ≤ fee := (div_pos hu hk).le
  let bump := fun i j => if LossAtLeast G a M u i j then fee else 0
  let raised := fun i j => a i j + bump i j
  have bump0 i j : 0 ≤ bump i j := by simp only [bump]; split <;> first | exact hfee | exact le_rfl
  have bumpcap i j : bump i j ≤ fee := by simp only [bump]; split <;> first | exact hfee | exact le_rfl
  have base i : ¬LossAtLeast G a M u i (M i) := by
    intro h
    have hf := h M opt.1 rfl
    linarith
  have nom i : bump i (M i) = 0 := if_neg (base i)
  have wm : welfare raised M = welfare a M := by simp [welfare, raised, nom]
  have oraised : Optimal G raised M := by
    refine ⟨opt.1, ?_⟩
    intro σ hσ
    rw [wm]
    by_cases has : ∃ i, LossAtLeast G a M u i (σ i)
    · obtain ⟨i, hi⟩ := has
      have d := hi σ hσ rfl
      have b := Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) => bumpcap j (σ j))
      have kf : k * fee = u := by dsimp [fee]; field_simp
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at b
      change (∑ j, bump j (σ j)) ≤ k * fee at b
      simp only [welfare, raised, Finset.sum_add_distrib] at d ⊢
      linarith
    · have none j : bump j (σ j) = 0 := if_neg (fun hj => has ⟨j,hj⟩)
      simpa [welfare, raised, none] using opt.2 σ hσ
  have near' : NearFavorite G raised B (t + fee) := by
    intro i j hij
    dsimp [raised]
    linarith [near i j hij, bump0 i (B i), bumpcap i j]
  obtain ⟨p, p0, sup, caps, _⟩ := supporting_matching G raised M B oraised feas
    (add_nonneg ht hfee) near'
  refine ⟨p, p0, ?_, ?_, ?_⟩
  · intro i j hij
    have h := sup i j hij
    simp [raised, nom] at h
    linarith [bump0 i j]
  · have h := Finset.sum_le_sum (s := univ) (fun i _ => caps i)
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
    change (∑ j, p j) ≤ k ^ 3 * (t + fee)
    calc _ ≤ k * (k ^ 2 * (t + fee)) := h
         _ = _ := by ring
  · intro i j hij hl
    have h := sup i j hij
    simp [raised, bump, hl, base] at h
    change fee ≤ a i (M i) + p (M i) - (a i j + p j)
    linarith

end
end Cake.NearCubic.Matching
