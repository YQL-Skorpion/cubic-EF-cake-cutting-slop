import Cake.Cubic.CreditsMenu
import Mathlib.Tactic.Positivity

/-! Thresholding a centered menu while retaining exact comparisons and bilateral margins. -/

namespace Cake.Cubic.Credits

open Finset
open scoped Classical

variable {I G F : Type*} [Fintype I]

/-- The midpoint of one of the equally spaced utility intervals from zero
to the maximum. At least one of these midpoints gives the required gap. -/
noncomputable def utilityGridPoint {k : ℕ} (H : ℝ) (j : Fin k) : ℝ :=
  (2 * (j.val : ℝ) + 1) * (H / (2 * (k : ℝ)))

theorem utility_grid_gap (u : I → ℝ) (h : I) (hzero : u h = 0) {H : ℝ} (hH : 0 < H) :
    ∃ j : Fin (Fintype.card I), 0 < utilityGridPoint H j ∧ utilityGridPoint H j < H ∧
      ∀ i, H / (2 * (Fintype.card I : ℝ)) ≤ |u i - utilityGridPoint H j| := by
  classical
  let k := Fintype.card I
  let d := H / (2 * (k : ℝ))
  have hk : 0 < k := Fintype.card_pos_iff.mpr ⟨h⟩
  have hkR : 0 < (k : ℝ) := Nat.cast_pos.mpr hk
  have hd : 0 < d := by dsimp [d]; positivity
  have hH' : 2 * (k : ℝ) * d = H := by
    dsimp [d]
    rw [mul_comm, div_mul_cancel₀]; positivity
  let center (j : Fin k) : ℝ := (2 * (j.val : ℝ) + 1) * d
  have lower (j : Fin k) : d ≤ center j := by
    dsimp [center]
    nlinarith [mul_nonneg (Nat.cast_nonneg j.val : 0 ≤ (j.val : ℝ)) hd.le]
  have upper (j : Fin k) : center j + d ≤ H := by
    have hstep : (j.val : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast j.isLt
    dsimp [center]
    nlinarith [mul_le_mul_of_nonneg_right hstep hd.le]
  suffices gap : ∃ j : Fin k, ∀ i, d ≤ |u i - center j| by
    obtain ⟨j, hj⟩ := gap
    refine ⟨j, hd.trans_le (lower j), ?_, hj⟩
    change center j < H
    linarith [upper j]
  by_contra! hmiss
  choose pick hpick using hmiss
  have sep (j l : Fin k) (hj : j < l) : center j + 2 * d ≤ center l := by
    have hsN : j.val + 1 ≤ l.val := hj
    have hsR : (j.val : ℝ) + 1 ≤ (l.val : ℝ) := by exact_mod_cast hsN
    dsimp [center]
    nlinarith [mul_le_mul_of_nonneg_right hsR hd.le]
  have inj : Function.Injective pick := by
    intro j l he
    have hj := abs_lt.mp (hpick j)
    have hl := abs_lt.mp (hpick l)
    rw [he] at hj
    rcases lt_trichotomy j l with hlt | heq | hgt
    · linarith [sep j l hlt]
    · exact heq
    · linarith [sep l j hgt]
  let picked := Finset.univ.image pick
  have hsize : picked.card = k := by simp [picked, Finset.card_image_of_injective _ inj]
  have hnot : h ∉ picked := by
    rintro hm
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hm
    have hh := (abs_lt.mp (hpick j)).1
    rw [hj, hzero] at hh
    linarith [lower j]
  have hsize' := Finset.card_le_card (Finset.subset_univ (insert h picked))
  rw [Finset.card_insert_of_notMem hnot, hsize, Finset.card_univ] at hsize'
  exact (Nat.not_succ_le_self k hsize').elim

/-- The high side retains exactly its original menu options. The low side is
offered the empty feature and the comparisons include the stated cross margin. -/
structure ThresholdMenu {v : I → F → ℝ} {offer : G → Finset F} {h : I} {b : ℝ}
    (M : CenteredMenu v offer h b) (d : ℝ) where
  high : Finset I
  high_nonempty : high.Nonempty
  center_low : h ∉ high
  credit : I → ℝ
  bounded : ∀ i, 0 ≤ credit i ∧ credit i ≤ b
  margins : ∀ i j,
    featureValue v i (if j ∈ high then M.feature j else none) + credit j +
        (if (i ∈ high ↔ j ∈ high) then 0 else d) ≤
      featureValue v i (if i ∈ high then M.feature i else none) + credit i

/-- The physical group is kept only for an agent on the high side. -/
noncomputable def ThresholdMenu.group {v : I → F → ℝ} {offer : G → Finset F} {h : I} {b d : ℝ}
    {M : CenteredMenu v offer h b} (T : ThresholdMenu M d) (i : I) : Option G :=
  if i ∈ T.high then M.group i else none

/-- Turn a certified threshold into the physical high-side awards and the
two-sided comparison margin. -/
noncomputable def CenteredMenu.thresholdAt {v : I → F → ℝ} {offer : G → Finset F} {h : I} {b : ℝ}
    (M : CenteredMenu v offer h b) {H z : ℝ} (peak : ∃ i, M.utility i = H)
    (hz : 0 < z) (hupper : z < H)
    (hgap : ∀ i, H / (2 * (Fintype.card I : ℝ)) ≤ |M.utility i - z|) :
    ThresholdMenu M (H / (2 * (Fintype.card I : ℝ))) := by
  classical
  let d := H / (2 * (Fintype.card I : ℝ))
  have hd : 0 ≤ d := div_nonneg (hz.trans hupper).le (by positivity)
  let high := Finset.univ.filter (fun i => z < M.utility i)
  have memHigh (i : I) : i ∈ high ↔ z < M.utility i := by simp [high]
  have highGap (i : I) (hi : i ∈ high) : z + d ≤ M.utility i := by
    have hpos := sub_nonneg.mpr ((memHigh i).mp hi).le
    have hg := hgap i
    rw [abs_of_nonneg hpos] at hg
    simpa [d, add_comm] using (le_sub_iff_add_le.mp hg)
  have lowGap (i : I) (hi : i ∉ high) : M.utility i + d ≤ z := by
    have hnon := sub_nonpos.mpr (le_of_not_gt (fun h => hi ((memHigh i).mpr h)))
    have hg := hgap i
    rw [abs_of_nonpos hnon] at hg
    dsimp [d]
    linarith
  have hn : high.Nonempty := by
    obtain ⟨i, hi⟩ := peak
    exact ⟨i, (memHigh i).mpr (hi ▸ hupper)⟩
  have hh : h ∉ high := by
    intro hhigh
    exact (not_lt_of_ge hz.le) (M.utility_center ▸ (memHigh h).mp hhigh)
  let c (i : I) := if i ∈ high then M.credit i - z else b
  refine ⟨high, hn, hh, c, ?_, ?_⟩
  · intro i
    by_cases hi : i ∈ high
    · have hu := highGap i hi
      unfold CenteredMenu.utility at hu
      simp only [c, if_pos hi]
      exact ⟨by linarith [M.feature_bounded i i], by linarith [(M.bounded i).2]⟩
    · have hb0 := (M.bounded i).1.trans (M.bounded i).2
      simpa [c, hi] using hb0
  · intro i j
    have he := M.envy_free i j
    by_cases hi : i ∈ high <;> by_cases hj : j ∈ high
    · simp [hi, hj, c]; linarith
    · have hu := highGap i hi
      unfold CenteredMenu.utility at hu
      simp [hi, hj, c, featureValue] at he hu ⊢
      linarith
    · have hu := lowGap i hi
      unfold CenteredMenu.utility at hu
      simp [hi, hj, c, featureValue] at he hu ⊢
      linarith
    · simp [hi, hj, c, featureValue]

/-- The margin per direction is at least `H / (2 * k)`. The input `peak`
can be an agent maximizing utility, since the set of agents is finite. -/
theorem CenteredMenu.split {v : I → F → ℝ} {offer : G → Finset F} {h : I} {b : ℝ}
    (M : CenteredMenu v offer h b) {H : ℝ} (pos : 0 < H) (peak : ∃ i, M.utility i = H) :
    Nonempty (ThresholdMenu M (H / (2 * (Fintype.card I : ℝ)))) := by
  obtain ⟨_, hz, hupper, hgap⟩ := utility_grid_gap M.utility h M.utility_center pos
  exact ⟨M.thresholdAt peak hz hupper hgap⟩

/-- A positive maximum utility gives the split at its stated quantitative scale. -/
theorem CenteredMenu.split_if_positive {v : I → F → ℝ} {offer : G → Finset F} {h : I} {b : ℝ}
    (M : CenteredMenu v offer h b) (positive : ∃ i, 0 < M.utility i) :
    ∃ H, 0 < H ∧ (∀ i, M.utility i ≤ H) ∧
      Nonempty (ThresholdMenu M (H / (2 * (Fintype.card I : ℝ)))) := by
  have hn : (Finset.univ : Finset I).Nonempty := ⟨h, Finset.mem_univ _⟩
  obtain ⟨top, _, hmax⟩ := Finset.exists_max_image Finset.univ M.utility hn
  obtain ⟨i, hi⟩ := positive
  have hpos := hi.trans_le (hmax i (Finset.mem_univ _))
  exact ⟨M.utility top, hpos, fun j => hmax j (Finset.mem_univ _), M.split hpos ⟨top, rfl⟩⟩

end Cake.Cubic.Credits
