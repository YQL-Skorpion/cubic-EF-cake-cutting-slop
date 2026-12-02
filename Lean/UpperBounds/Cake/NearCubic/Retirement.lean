import Cake.NearCubic.Oracle
import Mathlib.Tactic.Linarith

/-! Certificates for discarding a comparison, and the physical payment estimate
of Lemma 5. A witness is interpreted against the eventual allocation; the
induction below lets different stages use different witnesses for a buyer. -/

namespace Cake.NearCubic
noncomputable section

variable {ι L : Type*}

/-- Each lost comparison points to a label still open immediately after this step. -/
structure Retirement (before after : ι → L → Prop) (finalValue : ι → L → ℝ) : Prop where
  subset : ∀ i j, after i j → before i j
  witness : ∀ i j, before i j → ¬ after i j →
    ∃ h, after i h ∧ finalValue i j ≤ finalValue i h

theorem Retirement.compose {G H J : ι → L → Prop} {v : ι → L → ℝ}
    (a : Retirement G H v) (b : Retirement H J v) : Retirement G J v := by
  classical
  refine ⟨fun i j hj => a.subset i j (b.subset i j hj), ?_⟩
  intro i j hg hj
  by_cases hh : H i j
  · exact b.witness i j hh hj
  · obtain ⟨x, hx, hval⟩ := a.witness i j hg hh
    by_cases stays : J i x
    · exact ⟨x, stays, hval⟩
    · obtain ⟨y, hy, hxy⟩ := b.witness i x hx stays
      exact ⟨y, hy, hval.trans hxy⟩

theorem terminal_favorites {v : ι → L → ℝ} {G : ι → L → Prop}
    (history : Retirement (fun _ _ => True) G v) (assign : ι → L)
    (fav : ∀ i j, G i j → v i j ≤ v i (assign i)) :
    ∀ i j, v i j ≤ v i (assign i) := by
  classical
  intro i j
  by_cases h : G i j
  · exact fav i j h
  · obtain ⟨l, hl, hle⟩ := history.witness i j trivial h
    exact hle.trans (fav i l hl)

/-- A fixed advantage greater than all the cake the inferior label might gain
holds at termination irrespective of future assignments. -/
theorem final_advantage {oldGood oldBad addGood addBad remaining : ℝ}
    (h : remaining ≤ oldGood - oldBad) (free : 0 ≤ addGood) (cap : addBad ≤ remaining) :
    oldBad + addBad ≤ oldGood + addGood := by linarith

/-- Exact numerical estimate governing the matched and retired inequalities
after actual pieces have been measured by the buyer. -/
theorem checked_payment {oldM oldJ pM pJ common grantM grantJ bank h tau : ℝ}
    (positive : 0 < h) (tau0 : 0 ≤ tau) (tau1 : tau ≤ 1)
    (em : |grantM - (pM + common)| ≤ tau * (h/20) / 10)
    (ej : |grantJ - (pJ + common)| ≤ tau * (h/20) / 10)
    (eb : |bank - h/20| ≤ tau * (h/20) / 10)
    (supports : oldJ + pJ ≤ oldM + pM) :
    0 < bank ∧
    oldJ + grantJ - (oldM + grantM) ≤ tau * bank ∧
    (h ≤ oldM + pM - (oldJ + pJ) →
      bank ≤ oldM + grantM - (oldJ + grantJ)) := by
  obtain ⟨m₁, m₂⟩ := abs_le.mp em
  obtain ⟨j₁, j₂⟩ := abs_le.mp ej
  obtain ⟨b₁, b₂⟩ := abs_le.mp eb
  have small : tau * h ≤ h := by nlinarith [mul_nonneg (sub_nonneg.mpr tau1) positive.le]
  have hb : h / 100 ≤ bank := by linarith
  exact ⟨by linarith, by nlinarith [mul_nonneg tau0 (sub_nonneg.mpr hb)], by intro gap; linarith⟩

end
end Cake.NearCubic
