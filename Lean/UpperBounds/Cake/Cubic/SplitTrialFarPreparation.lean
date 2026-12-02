import Cake.Cubic.SplitTrialLargestCell

/-! The market used for a failed histogram retains the exact
disagreement witnessed by the two original subbanks. -/

namespace Cake.Cubic

open NearCubic NearCubic.Physical Market Market.RecordedMarket
open scoped BigOperators Classical
noncomputable section

variable {k : ℕ} [NeZero k] {P : Type} [Fintype P]

def initialDisagreementMarket (H : ChartTable k P) (row ref : Fin k)
    (v : Fin k → Valuation) (ledger : ∀ p, Sound v (H.cells p)) :
    RecordedMarket k (budget (Fin k) / 4) :=
  ofChart (twoSubbanks H (disagreementUnion H row ref) v ledger)
    (div_pos budget_pos (by norm_num))

theorem initialDisagreementMarket_sound (H : ChartTable k P) (row ref : Fin k)
    (v : Fin k → Valuation) (ledger : ∀ p, Sound v (H.cells p)) :
    (initialDisagreementMarket H row ref v ledger).sound v :=
  separatedParents_sound H _ v ledger

theorem initialDisagreementMarket_content {A : Type} [AddCommMonoid A]
    (H : ChartTable k P) (row ref : Fin k) (v : Fin k → Valuation)
    (ledger : ∀ p, Sound v (H.cells p)) (w : Content A) :
    (initialDisagreementMarket H row ref v ledger).content w = ∑ p, w.cells (H.cells p) :=
  separatedParents_total H _ w

theorem initialDisagreementMarket_tag (H : ChartTable k P) (row ref : Fin k)
    (v : Fin k → Valuation) (ledger : ∀ p, Sound v (H.cells p)) (i : Fin k) :
    let s := initialDisagreementMarket H row ref v ledger
    s.tagNormalized id true i = ∑ p ∈ disagreementUnion H row ref, H.numeric.raw i p := by
  dsimp only
  change (∑ b ∈ Finset.univ.filter (fun b : Bool => b = true),
      (twoSubbanks H (disagreementUnion H row ref) v ledger).numeric.raw i b) = _
  simpa [Finset.sum_filter, Fintype.sum_bool] using
    twoSubbanks_true H (disagreementUnion H row ref) v ledger i

structure FarMarketPost (v : Fin k → Valuation) (H : ChartTable k P)
    (row ref : Fin k) (u : ℝ) (fuel : ℕ) (s : RecordedMarket k (u / 4)) : Prop where
  sound : s.sound v
  capped : s.Capped
  basic : s.Basic
  total : ∀ (A : Type) [AddCommMonoid A] (w : Content A), s.content w = ∑ p, w.cells (H.cells p)
  size : Fintype.card s.Cell ≤ 2 + fuel
  discrepancy : s.clearing.scale row * histogramDiscrepancy H row ref ≤
    2 * (Fintype.card s.Cell : ℝ) * s.disagreementHeight row ref

theorem prepareDisagreementMarket_checked (H : ChartTable k P) (row ref : Fin k)
    (u : ℝ) (hu : 0 < u) (hub : u ≤ budget (Fin k))
    (v : Fin k → Valuation) (ledger : ∀ p, Sound v (H.cells p)) :
    Dialogue.Checked v (FarMarketPost v H row ref u (preparationFuel k u hub))
      (preparationFuel k u hub * (k + 1))
      (prepareDialogue u hu hub (initialDisagreementMarket H row ref v ledger)) := by
  let s := initialDisagreementMarket H row ref v ledger
  have hs := initialDisagreementMarket_sound H row ref v ledger
  have stage := prepareDialogue_checked_basic u hu hub v s hs
  have provenance := prepareDialogue_preservesTag_checked u hu hub v s hs id
  apply Market.checked_imp (Market.checked_and stage provenance)
  rintro t ⟨⟨post, basic⟩, tag, transfer⟩
  refine ⟨post.sound, post.capped, basic, ?_, ?_, ?_⟩
  · intro A _ w
    exact (post.conserve A w).trans (initialDisagreementMarket_content H row ref v ledger w)
  · simpa [s, initialDisagreementMarket, ofChart] using post.cellCount
  · have htag (i : Fin k) : t.tagNormalized tag true i =
        ∑ p ∈ disagreementUnion H row ref, H.numeric.raw i p := by
      rw [tagNormalized_eq _ _ _ v post.sound,
        transfer ℝ (byValue (v i)) true,
        rowTotal_eq_of_content v hs post.sound i (post.conserve ℝ (byValue (v i))),
        ← tagNormalized_eq _ _ _ v hs]
      exact initialDisagreementMarket_tag H row ref v ledger i
    have bd := t.disagreement_scaled_bound tag true row ref
    rw [htag row, htag ref, disagreementUnion_mass] at bd
    exact bd

theorem FarMarketPost.scaled_cap {v : Fin k → Valuation} {H : ChartTable k P}
    {row ref : Fin k} {u : ℝ} {fuel : ℕ} {s : RecordedMarket k (u / 4)}
    (post : FarMarketPost v H row ref u fuel s) (i : Fin k) (p : s.Cell) :
    s.rawScale i * Physical.total i (s.chart.cells p) ≤ u := by
  rw [rawScale_total]
  have h := (post.capped p)
  change s.chart.numeric.price s.clearing.scale p ≤ 4 * (u / 4) at h
  exact (s.chart.numeric.scaled_le_price s.clearing.scale i p).trans (by linarith only [h])

end
end Cake.Cubic
