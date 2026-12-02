import Cake.Cubic.MarketPhysicalPrepare

/-! Market refinement preserves each of two marked subbanks separately.
This certificate is needed when the failed histogram starts with its
disagreement union and its complement as the two logical cells. -/

namespace Cake.Cubic.Market.RecordedMarket

open Cake.NearCubic Cake.NearCubic.Physical
open scoped BigOperators Classical
noncomputable section

variable {k : ℕ} [NeZero k] {a b : ℝ}

def taggedContent (s : RecordedMarket k a) (tag : s.Cell → Bool) (label : Bool)
    {A : Type} [AddCommMonoid A] (w : Content A) : A :=
  ∑ p, if tag p = label then w.cells (s.chart.cells p) else 0

/-- Copy the parent's tag to its two children. No tag is needed to execute
the market; the witness records which initial subbank each final cell came
from for the discrepancy argument. -/
def PreservesTag (s : RecordedMarket k a) (tag : s.Cell → Bool) (t : RecordedMarket k b) : Prop :=
  ∃ tag' : t.Cell → Bool, ∀ (A : Type) [AddCommMonoid A] (w : Content A) (label : Bool),
    t.taggedContent tag' label w = s.taggedContent tag label w

theorem preservesTag_refl (s : RecordedMarket k a) (tag : s.Cell → Bool) :
    s.PreservesTag tag s :=
  ⟨tag, fun _ _ _ _ => rfl⟩

theorem refine_preservesTag (s : RecordedMarket k a) (ha : 0 < a) (tag : s.Cell → Bool)
    {p : s.Cell} {owner : Fin k} {v : Fin k → Valuation} {out}
    (actual : spec v owner (total owner (s.chart.cells p) / 2) (s.chart.cells p) out) :
    s.PreservesTag tag (ofChart (s.chart.refine actual) ha) := by
  let next := ofChart (s.chart.refine actual) ha
  refine ⟨fun q => q.elim (tag p) tag, ?_⟩
  intro A _ w label
  change (∑ q : Option s.Cell, if q.elim (tag p) tag = label then
      w.cells (s.chart.refinedCells p out q) else 0) = _
  rw [Fintype.sum_option]
  change ((if tag p = label then w.cells (s.chart.refinedCells p out none) else 0) +
    ∑ q : s.Cell, if tag q = label then w.cells (s.chart.refinedCells p out (some q)) else 0) =
      ∑ q : s.Cell, if tag q = label then w.cells (s.chart.cells q) else 0
  have eq : (∑ q ∈ Finset.univ.erase p,
      if tag q = label then w.cells (s.chart.refinedCells p out (some q)) else 0) =
      ∑ q ∈ Finset.univ.erase p, if tag q = label then w.cells (s.chart.cells q) else 0 := by
    apply Finset.sum_congr rfl
    intro q hq
    simp [ChartTable.refinedCells, Finset.ne_of_mem_erase hq]
  rw [← Finset.sum_erase_add Finset.univ
    (fun q => if tag q = label then w.cells (s.chart.refinedCells p out (some q)) else 0)
      (Finset.mem_univ p), eq,
    ← Finset.sum_erase_add Finset.univ
      (fun q => if tag q = label then w.cells (s.chart.cells q) else 0) (Finset.mem_univ p)]
  by_cases e : tag p = label
  · simp only [e, ChartTable.refinedCells, if_true]
    have h : w.cells out.1 + w.cells out.2 = w.cells (s.chart.cells p) :=
      actual.2.2.1.conserves w
    rw [← h]
    ac_rfl
  · simp [e]

theorem runEpoch_preservesTag_checked (ha : 0 < a) (v : Fin k → Valuation)
    (fuel : ℕ) (s : RecordedMarket k a) (ledger : s.sound v) (tag : s.Cell → Bool) :
    Dialogue.Checked v (s.PreservesTag tag) (fuel * (k + 1)) (runEpoch ha fuel s) := by
  induction fuel generalizing s with
  | zero => exact .ret (preservesTag_refl s tag)
  | succ fuel ih =>
    rw [runEpoch]
    cases s.oversized with
    | none => exact .ret (preservesTag_refl s tag)
    | some p =>
      let owner := s.tightOwner p
      rw [Nat.succ_mul, Nat.add_comm (fuel * (k + 1)) (k + 1)]
      change Dialogue.Checked v (s.PreservesTag tag) ((k + 1) + fuel * (k + 1))
        ((s.queryHalve ha p owner).bind fun
          | none => Dialogue.ret s
          | some t => runEpoch ha fuel t)
      apply (s.queryHalve_checked ha p owner v ledger).bind
      rintro result ⟨out, actual, rfl⟩
      let t := ofChart (s.chart.refine actual) ha
      obtain ⟨tag', move⟩ := s.refine_preservesTag ha tag actual
      apply checked_imp (ih t (s.chart.refine_sound actual ledger) tag')
      rintro u ⟨tag'', move'⟩
      exact ⟨tag'', fun A _ w lbl => (move' A w lbl).trans (move A w lbl)⟩

private theorem cast_tag {a b : ℝ} (h : a = b) (s : RecordedMarket k a) (tag : s.Cell → Bool) :
    s.PreservesTag tag (h ▸ s : RecordedMarket k b) := by
  subst b
  exact preservesTag_refl s tag

theorem dyadicDialogue_preservesTag_checked (w : ℝ) (hw : 0 < w) (v : Fin k → Valuation) (m : ℕ)
    (s : RecordedMarket k (dyadicCap w m / 4)) (hbudget : dyadicCap w m ≤ budget (Fin k))
    (ledger : s.sound v) (hcap : s.Capped) (tag : s.Cell → Bool) :
    Dialogue.Checked v (s.PreservesTag tag) (dyadicFuel w m * (k + 1)) (dyadicDialogue w hw m s) := by
  induction m with
  | zero => exact .ret (cast_tag (by simp [dyadicCap]) s tag)
  | succ m ih =>
    have hparam : 0 < dyadicCap w m / 4 := div_pos (dyadicCap_pos hw m) (by norm_num)
    have hv₀ := dyadicCap_pos hw (m + 1)
    have hv₁ := dyadicCap_pos hw m
    have hh : dyadicCap w (m + 1) = 2 * dyadicCap w m := dyadicCap_succ w m
    have hsmall := (dyadicCap_monotone hw.le (Nat.le_succ m)).trans hbudget
    have hc₀ (p : s.Cell) : s.price p ≤ dyadicCap w (m + 1) := by
      have h := hcap p
      change _ ≤ 4 * (dyadicCap w (m + 1) / 4) at h
      linarith only [h]
    have check := halvingPriceCap_checked_full (div_pos hv₀ (by norm_num)) hparam
      (by linarith only [hsmall, hv₁]) hv₀ (by linarith only [hh]) v s ledger hc₀
    have tagged := runEpoch_preservesTag_checked hparam v (halvingFuel (dyadicCap w (m + 1)))
      (s.changeTariff hparam) ledger tag
    rw [dyadicDialogue, dyadicFuel, Nat.add_mul]
    apply (checked_and check tagged).bind
    rintro t ⟨ht, tag', move⟩
    apply checked_imp (ih t hsmall ht.sound ht.capped tag')
    rintro u ⟨tag'', move'⟩
    exact ⟨tag'', fun A _ w lbl => (move' A w lbl).trans (move A w lbl)⟩

theorem prepareDialogue_preservesTag_checked (w : ℝ) (hw : 0 < w) (h : w ≤ budget (Fin k))
    (v : Fin k → Valuation) (s : RecordedMarket k (budget (Fin k) / 4))
    (ledger : s.sound v) (tag : s.Cell → Bool) :
    Dialogue.Checked v (s.PreservesTag tag)
      (preparationFuel k w h * (k + 1)) (prepareDialogue w hw h s) := by
  let b := budget (Fin k)
  let m := dyadicIndex b w h
  have hb : 0 < b := budget_pos
  have ha : 0 < dyadicCap w m / 4 := div_pos (dyadicCap_pos hw m) (by norm_num)
  have hv := dyadicCap_pos hw m
  have hbottom : dyadicCap w m ≤ b := dyadicIndex_lower h
  have htop : b ≤ 2 * dyadicCap w m := dyadicIndex_upper hw h
  have initial := initialPriceCap_checked_full v s ledger
  have initialTag := runEpoch_preservesTag_checked (div_pos hb (by norm_num))
    v (initialFuel k) s ledger tag
  unfold preparationFuel prepareDialogue
  simp only [Nat.add_mul]
  apply (checked_and initial initialTag).bind
  rintro start ⟨hs, tag', transfer⟩
  have hcap (p : start.Cell) : start.price p ≤ b := by
    have h := hs.capped p
    change _ ≤ 4 * (b / 4) at h
    linarith only [h]
  have adjust := halvingPriceCap_checked_full (div_pos hb (by norm_num)) ha
    (by linarith only [hbottom, hv]) hb (by linarith only [htop]) v start hs.sound hcap
  have adjustTag := runEpoch_preservesTag_checked ha v (halvingFuel b)
    (start.changeTariff ha) hs.sound tag'
  apply (checked_and adjust adjustTag).bind
  rintro t ⟨ht, tag'', transfer'⟩
  have series := dyadicDialogue_preservesTag_checked w hw v m t hbottom ht.sound ht.capped tag''
  apply checked_imp series
  rintro u ⟨finalTag, transfer''⟩
  exact ⟨finalTag, fun A _ w lbl => ((transfer'' A w lbl).trans (transfer' A w lbl)).trans (transfer A w lbl)⟩

end
end Cake.Cubic.Market.RecordedMarket
