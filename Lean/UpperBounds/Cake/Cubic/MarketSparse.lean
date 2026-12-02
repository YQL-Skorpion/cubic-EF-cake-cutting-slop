import Cake.Cubic.MarketFisher
import Cake.Cubic.MarketTransport

/-! Sparsify the tight spending flow for either tariff. Zero-price cells
can keep their original bookkeeping fractions. -/

namespace Cake.Cubic.Market
open scoped BigOperators
open Classical

noncomputable section

variable {I P : Type*} [Fintype I] [Nonempty I] [Fintype P]

def positiveShared (cost : P → ℝ) (fraction : I → P → ℝ) : ℕ :=
  ((Finset.univ : Finset {p // 0 < cost p}).filter fun p =>
    1 < (Finset.univ.filter fun i => 0 < fraction i p.val).card).card

theorem sum_pos_cost {cost : P → ℝ} (f : P → ℝ)
    (hf : ∀ p, ¬ 0 < cost p → f p = 0) :
    (∑ p : {p // 0 < cost p}, f p.val) = ∑ p, f p := by
  classical
  have hsum := Fintype.sum_subtype_add_sum_subtype (fun p => 0 < cost p) f
  have hz : (∑ p : {p // ¬ 0 < cost p}, f p.val) = 0 :=
    Finset.sum_eq_zero fun p _ => hf p.val p.property
  rwa [hz, add_zero] at hsum

/-- Sparsification preserves the tight support, all row budgets, and the
whole supply of every column. -/
theorem exists_sparse_fractions (cost : P → ℝ) (R : I × P → Prop) (row : I → ℝ)
    (fraction : I → P → ℝ) (hc : ∀ p, 0 ≤ cost p)
    (hn : ∀ i p, 0 ≤ fraction i p) (hfull : ∀ p, ∑ i, fraction i p = 1)
    (hrow : ∀ i, ∑ p, fraction i p * cost p = row i)
    (hR : ∀ i p, fraction i p ≠ 0 → R (i, p)) :
    ∃ sparse : I → P → ℝ, (∀ i p, 0 ≤ sparse i p) ∧ (∀ p, ∑ i, sparse i p = 1) ∧
      (∀ i, ∑ p, sparse i p * cost p = row i) ∧
      (∀ i p, sparse i p ≠ 0 → R (i, p)) ∧
      positiveShared cost sparse ≤ Fintype.card I - 1 := by
  classical
  let Supply := {p : P // 0 < cost p}
  let Supported (e : I × Supply) := R (e.1, e.2.val)
  let old (i : I) (p : Supply) := fraction i p.val * cost p.val
  have hrows (i : I) : (∑ p, old i p) = row i := by
    have hsum := sum_pos_cost (cost := cost) (fun p => fraction i p * cost p) (by
      intro p hp
      have hz : cost p = 0 := le_antisymm (le_of_not_gt hp) (hc p)
      simp [hz])
    exact hsum.trans (hrow i)
  have hcols (p : Supply) : (∑ i, old i p) = cost p.val := by
    dsimp [old]
    rw [← Finset.sum_mul, hfull, one_mul]
  have hsupplied i p (h : old i p ≠ 0) : Supported (i, p) :=
    hR _ _ (fun hz => h (by simp [old, hz]))
  let F := (nonempty_sparseTransport Supported (Classical.arbitrary I) row
    (fun p : Supply => cost p.val) old (fun i p => mul_nonneg (hn i p.val) (hc p.val))
    hrows hcols hsupplied).some
  let sparse i p :=
    if hp : 0 < cost p then F.flow i ⟨p, hp⟩ / cost p else fraction i p
  have hnew i (p : Supply) : sparse i p.val = F.flow i p / cost p.val := by
    dsimp [sparse]
    rw [dif_pos p.property]
  have hzero (i : I) (p : P) (hp : ¬ 0 < cost p) : sparse i p = fraction i p := by
    simp [sparse, hp]
  refine ⟨sparse, ?_, ?_, ?_, ?_, ?_⟩
  · intro i p
    by_cases hp : 0 < cost p
    · rw [hnew i (⟨p, hp⟩ : Supply)]
      exact div_nonneg (F.nonneg i _) hp.le
    · rw [hzero i p hp]
      exact hn i p
  · intro p
    by_cases hp : 0 < cost p
    · calc
        (∑ i, sparse i p) = ∑ i, F.flow i (⟨p, hp⟩ : Supply) / cost p :=
          Finset.sum_congr rfl fun i _ => hnew i ⟨p, hp⟩
        _ = 1 := by rw [← Finset.sum_div, F.col_sum, div_self hp.ne']
    · have hzeroCol (i : I) := hzero i p hp
      simpa only [hzeroCol] using hfull p
  · intro i
    have hsum : (∑ p : Supply, sparse i p.val * cost p.val) = ∑ p : P, sparse i p * cost p :=
      sum_pos_cost (cost := cost) (fun p => sparse i p * cost p) (by
        intro p hp
        have hz : cost p = 0 := le_antisymm (le_of_not_gt hp) (hc p)
        simp [hz])
    rw [← hsum, ← F.row_sum i]
    exact Finset.sum_congr rfl fun p _ => by
      rw [hnew, div_mul_cancel₀ _ p.property.ne']
  · intro i p h
    by_cases hp : 0 < cost p
    · rw [hnew i (⟨p, hp⟩ : Supply)] at h
      exact F.allowed i ⟨p, hp⟩ (fun hz => h (by simp [hz]))
    · exact hR i p (by simpa [hzero i p hp] using h)
  · have husers (p : Supply) :
        (Finset.univ.filter fun i => 0 < sparse i p.val) = F.users p := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, SparseTransport.users, hnew]
      exact div_pos_iff_of_pos_right p.property
    unfold positiveShared
    have hfilter :
        ((Finset.univ : Finset Supply).filter fun p =>
          1 < (Finset.univ.filter fun i => 0 < sparse i p.val).card) = F.shared := by
      apply Finset.filter_congr
      intro p _
      rw [husers p]
    rw [hfilter]
    exact F.shared_bound (fun p => p.property)

theorem Table.Clearing.exists_sparse {a : ℝ} (T : Table I P) (E : T.Clearing a)
    (ha : 0 ≤ a) :
    ∃ E' : T.Clearing a, E'.scale = E.scale ∧
      positiveShared (fun p => charge a (T.price E.scale p)) E'.fraction ≤ Fintype.card I - 1 := by
  obtain ⟨fraction, hn, hf, hr, ht, hshare⟩ := exists_sparse_fractions
    (fun p => charge a (T.price E.scale p))
    (fun e => E.scale e.1 * T.raw e.1 e.2 = T.price E.scale e.2)
    (fun _ => budget I) E.fraction
    (fun p => add_nonneg (E.price_nonneg p) (le_min (E.price_nonneg p) ha))
    E.nonneg E.complete E.spending E.tight
  exact ⟨⟨E.scale, fraction, E.scale_pos, hn, hf, ht, hr⟩, rfl, hshare⟩

theorem Fisher.exists_sparse {raw : I → P → ℝ} (E : Fisher raw)
    (hnonneg : ∀ i p, 0 ≤ raw i p) :
    ∃ E' : Fisher raw, E'.scale = E.scale ∧ E'.price = E.price ∧
      positiveShared E.price E'.fraction ≤ Fintype.card I - 1 := by
  have hp (p : P) : 0 ≤ E.price p := by
    obtain ⟨i, hi⟩ := E.price_attained p
    rw [← hi]
    exact mul_nonneg (E.scale_pos i).le (hnonneg i p)
  obtain ⟨fraction, hn, hf, hr, ht, hshare⟩ := exists_sparse_fractions
    E.price (fun e => E.scale e.1 * raw e.1 e.2 = E.price e.2)
    (fun _ => budget I) E.fraction hp E.fraction_nonneg E.fraction_total E.spending E.fraction_tight
  exact ⟨⟨E.scale, E.price, fraction, E.scale_pos, hn, hf, E.scaled_le_price, E.price_attained,
    ht, hr⟩, rfl, rfl, hshare⟩

end
end Cake.Cubic.Market
