import Cake.NearCubic.Exchange

/-! The numerical single-pair exchange of Lemma 8. -/
namespace Cake.NearCubic.Exchange
open Finset
open scoped BigOperators
noncomputable section
open Classical

variable {L : Type*} [Fintype L] [DecidableEq L] [Nonempty L]

/-- A zero-sum vector separates a prescribed large coordinate from another
coordinate by the entire magnitude of the first. -/
private theorem opposite_coordinate (x : L → ℝ) (hs : ∑ i, x i = 0) (j : L) :
    ∃ t, |x j| ≤ |x j - x t| := by
  by_cases pos : 0 ≤ x j
  · have hn : ∃ t, x t ≤ 0 := by
      by_contra! h
      have := sum_pos (s := (univ : Finset L)) (fun i _ => h i) univ_nonempty
      linarith
    obtain ⟨t,ht⟩ := hn
    exact ⟨t,by rw [abs_of_nonneg pos, abs_of_nonneg (by linarith : 0 ≤ x j - x t)]; linarith⟩
  · have hp : ∃ t, 0 ≤ x t := by
      by_contra! h
      have hh := sum_pos (s := (univ : Finset L)) (fun i _ => neg_pos.mpr (h i)) univ_nonempty
      simp [hs] at hh
    obtain ⟨t,ht⟩ := hp
    exact ⟨t,by rw [abs_of_neg (lt_of_not_ge pos), abs_of_nonpos (by linarith : x j-x t ≤ 0)]; linarith⟩

/-- Signed value of exchanging the two subpieces at the chosen labels. -/
def exchangeValue (z : L → ℝ) (j l : L) (M : Equiv.Perm L) := z (M j) - z (M l)

theorem individual_witness (H : Finset (Equiv.Perm L)) (conn : (coholderGraph H).Preconnected)
    (z : L → ℝ) {g : ℝ} (hg : 0 < g) (osc : ∃ r i, z r = 0 ∧ g ≤ |z i|) :
    ∃ (j l : L), j ≠ l ∧ ∃ D ∈ H, ∃ E ∈ H,
      g / (Fintype.card L : ℝ) ≤ exchangeValue z j l D - exchangeValue z j l E := by
  obtain ⟨r,i,hr,hi⟩ := osc
  obtain ⟨D,hD,E,hE,j,hj⟩ := exists_coholder_gap H conn z hg ⟨i,r,by simpa [hr] using hi⟩
  let x := fun t => z (D t)-z (E t)
  have zero : ∑ t, x t = 0 := by simp [x,sum_sub_distrib,Equiv.sum_comp]
  obtain ⟨l,hl⟩ := opposite_coordinate x zero j
  have hle : g/(Fintype.card L : ℝ) ≤ |x j-x l| := hj.trans hl
  have pos : 0 < g/(Fintype.card L : ℝ) := div_pos hg (by exact_mod_cast Fintype.card_pos (α := L))
  have ne : j ≠ l := by intro e; rw [e,sub_self,abs_zero] at hle; linarith
  rcases le_abs.mp hle with h | h
  · exact ⟨j,l,ne,D,hD,E,hE,by dsimp [x] at h; unfold exchangeValue; linarith⟩
  · exact ⟨j,l,ne,E,hE,D,hD,by dsimp [x] at h; unfold exchangeValue; linarith⟩

/-- Per-entry form of the two signed orientations. `err` records the change
in the whole parents, before accounting for the subpieces. -/
def individualTable (a err : L → L → ℝ) (z : L → ℝ) (j l : L) (b : Bool) (i t : L) : ℝ :=
  a i t + err i t + (if b then (1:ℝ) else -1) *
    ((if t = j then z i else 0) - (if t = l then z i else 0))

def holderWeight (a : L → L → ℝ) (M : Equiv.Perm L) : ℝ := ∑ j, a (M j) j

/-- The sum of the per-entry shifts is exactly the signed pair value, up to
the actual whole-parent rearrangement in the matching. -/
theorem orientation_identity (a err : L → L → ℝ) (z : L → ℝ) (j l : L)
    (b : Bool) (M : Equiv.Perm L) :
    holderWeight (individualTable a err z j l b) M = holderWeight a M + holderWeight err M +
      (if b then (1:ℝ) else -1) * exchangeValue z j l M := by
  simp [holderWeight,individualTable,exchangeValue,sum_add_distrib,← mul_sum,sum_sub_distrib]

theorem whole_error (e : L → L → ℝ) (M : Equiv.Perm L) {d : ℝ} (he : ∀ i j, |e i j| ≤ d) :
    |holderWeight e M| ≤ Fintype.card L * d := by
  calc |holderWeight e M| ≤ ∑ j, |e (M j) j| := Finset.abs_sum_le_sum_abs _ _
       _ ≤ ∑ _ : L, d := sum_le_sum fun j _ => he _ _
       _ = _ := by simp

/-- For distinct labels, no cell receives both the positive and negative
subpiece adjustment. -/
theorem entry_perturbation (a err : L → L → ℝ) (z : L → ℝ) (j l : L) (hjl : j ≠ l)
    (b : Bool) {B η : ℝ} (hz : ∀ i, |z i| ≤ B) (he : ∀ i t, |err i t| ≤ 5*η)
    (i t : L) : |individualTable a err z j l b i t - a i t| ≤ B + 5*η := by
  have he' := abs_le.mp (he i t)
  have hz' := abs_le.mp (hz i)
  have hn := abs_nonneg (z i)
  have cap := hz i
  by_cases hj : t = j
  · subst t
    cases b <;> simp [individualTable,hjl] <;> apply abs_le.mpr <;> constructor <;> linarith
  by_cases hl : t = l
  · subst t
    cases b <;> simp [individualTable,Ne.symm hjl] <;> apply abs_le.mpr <;> constructor <;> linarith
  cases b <;> simp [individualTable,hj,hl] <;> linarith [he i t]

/-- Entrywise perturbation controls the previously specified near-favorite matching. -/
theorem preserve_near_favorites (G : L → L → Prop) (a a' : L → L → ℝ) (M : Equiv.Perm L)
    {t e : ℝ} (near : ∀ i j, G i j → a i j ≤ a i (M i) + t)
    (ed : ∀ i j, |a' i j-a i j| ≤ e) :
    ∀ i j, G i j → a' i j ≤ a' i (M i) + (t+2*e) := by
  intro i j openEdge
  have := abs_le.mp (ed i j)
  have := abs_le.mp (ed i (M i))
  linarith [near i j openEdge]

/-- Comparing one surviving matching to high and low signed witnesses in the
two orientations yields a large loss in one of the two perturbed markets. -/
theorem signed_loss {baseD baseE baseJ valD valE valJ oldOpt newHi newLo
    errD errE epJ emJ spread δ e : ℝ}
    (cheapD : oldOpt - δ ≤ baseD) (cheapE : oldOpt - δ ≤ baseE)
    (optJ : baseJ ≤ oldOpt) (osc : spread ≤ valD-valE)
    (hi : baseD + errD + valD ≤ newHi) (lo : baseE + errE - valE ≤ newLo)
    (bD : |errD| ≤ e) (bE : |errE| ≤ e) (bp : |epJ| ≤ e) (bm : |emJ| ≤ e) :
    (spread-2*δ-4*e)/2 ≤ newHi-(baseJ+epJ+valJ) ∨
    (spread-2*δ-4*e)/2 ≤ newLo-(baseJ+emJ-valJ) := by
  have := abs_le.mp bD
  have := abs_le.mp bE
  have := abs_le.mp bp
  have := abs_le.mp bm
  by_contra! fail
  linarith

end
end Cake.NearCubic.Exchange
