import Cake.Cubic.CertificateArcs
import Cake.Cubic.CertificateBalance

/-! # Physical reference equalization transfers

One step of the arithmetic balancing controller is implemented by taking
a circular arc from the selected donor. Its endpoints are available for
certification before the transfer is committed. -/
namespace Cake.Cubic

open Cake.NearCubic Cake.NearCubic.Physical IntervalRW
open scoped BigOperators Classical
noncomputable section

variable {I : Type*} {n : ℕ}

def referenceAmount (ref : Fin n) (target : I → ℝ)
    (bins : I → List (Cell n)) (d r : I) : ℝ :=
  min (total ref (bins d) - target d) (target r - total ref (bins r))

def referenceArc (ref : Fin n) (target : I → ℝ) (bins : I → List (Cell n)) (d r : I)
    (u : UnitPoint) : Dialogue (Fin n) (ArcPieces n) :=
  circularChartCut ref ((u : ℝ) * total ref (bins d)) (referenceAmount ref target bins d r) (bins d)

/-- Every proposed transfer with a legal start and a positive donor-to-
recipient pair executes in at most two priced chart cuts. -/
theorem referenceArc_checked (ref : Fin n) (target : I → ℝ) (bins : I → List (Cell n)) (d r : I)
    (u : UnitPoint) (sound : Sound v (bins d)) (targetNonneg : 0 ≤ target d)
    (surplus : target d < total ref (bins d)) (deficit : total ref (bins r) < target r) :
    Dialogue.Checked v (fun out => out.Correct v ref (bins d) ((u : ℝ) * total ref (bins d))
      (referenceAmount ref target bins d r))
      (2 * (n + 1)) (referenceArc ref target bins d r u) := by
  have stock : 0 ≤ total ref (bins d) := targetNonneg.trans surplus.le
  apply circularChartCut_checked v ref (bins d) _ _ sound
  · exact mul_nonneg u.property.1 stock
  · exact mul_le_of_le_one_left stock u.property.2
  · exact (lt_min (sub_pos.mpr surplus) (sub_pos.mpr deficit)).le
  · exact (min_le_left ..).trans (sub_le_self _ targetNonneg)

/-- Commit an already checked proposal. The returned donor stock excludes
the transferred arc. The recipient's recorded pieces remain available in
the returned chart, but such a bin cannot later be a donor. -/
def commitReferenceArc (bins : I → List (Cell n)) (d r : I) (out : ArcPieces n)
    (i : I) : List (Cell n) :=
  if i = d then out.rest else if i = r then bins i ++ out.arc else bins i

theorem commitReferenceArc_sound {out : ArcPieces n} {v : Fin n → Valuation}
    {ref : Fin n} {bins : I → List (Cell n)} {d r : I} {start length : ℝ}
    (cert : out.Correct v ref (bins d) start length) (sound : ∀ i, Sound v (bins i))
    (i : I) : Sound v (commitReferenceArc bins d r out i) := by
  by_cases hd : i = d
  · simpa [commitReferenceArc, hd] using cert.2.2.1
  by_cases hr : i = r
  · simp only [commitReferenceArc, if_neg hd, if_pos hr]
    intro c hc a
    rcases List.mem_append.mp hc with h | h
    · exact sound i c h a
    · exact cert.2.1 c h a
  · simpa [commitReferenceArc, hd, hr] using sound i

/-- The physical commitment implements the recorded reference transfer
exactly. Other rows' values are carried by the same cut certificate. -/
theorem commitReferenceArc_amounts {out : ArcPieces n} {v : Fin n → Valuation}
    {ref : Fin n} {bins : I → List (Cell n)} {d r : I} {start : ℝ} {target : I → ℝ}
    (cert : out.Correct v ref (bins d) start (referenceAmount ref target bins d r))
    (surplus : target d < total ref (bins d)) (deficit : total ref (bins r) < target r) :
    (fun i => total ref (commitReferenceArc bins d r out i)) =
      referenceMove (fun i => total ref (bins i)) target d r := by
  have dr : d ≠ r := by
    rintro rfl; exact (lt_asymm surplus deficit).elim
  have own := circularCut_value cert
  have remain : total ref out.rest = total ref (bins d) - referenceAmount ref target bins d r := by
    linarith [own.1, own.2 ref]
  funext i
  by_cases hd : i = d
  · subst i
    simpa [commitReferenceArc, referenceMove, referenceAmount, dr] using remain
  by_cases hr : i = r
  · subst i
    simp [commitReferenceArc, referenceMove, referenceAmount, dr.symm, own.1]
  · simp [commitReferenceArc, referenceMove, hd, hr]

theorem commitReferenceArc_read {out : ArcPieces n} {v : Fin n → Valuation}
    {ref : Fin n} {bins : I → List (Cell n)} {d r : I} {start : ℝ} {target : I → ℝ}
    (cert : out.Correct v ref (bins d) start (referenceAmount ref target bins d r))
    (surplus : target d < total ref (bins d)) (deficit : total ref (bins r) < target r) :
    ReferenceStep target (fun i => total ref (bins i))
      (fun i => total ref (commitReferenceArc bins d r out i)) :=
  ⟨d, r, surplus, deficit, commitReferenceArc_amounts cert surplus deficit⟩

/-- A committed transfer conserves all additive chart content across the
family of bins, including the number of appearances of each point. -/
theorem commitReferenceArc_conserves [Fintype I]
    {out : ArcPieces n} {v : Fin n → Valuation} {ref : Fin n}
    {bins : I → List (Cell n)} {d r : I} {start length : ℝ}
    (cert : out.Correct v ref (bins d) start length) (dr : d ≠ r)
    {A : Type*} [AddCommMonoid A] (w : Content A) :
    (∑ i, w.cells (commitReferenceArc bins d r out i)) = ∑ i, w.cells (bins i) := by
  let rest := ((Finset.univ : Finset I).erase d).erase r
  have separate (f : I → A) : (∑ i, f i) = (∑ i ∈ rest, f i) + f r + f d := by
    rw [Finset.sum_erase_add _ _ (Finset.mem_erase.mpr ⟨dr.symm, Finset.mem_univ _⟩),
      Finset.sum_erase_add _ _ (Finset.mem_univ _)]
  rw [separate (fun i => w.cells (commitReferenceArc bins d r out i)),
    separate (fun i => w.cells (bins i))]
  have unchanged : (∑ i ∈ rest, w.cells (commitReferenceArc bins d r out i)) =
      ∑ i ∈ rest, w.cells (bins i) := by
    apply Finset.sum_congr rfl
    intro i hi
    have hi' := Finset.mem_erase.mp hi
    simp [commitReferenceArc, hi'.1, (Finset.mem_erase.mp hi'.2).1]
  rw [unchanged]
  simp [commitReferenceArc, dr.symm]
  rw [← circularCut_conserves cert w]
  ac_rfl

end
end Cake.Cubic
