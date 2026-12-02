import Cake.NearCubic.ExchangeGraph
import Cake.NearCubic.Certificates

namespace Cake.NearCubic.Exchange
noncomputable section
open Finset Certificates
open Classical

variable {L : Type*} [Fintype L] [DecidableEq L] {G : L → L → Prop}

/-- The matchings allowed by a sparse certificate, oriented label to buyer. -/
def admissible (c : Certificate G) : Finset (Equiv.Perm L) :=
  graphMatchings c.val.1 (edges c.val.2)

theorem distinguished_mem (c : Certificate G) : c.val.1.symm ∈ admissible c := by
  simp [admissible,graphMatchings]

theorem admissible_open (c : Certificate G) {M : Equiv.Perm L} (hM : M ∈ admissible c) :
    ∀ i, G i (M.symm i) := by
  intro i
  simp only [admissible,graphMatchings,mem_filter,mem_univ,true_and] at hM
  have h := hM (M.symm i)
  rw [M.apply_symm_apply] at h
  rcases h with eq|arc
  · have v := congrArg c.val.1 eq
    simp only [Equiv.apply_symm_apply] at v
    rw [← v]; exact c.property.1 i
  · have v := (c.property.2.1 _ arc).2
    simpa [Contracted] using v

theorem admissible_preconnected (c : Certificate G) : (coholderGraph (admissible c)).Preconnected :=
  coholders_of_contracted _ _ c.property.2.2.2

/-- Simultaneous exchanges, specialized to the certificates used in recursive
accounting. The graph-to-matching connection is part of this theorem. -/
theorem scatter_certificates [Nonempty L] (G : L → L → Prop) (a P Q : L → L → ℝ)
    {g : ℝ} (hg : 0 < g) (hosc : ∀ s, ∃ u v, g ≤ |(P s u-Q s u) - (P s v-Q s v)|) :
    ∃ (π : Equiv.Perm L) (b : L → Bool), Fintype.card (Certificate G) ≤ 6 *
      (univ.filter fun c : Certificate G =>
        Good a P Q π b (admissible c) (g / (4 * Fintype.card L))).card :=
  scatter admissible admissible_preconnected a P Q hg hosc
end
end Cake.NearCubic.Exchange
