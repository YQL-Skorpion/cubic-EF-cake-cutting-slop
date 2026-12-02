import Cake.NearCubic.Frontier
import Mathlib.Order.Lattice.Nat

/-! A certificate count that can be used at every split, even when a compulsory
child division occurs before the next elementary graph. Maximize the product of
certificate counts over all disjoint covers. Nesting the maximizing covers gives
the product inequality at the immediate children, precisely where the cubic query
charge is collected. At elementary markets the maximum is the usual count. -/
namespace Cake.SingleLog.GraphPotential
open NearCubic NearCubic.Stage NearCubic.Frontier NearCubic.Certificates
open Classical
noncomputable section
variable {n : ℕ}

def spectrum (s : Market n) : Set ℕ :=
  {q | ∃ p : Parts n, Nonempty (Cover s p) ∧ q = ∏ i, (p.market i).count}

def potential (s : Market n) : ℕ := sSup (spectrum s)

private theorem count_mem (s : Market n) : s.count ∈ spectrum s :=
  ⟨Parts.one s, ⟨Cover.one s⟩, by simp [Parts.one]⟩

private theorem bounded (s : Market n) : BddAbove (spectrum s) := by
  let full : Market n := {s with graph := fun _ _ => True}
  refine ⟨full.count,?_⟩
  rintro q ⟨p,⟨tiles⟩,rfl⟩
  apply (tiles.lift full (Equiv.refl _) (Equiv.refl _) (fun _ _ _ => trivial)).entropy
  exact fun _ _ _ _ => Relation.ReflTransGen.single trivial

theorem attained (s : Market n) :
    ∃ p : Parts n, Nonempty (Cover s p) ∧ potential s = ∏ i, (p.market i).count :=
  Nat.sSup_mem ⟨_,count_mem s⟩ (bounded s)

theorem cover_le {s : Market n} {p : Parts n} (tiles : Cover s p) :
    (∏ i, (p.market i).count) ≤ potential s :=
  le_csSup (bounded s) ⟨_,⟨tiles⟩,rfl⟩

/-- Removing open edges can only lower the extended count. This remains true
for a non-elementary intermediate graph immediately before a required split. -/
theorem relabel_le {s t : Market n} (buyers labels : Fin t.k ≃ Fin s.k)
    (inside : ∀ i j, t.graph i j → s.graph (buyers i) (labels j)) : potential t ≤ potential s := by
  obtain ⟨p,⟨tiles⟩,eq⟩ := attained t
  rw [eq]
  exact cover_le (tiles.lift s buyers labels inside)

theorem elementary {s : Market n} (h : Elementary s.graph) : potential s = s.count := by
  obtain ⟨p,⟨tiles⟩,hp⟩ := attained s
  exact le_antisymm (hp ▸ tiles.entropy h) (le_csSup (bounded s) (count_mem s))

theorem split {s : Market n} {p : Parts n} (tiles : Cover s p) :
    (∏ i, potential (p.market i)) ≤ potential s := by
  choose child has eq using fun i => attained (p.market i)
  have bound := cover_le (tiles.nest child (fun i => Classical.choice (has i)))
  calc
    _ = ∏ i, ∏ j, ((child i).market j).count := Finset.prod_congr rfl (fun i _ => eq i)
    _ = ∏ x : (Σ i, (child i).names), ((child x.1).market x.2).count :=
      (Fintype.prod_sigma' (fun i j => ((child i).market j).count)).symm
    _ ≤ _ := bound

private def single (s : Market n) (i : Fin s.k) (M : Equiv.Perm (Fin s.k)) : Market n where
  k := 1
  positive := by decide
  buyer := ⟨fun _ => s.buyer i, fun _ _ _ => Subsingleton.elim _ _⟩
  label := ⟨fun _ => s.label (M i), fun _ _ _ => Subsingleton.elim _ _⟩
  fixed := fun _ => []
  bank := []
  graph := fun _ _ => True
  incumbent := Equiv.refl _

theorem positive {s : Market n} (M : Equiv.Perm (Fin s.k)) (feasible : ∀ i, s.graph i (M i)) :
    0 < potential s := by
  letI : Nonempty (Fin s.k) := ⟨⟨0,s.positive⟩⟩
  let p : Parts n := ⟨Fin s.k,inferInstance,inferInstance,fun i => single s i M,fun _ _ => ∅⟩
  let buyers : (Σ i, Fin (p.market i).k) ≃ Fin s.k :=
    {toFun := fun x => x.1, invFun := fun i => ⟨i,(0 : Fin 1)⟩,
     left_inv := by rintro ⟨i,j⟩; have e : (0 : Fin 1) = j := Subsingleton.elim _ _; cases e; rfl, right_inv := fun _ => rfl}
  let tiles : Cover s p := ⟨buyers,buyers.trans M,fun i _ _ _ => feasible i⟩
  have each (i : p.names) : 0 < (p.market i).count := by
    change 0 < Fintype.card (Certificate (fun _ _ : Fin 1 => True))
    haveI := exists_certificate (fun _ _ : Fin 1 => True) (Equiv.refl _)
      (fun _ => trivial) (fun _ _ => Relation.ReflTransGen.single trivial)
    exact Fintype.card_pos
  exact (Finset.prod_pos fun i _ => each i).trans_le (cover_le tiles)

theorem initial (hn : 0 < n) : potential (Market.initial hn) =
    Fintype.card (Certificate (fun _ _ : Fin n => True)) :=
  elementary (fun _ _ _ _ => Relation.ReflTransGen.single trivial)

end
end Cake.SingleLog.GraphPotential
