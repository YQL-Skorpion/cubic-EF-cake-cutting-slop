import Cake.NearCubic.StageMarket
import Cake.NearCubic.Relabel
import Cake.NearCubic.GatherCost

/-! Contract the compulsory splits that precede the next elementary markets.
Each nested split carries separate identifications of its buyer and label
sets. Composing them allows the leaf certificates to be glued in the original
elementary parent, even when an intermediate graph has no certificate. -/
namespace Cake.NearCubic.Frontier
open Stage Certificates Dialogue
noncomputable section
open Classical
variable {n : ℕ}

structure Parts (n : ℕ) where
  names : Type
  finite : Fintype names
  inhabited : Nonempty names
  market : names → Market n
  join : (names → Allocation (Fin n)) → Allocation (Fin n)

attribute [instance] Parts.finite Parts.inhabited

def Parts.one (s : Market n) : Parts n := ⟨Unit,inferInstance,inferInstance,fun _ => s,fun f => f ()⟩

def Parts.nest (p : Parts n) (z : p.names → Parts n) : Parts n where
  names := Σ i, (z i).names
  finite := inferInstance
  inhabited := ⟨⟨Classical.choice p.inhabited, Classical.choice (z _).inhabited⟩⟩
  market a := (z a.1).market a.2
  join f := p.join (fun i => (z i).join (fun j => f ⟨i,j⟩))

structure Cover (s : Market n) (p : Parts n) where
  buyers : (Σ i, Fin (p.market i).k) ≃ Fin s.k
  labels : (Σ i, Fin (p.market i).k) ≃ Fin s.k
  inside : ∀ i j l, (p.market i).graph j l → s.graph (buyers ⟨i,j⟩) (labels ⟨i,l⟩)

def Cover.one (s : Market n) : Cover s (.one s) where
  buyers := { toFun a := a.2, invFun i := ⟨(),i⟩, left_inv := by rintro ⟨⟨⟩,i⟩; rfl, right_inv := fun _ => rfl }
  labels := { toFun a := a.2, invFun i := ⟨(),i⟩, left_inv := by rintro ⟨⟨⟩,i⟩; rfl, right_inv := fun _ => rfl }
  inside _ _ _ h := h

private def nestedEquiv (s : Market n) (p : Parts n) (z : p.names → Parts n)
    (top : (Σ i, Fin (p.market i).k) ≃ Fin s.k)
    (under : ∀ i, (Σ j, Fin ((z i).market j).k) ≃ Fin (p.market i).k) :
    (Σ a, Fin ((p.nest z).market a).k) ≃ Fin s.k :=
  (Equiv.sigmaAssoc (fun i j => Fin ((z i).market j).k)).trans ((Equiv.sigmaCongrRight under).trans top)

def Cover.nest {s : Market n} {p : Parts n} (top : Cover s p) (z : p.names → Parts n)
    (under : ∀ i, Cover (p.market i) (z i)) : Cover s (p.nest z) where
  buyers := nestedEquiv s p z top.buyers (fun i => (under i).buyers)
  labels := nestedEquiv s p z top.labels (fun i => (under i).labels)
  inside a j l edge := top.inside _ _ _ ((under a.1).inside a.2 j l edge)

theorem Cover.population {s : Market n} {p : Parts n} (tiles : Cover s p) :
    ∑ a, (p.market a).k = s.k := by simpa using Fintype.card_congr tiles.buyers

theorem Cover.entropy {s : Market n} {p : Parts n} (tiles : Cover s p)
    (elem : Elementary s.graph) : ∏ a, (p.market a).count ≤ s.count := by
  letI (i : p.names) : Nonempty (Fin (p.market i).k) := ⟨⟨0,(p.market i).positive⟩⟩
  exact named_partition_count tiles.buyers tiles.labels (fun i => (p.market i).graph) _ elem tiles.inside

def Cover.lift {s : Market n} {p : Parts n} (tiles : Cover s p) (t : Market n)
    (buyers labels : Fin s.k ≃ Fin t.k)
    (parent : ∀ i j, s.graph i j → t.graph (buyers i) (labels j)) : Cover t p :=
  ⟨tiles.buyers.trans buyers,tiles.labels.trans labels,fun i j l e => parent _ _ (tiles.inside i j l e)⟩

def Parts.card (p : Parts n) := Fintype.card p.names

theorem Parts.nest_card (p : Parts n) (z : p.names → Parts n) :
    (p.nest z).card = ∑ i, (z i).card := Fintype.card_sigma

theorem Parts.card_pos (p : Parts n) : 0<p.card := Fintype.card_pos

/-- The t−1 branch multiplicities telescope, whatever the shape of the
intermediate trees of compulsory splits. -/
theorem merge_charge (p : Parts n) (z : p.names → Parts n) (unit step : ℕ) (sub : p.names → ℕ)
    (localBill : step≤unit*(p.card-1)) (subBill : ∀ i, sub i ≤ unit*((z i).card-1)) :
    step+(∑ i, sub i) ≤ unit*((p.nest z).card-1) := by
  have h := Nat.add_le_add localBill (Finset.sum_le_sum (s:=Finset.univ) (fun i _ => subBill i))
  have sum := Finset.sum_congr (s₁:=Finset.univ) (s₂:=Finset.univ) rfl (fun i _ =>
    Nat.sub_add_cancel (show 1≤(z i).card from (z i).card_pos))
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_id,mul_one] at sum
  rw [←Finset.mul_sum,←Nat.mul_add] at h
  rw [Parts.nest_card]
  have eq : p.card-1+∑ i, ((z i).card-1) = (∑ i, (z i).card)-1 := by
    change (∑ i, ((z i).card-1)) + p.card = _ at sum
    have := p.card_pos; omega
  rwa [eq] at h

end
end Cake.NearCubic.Frontier
