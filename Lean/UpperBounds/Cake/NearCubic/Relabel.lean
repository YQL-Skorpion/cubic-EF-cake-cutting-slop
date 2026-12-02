import Cake.NearCubic.Certificates

/-! Arbitrary named buyer and label partitions may be put into the block
coordinates of the certificate-counting lemma by two independent bijections. -/
namespace Cake.NearCubic.Certificates
open Relation
open scoped BigOperators

/-- Renaming buyers and labels separately preserves the elementary condition. -/
theorem elementary_reindex {U W : Type*} (buyers labels : U ≃ W) (G : W → W → Prop)
    (elem : Elementary G) : Elementary (fun i j => G (buyers i) (labels j)) := by
  intro m hm x y
  let big := buyers.symm.trans (m.trans labels)
  have openM (z : W) : G z (big z) := by simpa [big] using hm (buyers.symm z)
  have reaches := elem big openM (buyers x) (buyers y)
  have lift {v w : W} (h : Contracted G big v w) :
      Contracted (fun i j => G (buyers i) (labels j)) m (buyers.symm v) (buyers.symm w) := by
    simpa only [Contracted,big,Equiv.trans_apply,Equiv.apply_symm_apply] using h
  simpa only [Function.onFun,Equiv.symm_apply_apply] using ReflTransGen.lift buyers.symm (fun _ _ => lift) _ _ reaches

private def renamed {U W : Type*} (buyers : U ≃ W) : Arc U ↪ Arc W :=
  (buyers.prodCongr buyers).toEmbedding

/-- Transport a certificate found in block coordinates back to the named
buyer and label sets. All nonmatching arcs are recorded in buyer coordinates. -/
noncomputable def rename {U W : Type*} [Fintype U] [Fintype W] (buyers labels : U ≃ W)
    (G : W → W → Prop) (c : Certificate (fun i j => G (buyers i) (labels j))) :
    Certificate G := by
  classical
  let m := buyers.symm.trans (c.val.1.trans labels)
  let A := c.val.2.map (renamed buyers)
  refine ⟨(m,A),?_,?_,?_,?_⟩
  · intro z
    simpa [m] using c.property.1 (buyers.symm z)
  · intro e h
    obtain ⟨z,hz,rfl⟩ := Finset.mem_map.mp h
    have ok := c.property.2.1 z hz
    refine ⟨fun eq => ok.1 (buyers.injective eq),?_⟩
    change G (buyers z.1) (labels (c.val.1 (buyers.symm (buyers z.2))))
    simpa only [Contracted,Equiv.symm_apply_apply] using ok.2
  · exact (Finset.card_map _).le.trans (by
      simpa only [← Fintype.card_congr buyers] using c.property.2.2.1)
  · intro x y
    have path := c.property.2.2.2 (buyers.symm x) (buyers.symm y)
    have lift {a b : U} (h : edges c.val.2 a b) : edges A (buyers a) (buyers b) :=
      Finset.mem_map.mpr ⟨(a,b),h,rfl⟩
    simpa only [Function.onFun,Equiv.apply_symm_apply] using ReflTransGen.lift buyers (fun _ _ => lift) _ _ path

theorem rename_injective {U W : Type*} [Fintype U] [Fintype W] (buyers labels : U ≃ W)
    (G : W → W → Prop) : Function.Injective (rename buyers labels G) := by
  intro c d eq
  apply Subtype.ext; apply Prod.ext
  · apply Equiv.ext; intro x
    have h := congrArg (fun z : Certificate G => z.val.1 (buyers x)) eq
    change labels (c.val.1 (buyers.symm (buyers x))) = labels (d.val.1 (buyers.symm (buyers x))) at h
    simpa only [Equiv.symm_apply_apply,Equiv.apply_eq_iff_eq] using h
  · have h := congrArg (fun z : Certificate G => z.val.2) eq
    exact Finset.map_injective _ h

/-- Lemma 11 for an actual named parent, without requiring its buyer–label
pairing to coincide with the local names chosen for its children. -/
theorem named_partition_count {B W : Type*} [Fintype B] [Nonempty B] [Fintype W]
    {V : B → Type*} [∀ i, Fintype (V i)] [∀ i, Nonempty (V i)]
    (buyers labels : Sigma V ≃ W) (child : (i : B) → V i → V i → Prop) (G : W → W → Prop)
    (elem : Elementary G) (inside : ∀ i x y, child i x y → G (buyers ⟨i,x⟩) (labels ⟨i,y⟩)) :
    ∏ i, Fintype.card (Certificate (child i)) ≤ Fintype.card (Certificate G) :=
  (product_counts_le_parent _ (elementary_reindex buyers labels G elem) inside).trans
    (Fintype.card_le_of_injective _ (rename_injective buyers labels G))

end Cake.NearCubic.Certificates
