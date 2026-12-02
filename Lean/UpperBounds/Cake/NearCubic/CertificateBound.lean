import Cake.NearCubic.Accounting
import Cake.NearCubic.Certificates

/-! # From the open-graph certificate count to a query budget -/

namespace Cake.NearCubic.Certificates

/-- Every smaller graph embeds its certificates in the original graph without changing
the encoded matching or the directed arcs. -/
def weaken {V : Type*} [Fintype V] {G H : V → V → Prop}
    (sub : ∀ x y, H x y → G x y) (c : Certificate H) : Certificate G :=
  ⟨c.val,fun x => sub _ _ (c.property.1 x),fun e he =>
    ⟨(c.property.2.1 e he).1, sub _ _ (c.property.2.1 e he).2⟩,
    c.property.2.2⟩

theorem weaken_injective {V : Type*} [Fintype V] {G H : V → V → Prop}
    (sub : ∀ x y, H x y → G x y) : Function.Injective (weaken sub) :=
  fun _ _ h => Subtype.ext (congrArg (fun z : Certificate G => z.val) h)

/-- If every certificate left in the smaller graph avoids the marked family, all its
certificates can be counted alongside, and disjointly from, the eliminated certificates. -/
theorem retirement_count {V : Type*} [Fintype V] {G H : V → V → Prop}
    (sub : ∀ x y, H x y → G x y) (marked : Finset (Certificate G))
    (dead : ∀ c : Certificate H, weaken sub c ∉ marked) :
    Fintype.card (Certificate H) + marked.card ≤ Fintype.card (Certificate G) := by
  classical
  let f (c : Certificate H) : ↥(markedᶜ) :=
    ⟨weaken sub c, Finset.mem_compl.mpr (dead c)⟩
  have inj : Function.Injective f := fun _ _ h => weaken_injective sub (congrArg Subtype.val h)
  have h := Fintype.card_le_of_injective f inj
  have hm := marked.card_le_univ
  simp only [Fintype.card_coe,Finset.card_compl] at h
  omega

/-- Interface with the placement lemma's one-sixth guarantee. -/
theorem retirement_sixths {V : Type*} [Fintype V] {G H : V → V → Prop}
    (sub : ∀ x y, H x y → G x y) (marked : Finset (Certificate G))
    (dead : ∀ c : Certificate H, weaken sub c ∉ marked)
    (large : Fintype.card (Certificate G) ≤ 6*marked.card) :
    6*Fintype.card (Certificate H) ≤ 5*Fintype.card (Certificate G) := by
  have := retirement_count sub marked dead
  omega

/-- The paper's small-code estimate, specialized to its actual graph certificates. -/
theorem card_bound {n : ℕ} (G : Fin n → Fin n → Prop) (hn : 0 < n) :
    Fintype.card (Certificate G) ≤ (2*n)^(5*n) := by
  apply Accounting.certificate_count_bound hn (fun c x => c.val.1 x) (fun c => c.val.2)
  · intro x y hm he
    exact Subtype.ext (Prod.ext (Equiv.ext (fun i => congrFun hm i)) he)
  · intro c
    exact c.property.2.2.1.trans (Nat.mul_le_mul_left _ (by simp))

/-- Total ordinary-query bound for a costed execution with the true root graph:
the certificate encoding and its nonemptiness follow from the graph hypotheses. -/
theorem costed_query_bound {n : ℕ} (hn : 0 < n) (G : Fin n → Fin n → Prop)
    (m : Equiv.Perm (Fin n)) (hm : ∀ x, G x (m x)) (hs : Strong (Contracted G m))
    {ρ base fee Q : ℝ} (hρ : 0 < ρ) (hlt : ρ < 1) (hb : 0 ≤ base) (hf : 0 ≤ fee)
    (run : Accounting.Costed ρ base fee n (Fintype.card (Certificate G)) Q) :
    Q ≤ (base*(10/(-Real.log ρ)+2)+2*fee)*(n:ℝ)^3*(1+(n.log2:ℝ))^2 := by
  haveI : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  haveI := exists_certificate G m hm hs
  exact run.nearCubic hρ hlt hb hf hn Fintype.card_pos (card_bound G hn)

/-- Choosing one integer constant independent of population size gives the integer
query budget used by the Robertson--Webb protocol interface. -/
theorem nat_query_bound {n q : ℕ} (hn : 0 < n) (G : Fin n → Fin n → Prop)
    (m : Equiv.Perm (Fin n)) (hm : ∀ x, G x (m x)) (hs : Strong (Contracted G m))
    {ρ base fee : ℝ} (hρ : 0 < ρ) (hlt : ρ < 1) (hb : 0 ≤ base) (hf : 0 ≤ fee)
    (run : Accounting.Costed ρ base fee n (Fintype.card (Certificate G)) (q:ℝ)) :
    q ≤ ⌈base*(10/(-Real.log ρ)+2)+2*fee⌉₊ * n^3 * (1 + n.log2)^2 := by
  have h := costed_query_bound hn G m hm hs hρ hlt hb hf run
  have h' := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (Nat.le_ceil (base*(10/(-Real.log ρ)+2)+2*fee)) (by positivity : (0:ℝ) ≤ (n:ℝ)^3))
    (by positivity : (0:ℝ) ≤ (1+(n.log2:ℝ))^2)
  exact_mod_cast h.trans h'

end Cake.NearCubic.Certificates
