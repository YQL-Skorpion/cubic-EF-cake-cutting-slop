import Cake.NearCubic.FundedTrial
import Cake.NearCubic.ExchangePhysicalProgress
import Cake.NearCubic.StageRetire

/-! Complete the numerical Proposition 10 from its *one common funded
trial*. In the flat branch the selected P6 witness supplies both inputs of
Lemma 8. A signed physical swap, a null split, or an explicit fractional
nonflat plan uses the same recorded payments and the same new bank. -/
namespace Cake.NearCubic.FundedFinish
open Physical Pricing TwoTrial Stage Matching Exchange Certificates
open Classical
open scoped BigOperators
noncomputable section
variable {n : ℕ} [NeZero n] {P : Type} [Fintype P] [DecidableEq P]

/-- Mark by the actual supported margin at the chosen physical optimum.
Each nominal broken certificate contains an admissible member touching
one of these margins, even if its other edges have small slack. -/
theorem margin_count (G : Fin n → Fin n → Prop) (a : Fin n → Fin n → ℝ) (O : Equiv.Perm (Fin n)) (price : Fin n → ℝ)
    {u h : ℝ} (hits : Fintype.card (Certificate G) ≤ 2*(Finset.univ.filter (Broken G a O u)).card)
    (witness : ∀ c, Broken G a O u c → ∃ M ∈ admissible c, ∃ j, h ≤ slack a O price (M j) j) :
    let left := fun i j => G i j ∧ ¬(h ≤ slack a O price i j)
    2*Fintype.card (Certificate left) ≤ Fintype.card (Certificate G) := by
  intro left
  have num := retirement_count (H:=left) (G:=G) (fun _ _ e => e.1) (Finset.univ.filter (Broken G a O u)) (by
    intro c inc
    obtain ⟨M,valid,j,margin⟩ := witness _ (Finset.mem_filter.mp inc).2
    have openAt := admissible_open c (show M ∈ admissible c from valid) (M j)
    rw [Equiv.symm_apply_apply] at openAt
    exact openAt.2 margin)
  omega

structure ExchangeProgress (G : Fin n → Fin n → Prop) (base : Fin n → Fin n → ℝ) (owner : P → Fin n)
    (parents : Fin n → P → ℝ) (z : Fin n → ℝ) (A B : P) (u : ℝ) where
  actual : Fin n → Fin n → ℝ
  optimum : Equiv.Perm (Fin n)
  prices : Fin n → ℝ
  physical : actual=(fun i j => base i j+parked owner parents (.refl P) i j) ∨
    ∃ π : Equiv.Perm P, actual=(fun i j => base i j+parked owner (modified parents z A B) π i j)
  common : Optimal G actual optimum
  nonnegative : ∀ j, 0≤prices j
  supported : Supports G actual optimum prices
  affordable : (∑ j,prices j)≤1/4
  retirement : 2*Fintype.card (Certificate (fun i j => G i j ∧ ¬(u/(n:ℝ) ≤ slack actual optimum prices i j))) ≤ Fintype.card (Certificate G)

/-- All inputs are physical totals or the calibrated inequalities proved by
`finance_checked`. The calculation `base = physical_table − parked` keeps
both alternatives in exactly the normalization used by the after-market. -/
theorem complete (T whole cut : Fin n → Fin n → ℝ) (C : Fin n → ℝ) (anchor pivot r : Fin n) (G : Fin n → Fin n → Prop)
    (owner : P → Fin n) (onto : Function.Surjective owner) (parents : Fin n → P → ℝ) (A B : P) (diff : A≠B) (raw : Fin n → ℝ)
    {N t e : ℝ} (hk : 2≤(n:ℝ)) (hn : N=1000*(n:ℝ)) (tp : 0<t) (tm : t≤1/N^1200)
    (ep : 0≤e) (em : e≤t/N^16) (pp : 0<bank C cut pivot) (ready : Prepared T whole cut (bank C cut) C pivot anchor G e N)
    (openId : ∀ i, G i i) (B0 : ∀ i, 0≤bank C cut i) (reference : raw r=0)
    (far : t/2 ≤ |raw pivot|/bank C cut pivot) (small : ∀ i, 0<bank C cut i → |raw i|/bank C cut i ≤ 1/N^600)
    (sameStock : ∀ i, 0<bank C cut i → ∀ a b, |parents i a-parents i b| ≤ e*bank C cut i) :
    let reserve := bank C cut; let k := (n:ℝ); let norm := fun i j => physical T whole cut (.refl _) i j/reserve i
    let free := fun i a => parents i a/reserve i; let z := fun i => raw i/reserve i; let u := (t/2)/(16*k^2)
    (∃ (M : Equiv.Perm (Fin n)) (β : ℝ), 1/N^100 ≤ β ∧ 0<β ∧
      Nonempty (Seed Bool G (effective T whole cut C reserve pivot anchor M) (cellMass C cut reserve pivot) ((1/N^12)/(2*k)) β) ∧
      ∀ i j, reserve i=0 → G i j → physical T whole cut M i j ≤ physical T whole cut M i i) ∨
    ((∃ i, reserve i=0) ∧ (∀ i j, reserve i=0 → G i j → physical T whole cut (.refl _) i j ≤ physical T whole cut (.refl _) i i) ∧
      ∀ i j, 0<reserve i → G i j → norm i j ≤ norm i i+1/N^12) ∨
    ((∀ i, 0<reserve i) ∧ Nonempty (ExchangeProgress G (fun i j => norm i j-parked owner free (.refl P) i j) owner free z A B u)) := by
  intro reserve k norm free z u
  rcases prepared_outcome T whole cut C anchor pivot G (by simpa using hk) (by simpa using hn) tp tm em pp ready with ⟨E,capE,price,bill,near,nul⟩ | plan
  · right
    by_cases null : ∃ i, reserve i=0
    · exact Or.inl ⟨null,nul,fun i j pos ij => (near i j pos ij).trans (add_le_add le_rfl capE)⟩
    · right; have pos i : 0<reserve i := lt_of_le_of_ne (B0 i) (fun eq => null ⟨i,eq.symm⟩)
      let base := fun i j => norm i j-parked owner free (.refl P) i j
      have baseline (i j) : base i j+parked owner free (.refl P) i j=norm i j := by dsimp [base]; ring
      have E0 : 0≤E := by have h := near pivot pivot pp (openId _); linarith
      have dim (i : Fin n) (a b : P) : |free i a-free i b|≤e := by
        change |parents i a/reserve i-parents i b/reserve i|≤e
        rw [←sub_div,abs_div,abs_of_pos (pos i)]; exact (div_le_iff₀ (pos i)).mpr (sameStock i (pos i) a b)
      have zero : z r=0 := by dsimp [z]; rw [reference,zero_div]
      have bounds i : |z i|=|raw i|/reserve i := by simp [z,abs_div,abs_of_pos (pos i)]
      obtain ⟨actual,O,p,phys,opt,p0,sup,aff,count,each⟩ := physical_half owner onto base free z A B diff ep E0 (show 0<t/2 by positivity) dim
        ⟨r,pivot,zero,(bounds pivot).symm ▸ far⟩ (fun i => (bounds i).trans_le (small i (pos i)))
        (u:=u) (by simp [u,k]) (by simpa using price) (by simpa [u,k,div_eq_mul_inv,mul_assoc] using bill) G (.refl (Fin n)) openId
        (by intro i j ij; simpa only [baseline,Equiv.refl_apply] using near i j (pos i) ij)
      exact ⟨pos,⟨⟨actual,O,p,phys,opt,p0,sup,aff,margin_count G actual O p count (by simpa using each)⟩⟩⟩
  · exact Or.inl (by simpa [k] using plan)

end
end Cake.NearCubic.FundedFinish
