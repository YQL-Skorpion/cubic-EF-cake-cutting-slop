import Cake.SingleLog.RoundingReturn
import Cake.SingleLog.BalancedProposalExecution
import Cake.SingleLog.PhysicalConservation

/-! Return the expensive placement to the full parent label set. A positive
buyer must also dominate a frozen rival in the pooled null group. That rival
only received its rounded base grant; rematching can cost the buyer at most
twice the positive population times the coarse error. -/
namespace Cake.SingleLog.Preparation
open NearCubic NearCubic.Physical NearCubic.Rounding NearCubic.Matching Finset
open Cake.SingleLog.Mint Cake.SingleLog.Balanced Cake.SingleLog.PhysicalSplit
noncomputable section
variable {n k t a : ℕ} [NeZero n]

omit [NeZero n] in
private theorem stocks_append {v : Fin n → Valuation} {s t : Stock n}
    (hs : Sound v s) (ht : Sound v t) : Sound v (s++t) := by
  intro z hz; exact (List.mem_append.mp hz).elim (hs z) (ht z)

omit [NeZero n] in
private theorem scatter_sound (v : Fin n → Valuation) (label : Fin n ↪ Fin k) (Z : Fin n → Stock n)
    (sound : ∀ i, Sound v (Z i)) (j : Fin k) : Sound v (scatter label Z j) := by
  unfold scatter; split
  · exact sound _
  · intro z hz; simp at hz

omit [NeZero n] in
private theorem scatter_extras_sound (v : Fin n → Valuation) (pieces : Kind k t n → Stock n)
    {η scale r : ℝ} (M : Menu pieces η scale r) (grants : Fin n → Stock n)
    (label : Fin n ↪ Fin k) (mb mp : Equiv.Perm (Fin n)) (j : Fin k)
    (sound : ∀ l, Sound v (pieces l)) (paySound : ∀ i, Sound v (grants i)) :
    Sound v (scatter (mb.toEmbedding.trans label) (extras M grants mp) j) := by
  apply scatter_sound; intro i
  apply stocks_append
  · dsimp only [firstStock]; split <;> exact sound _
  · apply stocks_append _ (paySound _)
    dsimp only [otherStock]; split <;> exact sound _

/-- Tiling and all positive-row ledger readings after the extra pieces are
scattered, with the null-label base pieces still included. -/
theorem paid_cover (v : Fin n → Valuation) (B : FamilyBudget n a k t) (D : Fin a → Cell n)
    {fixed : Fin k → Stock n} {label : Fin n ↪ Fin k} {G : Fin n → Fin n → Prop}
    {home : Fin n → Fin t} {C : Finset (Fin n)} {sig : Signature n} {η scale τ : ℝ}
    (p : PaidPlacement fixed label G home η scale B.auxiliary τ) (fact : PaidFacts v B D C sig p) :
    let grants := globalGrants p.menu p.grants label p.placed.baseMatch p.placed.extraMatch
    let bank := fun b => p.pieces (groupColor b)
    (∀ x, (∑ j, (atPoint x).cells (grants j)) + (∑ b, (atPoint x).cells (bank b)) =
        ∑ z, (atPoint x).cells [D z]) ∧ (∀ j, Sound v (grants j)) ∧ (∀ b, Sound v (bank b)) := by
  intro grants bank
  refine ⟨fun x => (global_grants_cover p.menu p.grants label _ _ (atPoint x) (fact.grant_cover x)).trans
    (fact.cover x),?_,fun _ => fact.sound _⟩
  intro j; exact stocks_append (fact.sound _) (scatter_extras_sound v p.pieces p.menu p.grants label
    p.placed.baseMatch p.placed.extraMatch j fact.sound fact.grant_sound)

theorem paid_protected (v : Fin n → Valuation) (B : FamilyBudget n a k t) (D : Fin a → Cell n)
    (fixed : Fin k → Stock n) (label : Fin n ↪ Fin k) (G : Fin n → Fin k → Prop)
    (group : Fin k → Fin t) {C : Finset (Fin n)} {sig : Signature n} {η scale τ : ℝ}
    (p : PaidPlacement fixed label (fun i j => G i (label j)) (fun i => group (label i)) η scale B.auxiliary τ)
    (fact : PaidFacts v B D C sig p)
    (prec : Precision (k:ℝ) scale B.bank) (ηeq : η=scale^10*B.bank) (nk : n ≤ k)
    (isolated : ∀ i j, (∀ l, label l ≠ j) → group (label i) ≠ group j) (openId : ∀ i, G i (label i))
    (fav : ∀ i j, G i j → group (label i) = group j →
      value D B.base (fun i j => total i (fixed j)) i j ≤
        value D B.base (fun i j => total i (fixed j)) i (label i))
    (margin : ∀ i j, G i j → group (label i) ≠ group j →
      value D B.base (fun i j => total i (fixed j)) i j +20*B.bank ≤
        value D B.base (fun i j => total i (fixed j)) i (label i)) :
    FirstDivision.Protected (fun i j => total i (fixed j)) (fun i => label (p.placed.baseMatch i)) group G
      (globalGrants p.menu p.grants label p.placed.baseMatch p.placed.extraMatch)
      (fun b => p.pieces (groupColor b)) τ := by
  classical
  let M := p.placed.baseMatch
  let N := p.placed.extraMatch
  let grant := globalGrants p.menu p.grants label M N
  let bank := fun b => p.pieces (groupColor b)
  let actual := fun i j => total i (fixed j) + total i (grant j)
  let stock := assembleStocks p.pieces fixed label p.grants
  let full := finalStock p.menu.first p.menu.second p.menu.threshold stock.base stock.left stock.right
    stock.payment M N
  let base := fun i j => total i (fixed j)+total i (p.pieces (baseColor j))
  let plan := value D B.base (fun i j => total i (fixed j))
  let common := spare t n B.remaining B.bank B.auxiliary B.scale/k
  have home (i) : group (label i) = group (label (M i)) := p.placed.groupMatch i
  have bp (i) : 0 < total i (bank (group (label i))) := p.placed.bankPositive i
  have named (i j) : actual i (label (M j)) = total i (full j) := by
    have h := congrArg (total i) (positive_bundle p.menu fixed label p.grants M N j)
    simpa only [actual,grant,full,stock,assembleStocks,total,List.map_append,List.sum_append] using h
  have base_actual (i j) : stock.baseValue i j = base i (label j) := by
    simp [stock,Stocks.baseValue,assembleStocks,base,total]
  have η0 : 0 ≤ η := ηeq ▸ mul_nonneg (pow_nonneg prec.positive.le _) prec.bank.le
  have accurate (i j) : |base i j - (plan i j + common)| ≤ η := by
    convert fact.bases i j using 1
    dsimp only [base,plan,value,common]; congr 1; ring
  let H := fun i j => G i (label j) ∧ group (label i) = group (label j)
  have feasible : Feasible H (Equiv.refl _) := fun i => ⟨openId i,rfl⟩
  have near : NearFavorite H stock.baseValue (Equiv.refl _) (2*η) := by
    intro i j h
    simp only [base_actual,Equiv.refl_apply]
    have f := fav i (label j) h.1 h.2
    change plan i (label j) ≤ plan i (label i) at f
    linarith only [(abs_le.mp (accurate i (label j))).2,(abs_le.mp (accurate i (label i))).1,f]
  have grows (i j) : base i j ≤ actual i j := by
    have nn := total_nonneg v _ (scatter_extras_sound v p.pieces p.menu p.grants label M N j
      fact.sound fact.grant_sound) i
    dsimp only [actual,base,grant,globalGrants,total] at nn ⊢
    simp only [List.map_append,List.sum_append]; linarith
  refine ⟨?_,?_,?_⟩
  · intro i; rw [←home]; exact bp i
  · intro i j edge same
    change (actual i j - actual i (label (M i)))/total i (bank (group (label (M i)))) ≤ τ
    rw [←home i] at same ⊢
    by_cases known : ∃ l, label l=j
    · obtain ⟨l,rfl⟩ := known
      let q := M.symm l
      have mq : M q = l := M.apply_symm_apply _
      have gq := (home q).trans (congrArg (fun b => group (label b)) mq)
      have h := p.placed.internal i q (by simpa only [←mq] using edge) (same.trans gq.symm)
      change total i (full q)/total i (bank (group (label i))) ≤ total i (full i)/total i (bank (group (label i))) + τ at h
      rw [←mq,named,named,sub_div]
      linarith
    · exact False.elim ((isolated i j (fun l eq => known ⟨l,eq⟩)) same)
  · intro i j edge diff
    change actual i j + total i (bank (group j)) ≤ actual i (label (M i))
    rw [←home i] at diff
    by_cases known : ∃ l, label l=j
    · obtain ⟨l,rfl⟩ := known
      let q := M.symm l
      have mq : M q = l := M.apply_symm_apply _
      have gq := (home q).trans (congrArg (fun b => group (label b)) mq)
      have h := p.placed.outside i q (by simpa only [←mq] using edge) (fun eq => diff (eq.trans gq))
      change total i (full q)+total i (bank (group (label q))) ≤ total i (full i) at h
      rw [gq] at h; rw [←mq,named,named]; simpa only [mq] using h
    · have absent := fun l eq => known (Exists.intro l eq)
      have frozen : actual i j = base i j := by
        simp only [actual,base,grant,frozen_grant _ _ _ _ _ j absent]
      have loss := optimum_loss H stock.baseValue M p.placed.baseOptimal feasible
        (show 0 ≤ 2*η by positivity) near i
      simp only [Fintype.card_fin,base_actual] at loss
      have bigger := grows i (label (M i))
      have old := margin i j edge diff
      change plan i j + 20*B.bank ≤ plan i (label i) at old
      have room := prec.outside_budget
      dsimp only at room; rw [←ηeq] at room
      have bk := (abs_le.mp (fact.banks i (group j))).2
      change total i (bank (group j))-B.bank ≤ η at bk
      have nr : (n:ℝ) ≤ k := by exact_mod_cast nk
      rw [frozen]
      linarith only [old,(abs_le.mp (accurate i j)).2,(abs_le.mp (accurate i (label i))).1,
        loss,bigger,room,bk,mul_le_mul_of_nonneg_right nr η0,η0,mul_nonneg (sq_nonneg (k:ℝ)) η0]

end
end Cake.SingleLog.Preparation
