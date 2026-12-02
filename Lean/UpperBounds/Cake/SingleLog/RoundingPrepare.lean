import Cake.SingleLog.FirstDivision
import Cake.NearCubic.GroupEncoding

/-! Section 2. Prepare the fractional rates on the original labels, retaining the
names of positive buyers, and collect exactly the occupied groups after freezing
all null buyers. All prices, rates and choices use only the input tables. -/
namespace Cake.SingleLog.Preparation
open NearCubic NearCubic.Physical NearCubic.Rounding Finset
noncomputable section

variable {n k a : ℕ} {B : Type*} [DecidableEq B]

def pooledKey (name : Fin n ↪ Fin k) (old : Fin k → B) (j : Fin k) : Option B :=
  if j ∈ positives name then some (old j) else none

def occupied (name : Fin n ↪ Fin k) (old : Fin k → B) : Finset (Option B) :=
  univ.image (pooledKey name old)

def groupEquiv (name : Fin n ↪ Fin k) (old : Fin k → B) :
    ↥(occupied name old) ≃ Fin (occupied name old).card :=
  Fintype.equivFinOfCardEq (by simp)

def groupCode (name : Fin n ↪ Fin k) (old : Fin k → B) (j : Fin k) : Fin (occupied name old).card :=
  groupEquiv name old ⟨pooledKey name old j, mem_image_of_mem _ (mem_univ j)⟩

theorem code_eq (name : Fin n ↪ Fin k) (old : Fin k → B) (i j : Fin k) :
    groupCode name old i = groupCode name old j ↔ pooledKey name old i = pooledKey name old j := by
  simp only [groupCode,Equiv.apply_eq_iff_eq,Subtype.mk.injEq]

theorem occupied_le (name : Fin n ↪ Fin k) (old : Fin k → B) : (occupied name old).card ≤ k :=
  (Finset.card_image_le).trans_eq (by simp)

theorem every_group_used (name : Fin n ↪ Fin k) (old : Fin k → B) :
    Function.Surjective (groupCode name old) := by
  intro b
  let v := (groupEquiv name old).symm b
  obtain ⟨j,_,eq⟩ := Finset.mem_image.mp v.property
  refine ⟨j,?_⟩
  rw [groupCode, ←(groupEquiv name old).apply_symm_apply b]
  exact congrArg _ (Subtype.ext eq)

theorem pos_code (name : Fin n ↪ Fin k) (old : Fin k → B) {j l : Fin k} (hj : j ∈ positives name) :
    groupCode name old j = groupCode name old l ↔ l ∈ positives name ∧ old j = old l := by
  rw [code_eq]; by_cases h : l ∈ positives name <;> simp [pooledKey,h,hj]

theorem null_code (name : Fin n ↪ Fin k) (old : Fin k → B) {j l : Fin k}
    (hj : j ∉ positives name) (hl : l ∉ positives name) :
    groupCode name old j = groupCode name old l := by
  rw [code_eq]; simp [pooledKey,hj,hl]

def tolerance (k : ℕ) : ℝ := 1/(1000*(k:ℝ))^12

def value (D : Fin a → Cell n) (rate : Fin a → Fin k → ℝ) (fixed : Fin n → Fin k → ℝ)
    (i : Fin n) (j : Fin k) : ℝ := fixed i j + ∑ z, rate z j * (D z).mass i

/-- The common grant and the group-bank deposits fit at the manuscript scale.
The middle estimate also covers open edges to a former group member who is null. -/
theorem group_scale {k t P : ℕ} (hk : 0 < k) (ht : t ≤ k) (large : 1000*k ≤ P)
    {β : ℝ} (hb : 0 < β) :
    let γ := β/(P:ℝ)^3
    0 < γ ∧ 20*γ ≤ (β/(8*(k:ℝ)))/2 ∧ 20*γ ≤ β ∧ (t:ℝ)*γ ≤ β/4 := by
  intro γ
  have k1 : 1 ≤ (k:ℝ) := by exact_mod_cast hk
  have pp : 0 < (P:ℝ) := by exact_mod_cast (show 0 < P by omega)
  have p1 : 1 ≤ (P:ℝ) := by exact_mod_cast (show 1 ≤ P by omega)
  have size : 1000*(k:ℝ) ≤ P := by exact_mod_cast large
  have cub : (P:ℝ) ≤ (P:ℝ)^3 := by simpa using pow_le_pow_right₀ p1 (show 1 ≤ 3 by decide)
  have tk : (t:ℝ) ≤ k := by exact_mod_cast ht
  have kp : 0 < (k:ℝ) := by linarith
  have eq : γ*(P:ℝ)^3 = β := by dsimp [γ]; field_simp
  have γp : 0 < γ := by dsimp [γ]; positivity
  have growth := mul_le_mul_of_nonneg_left (size.trans cub) γp.le
  refine ⟨γp,?_,?_,?_⟩
  · rw [le_div_iff₀ (by norm_num : (0:ℝ)<2),le_div_iff₀ (by positivity)]
    nlinarith only [growth,eq,mul_pos γp kp]
  · nlinarith only [growth,eq,mul_le_mul_of_nonneg_left k1 γp.le,γp]
  · nlinarith only [growth,eq,mul_le_mul_of_nonneg_left tk γp.le,mul_pos γp kp]

/-- All output rates are still attached to the same physical labels. `matching` gives
their new holders' choices; `fixed` never needs to be rearranged. -/
structure Ready (name : Fin n ↪ Fin k) (old : Fin k → B) (G : Fin k → Fin k → Prop)
    (D : Fin a → Cell n) (fixed : Fin k → Fin k → ℝ) (S β γ : ℝ) where
  matching : Equiv.Perm (Fin k)
  base : Fin a → Fin k → ℝ
  unspent : ℝ
  openMatch : ∀ i, G i (matching i)
  stays : ∀ i, groupCode name old (matching i) = groupCode name old i
  frozen : ∀ i, i ∉ positives name → matching i = i
  nullFavorite : ∀ i, i ∉ positives name → ∀ j, G i j → fixed i j ≤ fixed i (matching i)
  remaining : ∀ z, ∑ j, base z j = 1 - unspent
  base0 : ∀ z j, 0 ≤ base z j
  reserve : S - β/4 ≤ unspent
  fits : (occupied name old).card * γ ≤ unspent
  favorite : ∀ i j, G (name i) j →
    groupCode name old (matching (name i)) = groupCode name old j →
    value D base (fun i => fixed (name i)) i j ≤
      value D base (fun i => fixed (name i)) i (matching (name i))
  margin : ∀ i j, G (name i) j →
    groupCode name old (matching (name i)) ≠ groupCode name old j →
    value D base (fun i => fixed (name i)) i j + 20*γ ≤
      value D base (fun i => fixed (name i)) i (matching (name i))

theorem prepare [NeZero k] (name : Fin n ↪ Fin k) (old : Fin k → B) (G : Fin k → Fin k → Prop)
    (D : Fin a → Cell n) (fixed : Fin k → Fin k → ℝ) (rate : Fin a → Fin k → ℝ)
    (S β : ℝ) (P : ℕ) (large : 1000*k ≤ P) (hb : 0 < β) (left : β ≤ S)
    (normalized : ∀ i, (∑ z, (D z).mass i) = 1) (rate0 : ∀ z j, 0 ≤ rate z j)
    (rates : ∀ z, ∑ j, rate z j = 1-S) (openId : ∀ i, G i i)
    (near : ∀ i j, G (name i) j → old (name i) = old j →
      value D rate (fun i => fixed (name i)) i j ≤
        value D rate (fun i => fixed (name i)) i (name i) + tolerance k*β)
    (apart : ∀ i j, G (name i) j → old (name i) ≠ old j →
      value D rate (fun i => fixed (name i)) i j + 4*β ≤
        value D rate (fun i => fixed (name i)) i (name i))
    (nullFav : ∀ i, i ∉ positives name → ∀ j, G i j → fixed i j ≤ fixed i i) :
    Nonempty (Ready name old G D fixed S β (β/(P:ℝ)^3)) := by
  classical
  let pos := positives name
  let α := β/(8*(k:ℝ))
  let τ := tolerance k
  let V := value D rate (fun i => fixed (name i))
  let T := fun i j => liftRow name (fun l => V l j) i
  have k1 : 1 ≤ (k:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne k)
  have τ0 : 0 ≤ τ := by dsimp [τ,tolerance]; positivity
  have α0 : 0 ≤ α := by dsimp [α]; positivity
  have consts := GroupPlan.preparation_constants k1 τ0 hb.le (GroupPlan.manuscript_tolerance k1)
  have yes (i : Fin n) : name i ∈ pos := mem_image_of_mem _ (mem_univ _)
  have Vname (i : Fin n) (j : Fin k) : T (name i) j = V i j := liftRow_name ..
  have liftNear : ∀ i ∈ pos, ∀ j, G i j → old i = old j → T i j ≤ T i i + τ*β := by
    intro i hi; obtain ⟨l,_,rfl⟩ := mem_image.mp hi
    intro j edge same; simpa only [Vname] using near l j edge same
  have liftApart : ∀ i ∈ pos, ∀ j, G i j → old i ≠ old j → T i j + 4*β ≤ T i i := by
    intro i hi; obtain ⟨l,_,rfl⟩ := mem_image.mp hi
    intro j edge diff; simpa only [Vname] using apart l j edge diff
  obtain ⟨m⟩ := GroupPlan.prepare pos old G T openId (mul_nonneg τ0 hb.le) α0 liftNear liftApart
    (by simpa only [Fintype.card_fin] using consts.1)
    (by simpa only [Fintype.card_fin] using consts.2.1)
    (by simpa only [Fintype.card_fin] using consts.2.2)
  let fee := GroupPlan.added pos m.price α
  let base := fun z j => rate z j + fee j
  let rem := S - ∑ j, fee j
  have fee0 (j) : 0 ≤ fee j := by
    dsimp [fee,GroupPlan.added]; split <;> first | exact add_nonneg (m.price0 _) α0 | rfl
  have paid : (∑ j, fee j) ≤ β/4 := m.bill
  have scales := group_scale (Nat.pos_of_ne_zero (NeZero.ne k)) (occupied_le name old) large hb
  have tag (i : Fin k) : groupCode name old (m.matching i) = groupCode name old i := by
    apply (code_eq ..).mpr
    simp only [pooledKey,←show pos = positives name from rfl,m.posMatch,m.groupMatch]
  have eq (i j) : value D base (fun i => fixed (name i)) i j = T (name i) j + fee j := by
    rw [Vname]; simp only [value,V,base,add_mul,Finset.sum_add_distrib,←Finset.mul_sum,normalized,mul_one]
    ring
  refine ⟨⟨m.matching,base,rem,m.openMatch,tag,m.frozen,?_,?_,?_,?_,?_,?_,?_⟩⟩
  · intro i ni j edge; rw [m.frozen i ni]; exact nullFav i ni j edge
  · intro z; simp [base,Finset.sum_add_distrib,rates,rem]; ring
  · exact fun z j => add_nonneg (rate0 z j) (fee0 j)
  · dsimp only [rem]; linarith
  · dsimp only [rem]; linarith [scales.2.2.2]
  · intro i j edge same
    rw [tag] at same
    obtain ⟨hj,oldEq⟩ := (pos_code name old (yes i)).mp same
    rw [eq,eq]; exact m.internal _ (yes i) j hj edge oldEq
  · intro i j edge diff
    rw [tag] at diff
    rw [eq,eq]
    by_cases same : old (name i) = old j
    · have null : j ∉ pos := fun hj => diff ((pos_code name old (yes i)).mpr ⟨hj,same⟩)
      have q := m.frozenGap _ (yes i) j null edge same
      exact le_trans (add_le_add le_rfl scales.2.1) q
    · have q := m.cross _ (yes i) j edge same
      exact le_trans (add_le_add le_rfl scales.2.2.1) q

end
end Cake.SingleLog.Preparation
