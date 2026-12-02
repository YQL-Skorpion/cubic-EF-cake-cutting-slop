import Cake.SingleLog.RoundingRows
import Cake.SingleLog.RoundingSeed

/-! Run the cheap pass as a genuine dialogue on the original mixed profile,
then decode its first successful physical allocation in the units used by
the parent stage. All retained tests keep their original normalized units. -/
namespace Cake.SingleLog.Preparation
open NearCubic NearCubic.Physical NearCubic.Rounding Finset
open Cake.SingleLog.Rounding
noncomputable section

variable {k a c : ℕ} {B : Type*} [DecidableEq B]

def localBank (D : Fin a → Cell k) := fun z => localCell (rowName D) (rowUnits D) (D z)

def inOriginal (D : Fin a → Cell k) (C : List (Cell (positiveSet D).card)) :=
  C.map (restoreCell (rowName D) (rowUnits D))

/-- Statements about *all* named buyers and actual stock in the original
units. The internal shortfall is measured in the buyer's own new bank units. -/
structure OriginalDivision {t : ℕ} (D : Fin a → Cell k) (fixed : Fin k → Fin k → ℝ)
    (G : Fin k → Fin k → Prop) (M : Equiv.Perm (Fin k)) (group : Fin k → Fin t)
    (grant : Fin k → List (Cell k)) (bank : Fin t → List (Cell k)) (τ : ℝ) : Prop where
  positive : ∀ i ∈ positiveSet D, 0 < total i (bank (group (M i)))
  internal : ∀ i j, G i j → group (M i) = group j →
    fixed i j + total i (grant j) ≤ fixed i (M i) + total i (grant (M i)) +
      τ*total i (bank (group (M i)))
  outside : ∀ i j, G i j → group (M i) ≠ group j →
    fixed i j + total i (grant j) + total i (bank (group j)) ≤
      fixed i (M i) + total i (grant (M i))
  null : ∀ i, i ∉ positiveSet D → ∀ j b, total i (grant j) = 0 ∧ total i (bank b) = 0

theorem physical_comparisons {t : ℕ} (D : Fin a → Cell k) (fixed : Fin k → Fin k → ℝ)
    (G : Fin k → Fin k → Prop) (M : Equiv.Perm (Fin k)) (group : Fin k → Fin t)
    (grant : Fin k → List (Cell (positiveSet D).card))
    (bank : Fin t → List (Cell (positiveSet D).card)) (τ : ℝ)
    (nullFav : ∀ i, i ∉ positives (rowName D) → ∀ j, G i j → fixed i j ≤ fixed i (M i))
    (ok : FirstDivision.Protected (fun i => normalizedFixed D fixed (rowName D i))
      (fun i => M (rowName D i)) group (fun i => G (rowName D i)) grant bank τ) :
    OriginalDivision D fixed G M group (fun j => inOriginal D (grant j))
      (fun b => inOriginal D (bank b)) τ := by
  let u := rowUnits D
  let name := rowName D
  have pos (i) : 0 < u.amount i := u.positive i
  have inPos (i) (hi : i ∈ positiveSet D) : ∃ l, name l = i := by
    rw [←names_exact] at hi
    obtain ⟨l,_,eq⟩ := mem_image.mp hi; exact ⟨l,eq⟩
  have null (i) (hi : i ∉ positiveSet D) : i ∉ positives name := by rwa [names_exact]
  have amount (l) (j) : normalizedFixed D fixed (name l) j * u.amount l = fixed (name l) j := by
    rw [normalizedFixed_pos]; exact div_mul_cancel₀ _ (pos l).ne'
  have positive_total (l) (z) : total (name l) (inOriginal D z) = total l z * u.amount l :=
    restored_positive name u z l
  have zero_total (i) (hi : i ∉ positiveSet D) (z) : total i (inOriginal D z) = 0 :=
    restored_null name u z (null i hi)
  refine ⟨?_,?_,?_,?_⟩
  · intro i hi
    obtain ⟨l,rfl⟩ := inPos i hi
    rw [positive_total]
    exact mul_pos (ok.positive l) (pos l)
  · intro i j edge same
    by_cases hi : i ∈ positiveSet D
    · obtain ⟨l,rfl⟩ := inPos i hi
      have norm := (div_le_iff₀ (ok.positive l)).mp (ok.internal l j edge same)
      have raw := mul_le_mul_of_nonneg_right norm (pos l).le
      simp only [positive_total]
      dsimp only [name] at amount raw ⊢
      simp only [sub_mul,add_mul,amount,mul_assoc] at raw
      linarith only [raw]
    · simp only [zero_total i hi,add_zero,mul_zero]
      exact nullFav i (null i hi) j edge
  · intro i j edge diff
    by_cases hi : i ∈ positiveSet D
    · obtain ⟨l,rfl⟩ := inPos i hi
      have norm := ok.cross l j edge diff
      have raw := mul_le_mul_of_nonneg_right norm (pos l).le
      simp only [positive_total]
      dsimp only [name] at amount raw ⊢
      simpa only [add_mul,amount] using raw
    · simp only [zero_total i hi,add_zero]
      exact nullFav i (null i hi) j edge
  · intro i hi j b
    exact ⟨restored_null _ _ _ (null i hi),restored_null _ _ _ (null i hi)⟩

/-- This branch checks one physical allocation regardless of how it was
obtained. Spatial conservation upgrades the null rows to genuine ledger
readings on every component, and all comparisons are restored numerically. -/
theorem restore_success (D : Fin a → Cell k) (v : Fin k → Valuation) (fixed : Fin k → Fin k → ℝ)
    (G : Fin k → Fin k → Prop) (M : Equiv.Perm (Fin k)) {t : ℕ} (group : Fin k → Fin t)
    (pieces : Fin (k+t) → List (Cell (positiveSet D).card)) (τ : ℝ)
    (sound : ∀ z, Sound v [D z])
    (tiles : ∀ x, (∑ j, (atPoint x).cells (pieces j)) = ∑ z, (atPoint x).cells [D z])
    (records : ∀ j, Sound ((rowUnits D).local (rowName D) v) (pieces j))
    (nullFav : ∀ i, i ∉ positives (rowName D) → ∀ j, G i j → fixed i j ≤ fixed i (M i))
    (ok : FirstDivision.Protected (fun i => normalizedFixed D fixed (rowName D i))
      (fun i => M (rowName D i)) group (fun i => G (rowName D i))
      (fun j => pieces (Fin.castAdd t j)) (fun b => pieces (Fin.natAdd k b)) τ) :
    (∀ j, Sound v (inOriginal D (pieces j))) ∧
    (∀ x, (∑ j, (atPoint x).cells (inOriginal D (pieces j))) = ∑ z, (atPoint x).cells [D z]) ∧
    OriginalDivision D fixed G M group (fun j => inOriginal D (pieces (Fin.castAdd t j)))
      (fun b => inOriginal D (pieces (Fin.natAdd k b))) τ := by
  refine ⟨restore_sound D v sound pieces tiles records,?_,physical_comparisons _ _ _ _ _ _ _ _ nullFav ok⟩
  intro x; simpa only [inOriginal,restored_content] using tiles x

/-- The normalized fractional table really is the given physical table divided
by the observed value of the bank, for every surviving positive name. -/
theorem local_value (D : Fin a → Cell k) (fixed : Fin k → Fin k → ℝ)
    (rate : Fin a → Fin k → ℝ) (i : Fin (positiveSet D).card) (j : Fin k) :
    value (localBank D) rate (fun i => normalizedFixed D fixed (rowName D i)) i j =
      value D rate fixed (rowName D i) j / (rowUnits D).amount i := by
  simp only [value,normalizedFixed_pos,localBank,localCell,←mul_div_assoc,
    ←Finset.sum_div,←add_div]

theorem prepareOnBank [NeZero k] (D : Fin a → Cell k) (old : Fin k → B)
    (G : Fin k → Fin k → Prop) (fixed : Fin k → Fin k → ℝ) (rate : Fin a → Fin k → ℝ)
    (S β : ℝ) (P : ℕ) (large : 1000*k ≤ P) (hb : 0 < β) (left : β ≤ S)
    (v : Fin k → Valuation) (sound : ∀ z, Sound v [D z])
    (rate0 : ∀ z j, 0 ≤ rate z j) (rates : ∀ z, ∑ j, rate z j = 1-S) (openId : ∀ i, G i i)
    (near : ∀ i, 0 < rawBank D i → ∀ j, G i j → old i = old j →
      value D rate fixed i j ≤ value D rate fixed i i + (tolerance k*β)*rawBank D i)
    (apart : ∀ i, 0 < rawBank D i → ∀ j, G i j → old i ≠ old j →
      value D rate fixed i j + (4*β)*rawBank D i ≤ value D rate fixed i i)
    (nullFav : ∀ i, rawBank D i = 0 → ∀ j, G i j → fixed i j ≤ fixed i i) :
    Nonempty (Ready (rowName D) old G (localBank D) (normalizedFixed D fixed) S β (β/(P:ℝ)^3)) := by
  apply prepare (rowName D) old G (localBank D) (normalizedFixed D fixed) rate S β P large hb left
    (local_normalized D) rate0 rates openId
  · intro i j edge same
    rw [local_value,local_value]
    have eq := near (rowName D i) ((rowUnits D).positive i) j edge same
    apply (div_le_iff₀ ((rowUnits D).positive i)).mpr
    rw [add_mul,div_mul_cancel₀ _ ((rowUnits D).positive i).ne']; exact eq
  · intro i j edge diff
    rw [local_value,local_value]
    have eq := apart (rowName D i) ((rowUnits D).positive i) j edge diff
    apply (le_div_iff₀ ((rowUnits D).positive i)).mpr
    rw [add_mul,div_mul_cancel₀ _ ((rowUnits D).positive i).ne']; exact eq
  · intro i no j edge
    simp only [normalizedFixed_null D fixed no]
    exact nullFav i (rawBank_null D sound i no) j edge

section PhysicalPass
variable (D : Fin a → Cell k) [NeZero a] [NeZero (positiveSet D).card]
variable (old : Fin k → B) (G : Fin k → Fin k → Prop) (fixed : Fin k → Fin k → ℝ)
variable {P : ℕ} {S β : ℝ}

/-- The original oracle sees the old names and physical units of every chosen
positive buyer. The tree is fixed by the input ledger and prepared rates. -/
def firstOnBank (R : Ready (rowName D) old G (localBank D) (normalizedFixed D fixed) S β (β/(P:ℝ)^3))
    (hk : 0 < k) (γpos : 0 < β/(P:ℝ)^3) (w E : ℕ) :=
  (R.first hk γpos w E).inUnits (rowName D) (rowUnits D)

theorem firstOnBank_checked
    (R : Ready (rowName D) old G (localBank D) (normalizedFixed D fixed) S β (β/(P:ℝ)^3))
    (v : Fin k → Valuation) (sound : ∀ z, Sound v [D z])
    (hk : 0 < k) (ample : 1000*k ≤ P) (hb : 0 < β) (w E : ℕ) (degree : 8 ≤ E)
    (rounds : 150*E ≤ P) (budget : w ≤ P) (beta : stageScale P E^30 ≤ β) :
    let name := rowName D
    let u := rowUnits D
    let n := (positiveSet D).card
    let t := (occupied name old).card
    let sig := startingClasses fun i => old (name i)
    let gap := stageScale P E * coarseAccuracy P E β / (2*n)
    let γpos := (group_scale hk (occupied_le name old) ample hb).1
    Dialogue.Checked v (fun
      | .overflow e tests => TestHistory (u.local name v) gap sig e tests ∧
          w < (classes e).card ∧ ValidLogs (localBank D) tests
      | .allocated pieces e tests => TestHistory (u.local name v) gap sig e tests ∧
          ValidLogs (localBank D) tests ∧ (∀ j, Sound v (inOriginal D (pieces j))) ∧
          (∀ x, (∑ j, (atPoint x).cells (inOriginal D (pieces j))) = ∑ z, (atPoint x).cells [D z]) ∧
          OriginalDivision D fixed G R.matching (groupCode name old)
            (fun j => inOriginal D (pieces (Fin.castAdd t j)))
            (fun b => inOriginal D (pieces (Fin.natAdd k b))) (tolerance k))
      (roundNumber P E * roundCost n (k+t) w 0) (firstOnBank D old G fixed R hk γpos w E) := by
  intro name u n t sig gap γpos
  have run := R.first_checked (u.local name v) hk ample hb w E degree rounds budget beta
    (fun z => local_sound name u v (sound z)) (local_normalized D)
  apply (run.inUnits name u v).post
  intro result h
  cases result with
  | overflow e tests => exact h
  | allocated pieces e tests =>
    obtain ⟨hist,logs,cover,localSound,ok⟩ := h
    have frozen (i) (hi : i ∉ positives name) (j) (edge : G i j) : fixed i j ≤ fixed i (R.matching i) := by
      have fav := R.nullFavorite i hi j edge
      simpa only [normalizedFixed_null D fixed hi] using fav
    exact ⟨hist,logs,restore_success D v fixed G R.matching (groupCode name old) pieces
      (tolerance k) sound cover localSound frozen ok⟩

end PhysicalPass
end
end Cake.SingleLog.Preparation
