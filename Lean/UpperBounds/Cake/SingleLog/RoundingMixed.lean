import Cake.SingleLog.RoundingFrozen
import Mathlib.Logic.Equiv.Fintype

/-! The expensive outer division, expressed as one full permutation of the
original buyers and labels. In particular the rematching among the positives
never moves or discards the labels of the terminal null group. -/
namespace Cake.SingleLog.Preparation
open NearCubic NearCubic.Physical NearCubic.Rounding Finset
open Cake.SingleLog.Mint Cake.SingleLog.Balanced Cake.SingleLog.PhysicalSplit
noncomputable section

variable {n k a : ℕ} {B : Type*} [DecidableEq B]
variable {name : Fin n ↪ Fin k} {old : Fin k → B} {G : Fin k → Fin k → Prop}
variable {D : Fin a → Cell n} {fixed : Fin k → Fin k → ℝ} {S β γ : ℝ}

def Ready.labels (R : Ready name old G D fixed S β γ) : Fin n ↪ Fin k :=
  name.trans R.matching.toEmbedding

def Ready.finalMatch (R : Ready name old G D fixed S β γ) (M : Equiv.Perm (Fin n)) :
    Equiv.Perm (Fin k) := (M.viaFintypeEmbedding name).trans R.matching

theorem Ready.final_pos (R : Ready name old G D fixed S β γ) (M : Equiv.Perm (Fin n)) (i : Fin n) :
    R.finalMatch M (name i) = R.labels (M i) := by
  simp [Ready.finalMatch,Ready.labels]

theorem Ready.final_null (R : Ready name old G D fixed S β γ) (M : Equiv.Perm (Fin n)) (i : Fin k)
    (h : i ∉ positives name) : R.finalMatch M i = i := by
  have no : i ∉ Set.range name := fun ⟨l,eq⟩ => h (mem_image.mpr ⟨l,mem_univ _,eq⟩)
  simp [Ready.finalMatch,M.viaFintypeEmbedding_apply_notMem_range name no,R.frozen i h]

theorem Ready.positive_labels (R : Ready name old G D fixed S β γ) (j : Fin k) :
    (∃ i, R.labels i = j) ↔ j ∈ positives name := by
  constructor
  · rintro ⟨i,rfl⟩
    have pos : name i ∈ positives name := mem_image_of_mem _ (mem_univ _)
    exact ((pos_code name old pos).mp (R.stays (name i)).symm).1
  · intro pos
    let owner := R.matching.symm j
    have own : R.matching owner = j := R.matching.apply_symm_apply j
    have inPos : owner ∈ positives name := by
      by_contra no
      exact no (own.symm.trans (R.frozen owner no) ▸ pos)
    obtain ⟨l,_,eq⟩ := mem_image.mp inPos
    exact ⟨l,(congrArg R.matching eq).trans own⟩

theorem Ready.isolated (R : Ready name old G D fixed S β γ) (i : Fin n) (j : Fin k)
    (missing : ∀ l, R.labels l ≠ j) : groupCode name old (R.labels i) ≠ groupCode name old j := by
  intro same
  have known := (R.positive_labels _).mpr ((pos_code name old
    ((R.positive_labels _).mp ⟨i,rfl⟩)).mp same).1
  obtain ⟨l,hl⟩ := known; exact missing l hl

theorem local_total (D : Fin a → Cell k) (C : Stock k) (i : Fin (positiveSet D).card) :
    total i (C.map (localCell (rowName D) (rowUnits D))) = total (rowName D i) C/(rowUnits D).amount i := by
  induction C with
  | nil => simp [total]
  | cons z zs ih => simpa [total,localCell,add_div] using congrArg (z.mass (rowName D i)/(rowUnits D).amount i + ·) ih

def localStock (D : Fin a → Cell k) (f : Fin k → Stock k) (j : Fin k) :=
  (f j).map (localCell (rowName D) (rowUnits D))

def fixedTable (f : Fin k → Stock k) (i j : Fin k) := total i (f j)

theorem localStock_value (D : Fin a → Cell k) (f : Fin k → Stock k) (i : Fin (positiveSet D).card) (j : Fin k) :
    total i (localStock D f j) = normalizedFixed D (fixedTable f) (rowName D i) j := by
  rw [normalizedFixed_pos]; exact local_total D _ i

section Return
variable (D : Fin a → Cell k) [NeZero (positiveSet D).card] (old : Fin k → B)
variable (G : Fin k → Fin k → Prop) (f : Fin k → Stock k) {P : ℕ}

theorem paidOnBank
    (R : Ready (rowName D) old G (localBank D) (normalizedFixed D (fixedTable f)) S β γ)
    (Bgt : FamilyBudget (positiveSet D).card a k (occupied (rowName D) old).card)
    (baseEq : Bgt.base = R.base) (bankEq : Bgt.bank = γ)
    {C : Finset (Fin (positiveSet D).card)} {sig : Signature (positiveSet D).card} {η scale τ : ℝ}
    (p : PaidPlacement (localStock D f) R.labels (fun i j => G (rowName D i) (R.labels j))
      (fun i => groupCode (rowName D) old (R.labels i)) η scale Bgt.auxiliary τ)
    (v : Fin k → Valuation) (sound : ∀ z, Sound v [D z])
    (fact : PaidFacts ((rowUnits D).local (rowName D) v) Bgt (localBank D) C sig p)
    (prec : Precision (k:ℝ) scale Bgt.bank) (ηeq : η=scale^10*Bgt.bank) :
    let M := R.finalMatch p.placed.baseMatch
    let grants := globalGrants p.menu p.grants R.labels p.placed.baseMatch p.placed.extraMatch
    let bank := fun b => p.pieces (groupColor b)
    (∀ i, G i (M i)) ∧ (∀ i, i ∉ positiveSet D → M i = i) ∧
    (∀ j, Sound v (inOriginal D (grants j))) ∧ (∀ b, Sound v (inOriginal D (bank b))) ∧
    (∀ x, (∑ j, (atPoint x).cells (inOriginal D (grants j))) +
      (∑ b, (atPoint x).cells (inOriginal D (bank b))) = ∑ z, (atPoint x).cells [D z]) ∧
    OriginalDivision D (fixedTable f) G M (groupCode (rowName D) old)
      (fun j => inOriginal D (grants j)) (fun b => inOriginal D (bank b)) τ := by
  intro M grants bank
  let name := rowName D
  let u := rowUnits D
  let home := groupCode name old
  let t := (occupied name old).card
  let w := u.local name v
  have nf (i : Fin k) (hi : i ∉ positives name) : M i = i := R.final_null _ _ hi
  have localFix (i j) : total i (localStock D f j) = normalizedFixed D (fixedTable f) (name i) j :=
    localStock_value D f i j
  have size : (positiveSet D).card ≤ k := by simpa using (positiveSet D).card_le_univ
  have internal (i j) (edge : G (name i) j) (same : home (R.labels i)=home j) := R.favorite i j edge same
  have cross (i j) (edge : G (name i) j) (diff : home (R.labels i)≠home j) := R.margin i j edge diff
  have applied (i) : R.labels i = R.matching (rowName D i) := rfl
  have ok := paid_protected w Bgt (localBank D) (localStock D f) R.labels (fun i => G (name i)) home p fact
    prec ηeq size R.isolated (fun i => R.openMatch (name i))
    (by intro i j eg same; simpa only [value,localFix,baseEq,name,applied] using internal i j eg same)
    (by intro i j eg diff; simpa only [value,localFix,baseEq,bankEq,name,applied] using cross i j eg diff)
  have aligned : FirstDivision.Protected (fun i => normalizedFixed D (fixedTable f) (name i))
      (fun i => M (name i)) home (fun i => G (name i)) grants bank τ := by
    have ext : (fun i j => total i (localStock D f j)) =
        (fun i => normalizedFixed D (fixedTable f) (name i)) := funext fun i => funext (localFix i)
    have matchEq : (fun i => M (name i)) = fun i => R.labels (p.placed.baseMatch i) :=
      funext (R.final_pos _)
    rw [←ext,matchEq]; exact ok
  obtain ⟨cover,gs,bs⟩ := paid_cover w Bgt (localBank D) p fact
  have sameCover (x : ℝ) : (∑ j, (atPoint x).cells (grants j)) +
      (∑ b, (atPoint x).cells (bank b)) = ∑ z, (atPoint x).cells [D z] := by
    have eq (z) : (atPoint x).cells [localBank D z] = (atPoint x).cells [D z] := rfl
    simpa only [eq,grants,bank] using cover x
  let pieces : Fin (k+t) → Stock (positiveSet D).card := Fin.addCases grants bank
  have tiles (x : ℝ) : (∑ j, (atPoint x).cells (pieces j)) = ∑ z, (atPoint x).cells [D z] := by
    rw [Fin.sum_univ_add]; simpa only [pieces,Fin.addCases_left,Fin.addCases_right] using sameCover x
  have obs : ∀ j, Sound w (pieces j) := Fin.addCases (fun j => by simpa [pieces] using gs j)
    (fun b => by simpa [pieces] using bs b)
  have all := restore_sound D v sound pieces tiles obs
  have nullFav (i) (hi : i ∉ positives name) (j) (edge : G i j) : fixedTable f i j ≤ fixedTable f i (M i) := by
    have h := R.nullFavorite i hi j edge
    rw [nf i hi,R.frozen i hi] at *
    simpa only [normalizedFixed_null D (fixedTable f) hi] using h
  refine ⟨?_,fun i hi => nf i (by simpa only [name,names_exact] using hi),?_,?_,?_,
    physical_comparisons D (fixedTable f) G M home grants bank τ nullFav aligned⟩
  · intro i; by_cases hi : i∈positives name
    · obtain ⟨l,_,rfl⟩ := mem_image.mp hi
      change G (name l) (R.finalMatch _ (name l)); rw [R.final_pos]
      exact p.placed.openMatch l
    · rw [nf i hi]; simpa only [R.frozen i hi] using R.openMatch i
  · intro j; simpa only [inOriginal,pieces,Fin.addCases_left] using all (Fin.castAdd t j)
  · intro b; simpa only [inOriginal,pieces,Fin.addCases_right] using all (Fin.natAdd k b)
  · intro x; simpa only [inOriginal,restored_content] using sameCover x

end Return
end
end Cake.SingleLog.Preparation
