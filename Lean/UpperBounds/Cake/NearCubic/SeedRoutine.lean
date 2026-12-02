import Cake.NearCubic.FlattenSeed
import Cake.NearCubic.StagePrecheck

/-! Specialization to a positive recursive market. The stage's seed is described
on physical chart lists and its old fixed entries are in the parent's bank units.
The dialogue issues ordinary physical queries and preserves their branch length. -/
namespace Cake.NearCubic.Stage
noncomputable section
open Classical Finset Physical GroupPlan Rounding
open scoped BigOperators
variable {C B : Type*} [Fintype C] {n : ℕ} [NeZero n]
variable {G : Fin n → Fin n → Prop} {fixed : Fin n → Fin n → ℝ} {β : ℝ}

def localParts (u : Units (Fin n)) (part : C → List (Cell n)) : C → List (Cell n) :=
  fun c => (part c).map (inRowUnits u)

abbrev ChartSeed (B : Type*) (G : Fin n → Fin n → Prop) (fixed : Fin n → Fin n → ℝ)
    (u : Units (Fin n)) (part : C → List (Cell n)) (β : ℝ) :=
  Seed B G fixed (fun i c => total i (part c) / u.amount i) (tolerance n) β

def ChartSeed.asLocal (u : Units (Fin n)) (part : C → List (Cell n))
    (seed : ChartSeed B G fixed u part β) :
    Seed B G fixed (fun i c => total i (localParts u part c)) (tolerance n) β where
  group := seed.group
  separates := seed.separates
  rate := seed.rate
  rate0 := seed.rate0
  total := seed.total
  internal i j o h := by simpa only [localParts,inRowUnits_total] using seed.internal i j o h
  apart i j o h := by simpa only [localParts,inRowUnits_total] using seed.apart i j o h

def ChartSeed.prepareAtoms (u : Units (Fin n)) (part : C → List (Cell n))
    (seed : ChartSeed B G fixed u part β) (opened : ∀ i,G i i) (hβ : 0<β) :
    let hp := localParts u part
    let flat := (seed.asLocal u part).onAtoms hp
    GroupPlan.Prepared (positives (positiveNames n)) flat.group G (expected fixed flat.rate
      (liftRow (positiveNames n) (fun i a => (chartAtom hp a).mass i)))
      (tolerance n*β) β (β/(8*(n:ℝ))) := by
  intro hp flat
  rw [lift_all]
  have n1 : 1≤(n:ℝ) := by exact_mod_cast NeZero.pos n
  have τ0 : 0≤tolerance n := by unfold tolerance; positivity
  obtain ⟨bill,nul,cross⟩ := preparation_constants n1 τ0 hβ.le (manuscript_tolerance n1)
  exact Classical.choice (prepare _ flat.group G _ opened (mul_nonneg τ0 hβ.le)
    (div_nonneg hβ.le (by positivity)) (fun i _ j => flat.internal i j)
    (fun i _ j => flat.apart i j) (by simpa only [Fintype.card_fin] using bill)
    (by simpa only [Fintype.card_fin] using nul) (by simpa only [Fintype.card_fin] using cross))

/-- The empty-domain return is only for inconsistent supplied ledgers.
Under a normalized positive bank the real branch always calls groupRun. -/
def seedRun (u : Units (Fin n)) (part : C → List (Cell n)) (seed : ChartSeed B G fixed u part β)
    (opened : ∀ i,G i i) (hβ : 0<β) (b : ℕ) : Dialogue (Fin n) (Option (Rounding.Division n (n+n))) :=
  let hp := localParts u part
  let p := seed.prepareAtoms u part opened hβ
  if enough : 0 < stockLength hp then
    letI : NeZero (stockLength hp) := ⟨enough.ne'⟩
    (groupRun (chartAtom hp) (positiveNames n) seed.group G fixed p.matching β b).inUnits id u
  else .ret none

/-- The conclusion is expressed on the normalized geometry. The returned cells
are rescaled by the decoder before entering the recursive markets. -/
theorem seedRun_spec (u : Units (Fin n)) (part : C → List (Cell n)) (seed : ChartSeed B G fixed u part β)
    (opened : ∀ i,G i i) (hβ : 0<β) (b : ℕ) (bpos : 1≤b) (enough : 2*(2*n*(n+n)+1) ≤ 2^b)
    (v : Fin n → Valuation) (sound : ∀ c, Sound v (part c))
    (unit : ∀ i, (∑ c, total i (part c)) = u.amount i)
    (distinct : ∀ x, (∑ c, (atPoint x).cells (part c)) ≤ 1)
    {out q} (got : Dialogue.Completes v (seedRun u part seed opened hβ b) out q) :
    let p := seed.prepareAtoms u part opened hβ
    ∃ z, out=some z ∧
      TestHistory (u.local id v) (gapSize b z.phaseNo) (startingClasses seed.group) z.frozen z.tests ∧
      splitRequest (positiveNames n) (fun i j => G i (p.matching j)) (fun i j => fixed i (p.matching j))
        β b z.phaseNo z.frozen z.tests z.proposed.value ∧
      (∀ j, Sound (u.local id v) (z.pieces j)) ∧
      (∀ i j, |total i (z.pieces j) - z.proposed.value i j| ≤ accuracy b z.phaseNo) ∧
      (∀ x, (∑ j, (atPoint x).cells (z.pieces j)) = ∑ c, (atPoint x).cells (part c)) ∧
      q ≤ 2*phasePrice n (n+n) b (2*n*n)*(bankSlots (positiveNames n) z.frozen).card := by
  intro p
  let hp := localParts u part
  let flat := (seed.asLocal u part).onAtoms hp
  have one (i) : ∑ c, total i (hp c) = 1 := by
    simp only [hp,localParts,inRowUnits_total,←sum_div,unit,div_self (u.positive i).ne']
  have nonempty := stockLength_pos hp one
  letI : NeZero (stockLength hp) := ⟨nonempty.ne'⟩
  have same (x : ℝ) : (∑ a, (atPoint x).cells [chartAtom hp a]) = ∑ c, (atPoint x).cells (part c) := by
    rw [chartAtom_content]; simp [hp,localParts,inRowUnits_content]
  have h := got
  have has : 0 < stockLength (localParts u part) := nonempty
  simp only [seedRun,dif_pos has] at h
  let tree := groupRun (chartAtom hp) (positiveNames n) seed.group G fixed p.matching β b
  have branch : Dialogue.Completes v (tree.inUnits id u) out q := h
  have run := Dialogue.Completes.of_inUnits id u v tree branch
  let prep : GroupPlan.Prepared (positives (positiveNames n)) seed.group G
      (expected fixed flat.rate (liftRow (positiveNames n) (fun i a => (chartAtom hp a).mass i)))
      (tolerance n*β) β (β/(8*(n:ℝ))) := p
  have onParts (c : C) : Sound (u.local id v) (hp c) := inRowUnits_sound u v (part c) (sound c)
  obtain ⟨z,eq,hist,req,live,acc,sheet,bill⟩ := physical_group_division (positiveNames n) seed.group G fixed
    (chartAtom hp) flat.rate (fun _ => β) (u.local id v) b bpos enough
    (chartAtom_sound hp (u.local id v) onParts) (chartAtom_one hp one)
    (fun x => (same x).trans_le (distinct x)) hβ rfl (fun _ => le_rfl) flat.rate0 flat.total prep run
  exact ⟨z,eq,hist,req,live,acc,fun x => (sheet x).trans (same x),bill⟩

end
end Cake.NearCubic.Stage
