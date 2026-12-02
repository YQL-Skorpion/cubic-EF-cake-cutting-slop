import Cake.SingleLog.RoundingMixedExecution
import Cake.NearCubic.SeedRoutine

/-! An ordinary-stage seed from the predecessor can drive the single-logarithm
physical protocol directly. Disconnected charts are flattened using recorded
component values, rates stay on their original chart, and old fixed labels
are accessed through their actual incumbent matching. -/
namespace Cake.SingleLog.Preparation
open NearCubic NearCubic.Physical NearCubic.Rounding Finset
noncomputable section

variable {k b : ℕ} {C B : Type*} [Fintype C] [DecidableEq B]

structure ChartInput (k b : ℕ) (C B : Type*) [Fintype C] [DecidableEq B] where
  part : C → Stock k
  units : Units (Fin k)
  measured : ∀ i, (∑ c, total i (part c)) = units.amount i
  stock : Fin k → Stock k
  graph : Fin k → Fin k → Prop
  incumbent : Equiv.Perm (Fin k)
  openMatch : ∀ i, graph i (incumbent i)
  margin : ℝ
  ordinary : ((1000*(k:ℝ))^b)⁻¹ ≤ margin
  seed : Stage.ChartSeed B (fun i j => graph i (incumbent j))
    (fun i j => total i (stock (incumbent j))/units.amount i) units part margin

namespace ChartInput
variable (x : ChartInput k b C B) [NeZero k]

abbrev bank := Stage.chartAtom x.part
abbrev name := rowName x.bank
abbrev fixed := fun j => x.stock (x.incumbent j)
abbrev edge := fun i j => x.graph i (x.incumbent j)
abbrev rate := fun z j => x.seed.rate j (Stage.addressOf x.part z).1
abbrev home := x.seed.group

omit [NeZero k] in
theorem raw_units (i : Fin k) : rawBank x.bank i = x.units.amount i := by
  have sums := Stage.chartAtom_value x.part i (fun _ => 1)
  simpa only [rawBank,bank,mul_one,x.measured i] using sums

omit [NeZero k] in
theorem all_names : positiveSet x.bank = univ := by
  ext i; simp [positiveSet,x.raw_units,x.units.positive]

theorem atoms_pos : 0 < Stage.stockLength x.part := by
  by_contra! wrong
  have e : Stage.stockLength x.part = 0 := by omega
  letI : IsEmpty (Fin (Stage.stockLength x.part)) := e ▸ inferInstanceAs (IsEmpty (Fin 0))
  have zero : rawBank x.bank 0 = 0 := by simp [rawBank]
  linarith [x.raw_units 0,x.units.positive 0]

theorem names_pos : 0 < (positiveSet x.bank).card := by
  rw [x.all_names]; simpa using NeZero.pos k

theorem margin_pos : 0 < x.margin := by
  have kp : 0 < (k:ℝ) := by exact_mod_cast (NeZero.pos k)
  exact lt_of_lt_of_le (by positivity) x.ordinary

theorem margin_le_one : x.margin ≤ 1 := by
  have cNonempty : Nonempty C := by
    by_contra! h
    letI : IsEmpty C := h
    have eq := x.measured 0
    simp at eq
    linarith [x.units.positive 0]
  obtain ⟨c⟩ := cNonempty
  have h := x.seed.total c
  linarith [sum_nonneg (s:=univ) (f:=fun j => x.seed.rate j c) (fun j _ => x.seed.rate0 j c)]

omit [NeZero k] in
/-- Expanding the rates to individual physical intervals and then normalizing
gives precisely the expected value appearing in the predecessor's seed. -/
theorem legacy_value (i : Fin (positiveSet x.bank).card) (j : Fin k) :
    value (localBank x.bank) x.rate (fun l => normalizedFixed x.bank (fixedTable x.fixed) (x.name l)) i j =
    GroupPlan.expected (fun l j => total l (x.stock (x.incumbent j))/x.units.amount l)
      x.seed.rate (fun l c => total l (x.part c)/x.units.amount l) (x.name i) j := by
  rw [local_value]
  change (total (x.name i) (x.stock (x.incumbent j)) +
      ∑ z, x.seed.rate j (Stage.addressOf x.part z).1 * (x.bank z).mass (x.name i)) /
      rawBank x.bank (x.name i) = _
  rw [x.raw_units,add_div]
  unfold GroupPlan.expected
  congr 1
  have sums := Stage.chartAtom_value x.part (x.name i) (x.seed.rate j)
  have eq : (∑ z, x.seed.rate j (Stage.addressOf x.part z).1 * (x.bank z).mass (x.name i)) =
      ∑ c, total (x.name i) (x.part c)*x.seed.rate j c := by
    conv_lhs => arg 2; intro; rw [mul_comm]
    exact sums
  rw [eq,Finset.sum_div]
  apply Finset.sum_congr rfl; intro z _; ring

def call : MixedCall k (Stage.stockLength x.part) b B := by
  have active := NeZero.pos k
  let P := Schedule.populationScale b k
  have large := (Schedule.bounds b k active).2.2.1
  have pure := prepare x.name x.home x.edge (localBank x.bank) (normalizedFixed x.bank (fixedTable x.fixed))
    x.rate x.margin x.margin P large x.margin_pos le_rfl (local_normalized x.bank)
    (fun z j => x.seed.rate0 j _) (fun z => eq_sub_of_add_eq (x.seed.total (Stage.addressOf x.part z).1))
    x.openMatch
    (fun i j edge same => by rw [x.legacy_value,x.legacy_value]; exact x.seed.internal _ _ edge same)
    (fun i j edge diff => by rw [x.legacy_value,x.legacy_value]; exact x.seed.apart _ _ edge diff)
    (fun i no => by simp only [name,names_exact,x.all_names,mem_univ,not_true_eq_false] at no)
  exact ⟨x.bank,x.fixed,x.home,x.edge,x.margin,x.margin,active,x.margin_pos,le_rfl,
    Or.inl (Schedule.ordinary active x.ordinary).1,Classical.choice pure⟩

omit [NeZero k] in
theorem separated : ∃ i j, groupCode x.name x.home i ≠ groupCode x.name x.home j := by
  obtain ⟨i,j,ne⟩ := x.seed.separates
  have pos (l : Fin k) : l ∈ positives x.name := by simp [name,names_exact,x.all_names]
  exact ⟨i,j,fun eq => ne ((pos_code x.name x.home (pos i)).mp eq).2⟩

/-- This dispatch supplies both sizes from the chart and seed, using only the
old readings and arithmetic. The expensive branch retains its prescribed child. -/
def run : Dialogue (Fin k) (Option x.call.Output) := by
  letI : NeZero (Stage.stockLength x.part) := ⟨x.atoms_pos.ne'⟩
  letI : NeZero (positiveSet x.call.bank).card := ⟨x.names_pos.ne'⟩
  exact x.call.run

theorem run_spec (v : Fin k → Valuation) (partSound : ∀ c, Sound v (x.part c))
    (fixedSound : ∀ j, Sound v (x.stock j))
    (distinct : ∀ p, (∑ c, (atPoint p).cells (x.part c)) ≤ 1)
    {out q} (path : Dialogue.Completes v x.run out q) :
    letI : NeZero (Stage.stockLength x.part) := ⟨x.atoms_pos.ne'⟩
    letI : NeZero (positiveSet x.call.bank).card := ⟨x.names_pos.ne'⟩
    ∃ r : x.call.Raw, out=some (x.call.decode r) ∧ x.call.Correct v (x.call.decode r) ∧ x.call.Bill v q r := by
  letI : NeZero (Stage.stockLength x.part) := ⟨x.atoms_pos.ne'⟩
  letI : NeZero (positiveSet x.call.bank).card := ⟨x.names_pos.ne'⟩
  exact x.call.run_spec v x.margin_le_one (Schedule.ordinary (NeZero.pos k) x.ordinary).2
    x.separated (Stage.chartAtom_sound _ _ partSound) (fun j => fixedSound _) (fun p =>
      (Stage.chartAtom_content (atPoint p) x.part).trans_le (distinct p)) path

/-- Turn holder-indexed output back into the original label IDs. This is a
permutation of names alone; all stock remains physically attached to its label. -/
def oldMatching (z : x.call.Output) := z.matching.trans x.incumbent
def oldGrant (z : x.call.Output) (j : Fin k) := z.grant (x.incumbent.symm j)
def oldGroup (j : Fin k) := groupCode x.name x.home (x.incumbent.symm j)

theorem original_labels (v : Fin k → Valuation) (z : x.call.Output) (proof : x.call.Correct v z) :
    (∀ i, x.graph i (x.oldMatching z i)) ∧ (∀ j, Sound v (x.oldGrant z j)) ∧
    (∀ p, (∑ j, (atPoint p).cells (x.oldGrant z j)) + (∑ g, (atPoint p).cells (z.bank g)) =
      ∑ c, (atPoint p).cells (x.part c)) ∧
    OriginalDivision x.bank (fixedTable x.stock) x.graph (x.oldMatching z) x.oldGroup (x.oldGrant z)
      z.bank (tolerance k) := by
  have cmp := proof.comparisons
  have fm (i) : x.oldMatching z i = x.incumbent (z.matching i) := rfl
  have unwind (j) : x.incumbent (x.incumbent.symm j) = j := x.incumbent.apply_symm_apply j
  have wind (j) : x.incumbent.symm (x.incumbent j) = j := x.incumbent.symm_apply_apply j
  have fv (i j) : fixedTable x.call.fixed i j = fixedTable x.stock i (x.incumbent j) := rfl
  have byName (i j) : x.call.graph i j = x.graph i (x.incumbent j) := rfl
  have home (j) : groupCode (rowName x.call.bank) x.call.old j = groupCode x.name x.home j := rfl
  refine ⟨fun i => proof.feasible i,fun j => proof.grants _,?_,?_⟩
  · intro p; simp only [oldGrant]
    rw [Equiv.sum_comp x.incumbent.symm (fun j => (atPoint p).cells (z.grant j))]
    exact (proof.tiles p).trans (Stage.chartAtom_content (atPoint p) x.part)
  · refine ⟨?_,?_,?_,?_⟩
    · intro i hi; simpa only [oldGroup,fm,wind,home] using cmp.positive i hi
    · intro i j edge same
      have e : x.call.graph i (x.incumbent.symm j) := by simpa only [byName,unwind] using edge
      have g : groupCode (rowName x.call.bank) x.call.old (z.matching i) =
          groupCode (rowName x.call.bank) x.call.old (x.incumbent.symm j) := by
        simp only [oldGroup,fm,wind] at same; exact same
      simpa only [oldGrant,oldGroup,fm,wind,home,fv,unwind] using cmp.internal i _ e g
    · intro i j edge diff
      have e : x.call.graph i (x.incumbent.symm j) := by simpa only [byName,unwind] using edge
      have g : groupCode (rowName x.call.bank) x.call.old (z.matching i) ≠
          groupCode (rowName x.call.bank) x.call.old (x.incumbent.symm j) := by
        simp only [oldGroup,fm,wind] at diff; exact diff
      simpa only [oldGrant,oldGroup,fm,wind,home,fv,unwind] using cmp.outside i _ e g
    · intro i hi j g; exact cmp.null i hi (x.incumbent.symm j) g

end ChartInput
end
end Cake.SingleLog.Preparation
