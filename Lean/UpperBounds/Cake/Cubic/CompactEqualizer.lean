import Cake.Cubic.BufferQueries
import Cake.Cubic.ReferenceController

/-! Joint physical buffer extraction and balancing. The whole numerical
equalization can be rejected, while every accepted result has exact
reference totals and conserved physical content. -/

namespace Cake.Cubic

open NearCubic NearCubic.Physical
open scoped BigOperators Classical
noncomputable section

variable {I : Type*} {n cap : ℕ}

def removeBuffer (bins : ReferenceBins I n) (first : I) (split : BufferSplit n) : ReferenceBins I n :=
  Function.update bins first split.kept

theorem removeBuffer_sound {v : Fin n → Valuation} {ref : Fin n} {bins : ReferenceBins I n}
    {first : I} {split : BufferSplit n} {amount : ℝ}
    (cert : split.Correct v ref (bins first) amount) (sound : ∀ i, Sound v (bins i)) (i : I) :
    Sound v (removeBuffer bins first split i) := by
  by_cases h : i = first
  · subst i
    simpa [removeBuffer] using cert.2.1
  · simpa [removeBuffer, Function.update_of_ne h] using sound i

theorem removeBuffer_conserves [Fintype I] {v : Fin n → Valuation} {ref : Fin n}
    {bins : ReferenceBins I n} {first : I} {split : BufferSplit n} {amount : ℝ}
    (cert : split.Correct v ref (bins first) amount) {A : Type} [AddCommMonoid A] (w : Content A) :
    w.cells split.buffer + (∑ i, w.cells (removeBuffer bins first split i)) = ∑ i, w.cells (bins i) := by
  have sumBefore := Finset.sum_erase_add Finset.univ (fun i => w.cells (bins i)) (Finset.mem_univ first)
  have sumAfter := Finset.sum_erase_add Finset.univ (fun i => w.cells (removeBuffer bins first split i))
    (Finset.mem_univ first)
  rw [← sumAfter, ← sumBefore]
  have equal : (∑ i ∈ Finset.univ.erase first, w.cells (removeBuffer bins first split i)) =
      ∑ i ∈ Finset.univ.erase first, w.cells (bins i) := by
    apply Finset.sum_congr rfl
    intro i hi
    simp [removeBuffer, Function.update_of_ne (Finset.mem_erase.mp hi).1]
  rw [equal, removeBuffer, Function.update_self, ← cert.2.2.2 A w]
  ac_rfl

def compactEqualizer [Fintype I] (ref : Fin n) (first : I) (order : List I) (target : I → ℝ)
    (amount : ℝ) (bins : ReferenceBins I n) (testBuffer : ArcPieces n → Bool)
    (testTransfer : ReferenceBins I n → I → I → ArcPieces n → Bool)
    (bufferSeeds : Fin cap → UnitPoint) (seeds : Fin (Fintype.card I - 1) → Fin cap → UnitPoint) :
    Dialogue (Fin n) (Option (List (Cell n) × ReferenceBins I n)) :=
  (optionalBuffer ref (bins first) amount testBuffer (List.ofFn bufferSeeds)).bind fun proposed =>
    match proposed with
    | none => .ret none
    | some split => (balanceReference ref order target testTransfer (Fintype.card I - 1) seeds
        (removeBuffer bins first split)).bind fun result =>
      .ret (result.map fun bins' => (split.buffer, bins'))

theorem compactEqualizer_checked [Fintype I] {v : Fin n → Valuation}
    (ref : Fin n) (first : I) (order : List I) (orderCovers : ∀ i, i ∈ order)
    (target : I → ℝ) (targets : ∀ i, 0 ≤ target i) (amount : ℝ) (amountNonnegative : 0 ≤ amount)
    (bins : ReferenceBins I n) (sound : ∀ i, Sound v (bins i)) (fits : amount ≤ total ref (bins first))
    (totalMass : (∑ i, total ref (bins i)) = amount + ∑ i, target i)
    (testBuffer : ArcPieces n → Bool) (testTransfer : ReferenceBins I n → I → I → ArcPieces n → Bool)
    (bundleInvariant : ReferenceBins I n → Prop) (bufferInvariant : List (Cell n) → Prop)
    (bufferValid : ∀ (u : UnitPoint) arc, testBuffer arc = true →
      arc.Correct v ref (bins first) (u.val * total ref (bins first)) amount →
      bufferInvariant arc.arc ∧ bundleInvariant (removeBuffer bins first ⟨arc.arc, arc.rest⟩))
    (emptyValid : amount = 0 → bufferInvariant [] ∧ bundleInvariant (removeBuffer bins first ⟨[], bins first⟩))
    (transferValid : ∀ (bins : ReferenceBins I n) (d r : I) (u : UnitPoint) (arc : ArcPieces n),
      bundleInvariant bins → testTransfer bins d r arc = true →
      arc.Correct v ref (bins d) (u.val * total ref (bins d)) (referenceAmount ref target bins d r) →
      bundleInvariant (commitReferenceArc bins d r arc))
    (bufferSeeds : Fin cap → UnitPoint) (seeds : Fin (Fintype.card I - 1) → Fin cap → UnitPoint) :
    Dialogue.Checked v (fun done => ∀ buffer final, done = some (buffer, final) →
      Sound v buffer ∧ (∀ i, Sound v (final i)) ∧ total ref buffer = amount ∧
      (∀ i, total ref (final i) = target i) ∧ bufferInvariant buffer ∧ bundleInvariant final ∧
      ∀ (A : Type) [AddCommMonoid A] (w : Content A), w.cells buffer + (∑ i, w.cells (final i)) = ∑ i, w.cells (bins i))
      (cap * (2 * (n + 1)) + (Fintype.card I - 1) * (cap * (2 * (n + 1))))
      (compactEqualizer ref first order target amount bins testBuffer testTransfer bufferSeeds seeds) := by
  unfold compactEqualizer
  let bufferOk (split : BufferSplit n) := bufferInvariant split.buffer ∧ bundleInvariant (removeBuffer bins first split)
  have extract := optionalBuffer_checked v ref (bins first) (sound first) amount amountNonnegative fits
    testBuffer bufferOk bufferValid emptyValid (List.ofFn bufferSeeds)
  simp only [List.length_ofFn] at extract
  apply extract.bind
  intro proposed valid
  cases proposed with
  | none => exact .ret fun _ _ impossible => by cases impossible
  | some split =>
    obtain ⟨cert, bufferRules, newRules⟩ := valid split rfl
    let updated := removeBuffer bins first split
    have sound' := removeBuffer_sound cert sound
    have sumNew : (∑ i, total ref (updated i)) = ∑ i, target i := by
      have value := removeBuffer_conserves cert (byValue (v ref))
      simp only [cells_actual cert.1 ref, cert.2.2.1, cells_actual (sound' _) ref,
        cells_actual (sound _) ref] at value
      exact add_left_cancel (value.trans totalMass)
    have balance := balanceReference_exact ref order orderCovers target targets testTransfer bundleInvariant
      transferValid updated sound' newRules sumNew seeds
    have out := balance.bind (n := 0)
      (p' := fun (done : Option (List (Cell n) × ReferenceBins I n)) => ∀ buffer final,
        done = some (buffer, final) → Sound v buffer ∧ (∀ i, Sound v (final i)) ∧
          total ref buffer = amount ∧ (∀ i, total ref (final i) = target i) ∧
          bufferInvariant buffer ∧ bundleInvariant final ∧
          ∀ (A : Type) [AddCommMonoid A] (w : Content A),
            w.cells buffer + (∑ i, w.cells (final i)) = ∑ i, w.cells (bins i))
      (fun result => .ret (result.map fun bins' => (split.buffer, bins'))) (by
        intro balanced verified
        apply Dialogue.Checked.ret
        intro buffer final same
        cases balanced with
        | none => cases same
        | some final' =>
          simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at same
          obtain ⟨eb, ef⟩ := same
          subst buffer
          subst final'
          obtain ⟨finalSound, finalInv, exactTotals, physical⟩ := verified _ rfl
          refine ⟨cert.1, finalSound, cert.2.2.1, exactTotals, bufferRules, finalInv, fun A _ w => ?_⟩
          exact (congrArg (w.cells split.buffer + ·) (physical A w)).trans (removeBuffer_conserves cert w))
    simpa only [Nat.add_zero] using out

end
end Cake.Cubic
