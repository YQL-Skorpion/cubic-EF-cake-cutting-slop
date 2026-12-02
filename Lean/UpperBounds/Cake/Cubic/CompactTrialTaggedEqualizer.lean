import Cake.Cubic.CompactTrialTaggedArc
import Cake.Cubic.CompactEqualizer

/-! A reference equalizer whose bins carry original-parent endpoint
readings. The exact arithmetic controller runs the usual two-cut
transfers. A failed capped window commits no transfer. -/

namespace Cake.Cubic

open NearCubic NearCubic.Physical
open scoped BigOperators Classical
noncomputable section

variable {I : Type} {k cap : ℕ}

abbrev TaggedReferenceBins (I : Type) (k : ℕ) := I → TaggedParentChart k

def taggedBinsPhysical (bins : TaggedReferenceBins I k) : ReferenceBins I k :=
  fun i => taggedCells (bins i)

def commitTaggedArc (bins : TaggedReferenceBins I k) (d r : I) (out : TaggedArcResult k) :
    TaggedReferenceBins I k :=
  fun i => if i = d then out.second.right else if i = r then bins i ++ out.second.left else bins i

theorem commitTaggedArc_physical (bins : TaggedReferenceBins I k) (d r : I) (out : TaggedArcResult k) :
    taggedBinsPhysical (commitTaggedArc bins d r out) =
      commitReferenceArc (taggedBinsPhysical bins) d r out.physical := by
  funext i
  by_cases hd : i = d
  · simp [taggedBinsPhysical, commitTaggedArc, commitReferenceArc, TaggedArcResult.physical, hd]
  · by_cases hr : i = r
    · simp only [taggedBinsPhysical, commitTaggedArc, commitReferenceArc, if_neg hd, if_pos hr,
        TaggedArcResult.physical, taggedCells, List.map_append]
    · simp [taggedBinsPhysical, commitTaggedArc, commitReferenceArc, hd, hr]

theorem commitTaggedArc_correct {v : Fin k → Valuation} {d r : I} {ref : Fin k} {start amount : ℝ}
    {bins : TaggedReferenceBins I k} {out : TaggedArcResult k}
    (legal : TaggedArcPost v ref start amount (bins d) out)
    (good : ∀ j, TaggedParentChart.Correct v (bins j)) (j : I) :
    TaggedParentChart.Correct v (commitTaggedArc bins d r out j) := by
  by_cases hd : j = d
  · simpa [commitTaggedArc, hd] using legal.second.right
  · by_cases hr : j = r
    · simp only [commitTaggedArc, if_neg hd, if_pos hr]
      intro c hc
      exact (List.mem_append.mp hc).elim (good j c) (legal.second.left c)
    · simpa [commitTaggedArc, hd, hr] using good j

def balanceTaggedReference (ref : Fin k) (scale threshold : Fin k → ℝ) (order : List I)
    (target : I → ℝ) : (fuel : ℕ) →
      (Fin fuel → Fin cap → UnitPoint) → TaggedReferenceBins I k →
      Dialogue (Fin k) (Option (TaggedReferenceBins I k))
  | 0, _, bins => .ret (some bins)
  | fuel + 1, seeds, bins =>
    let physical := taggedBinsPhysical bins
    match referencePair order (fun i => total ref (physical i)) target with
    | none => .ret (some bins)
    | some (d, r) =>
      (taggedRetriedArc ref scale threshold (referenceAmount ref target physical d r)
        (bins d) (List.ofFn (seeds 0))).bind fun result =>
          match result with
          | none => .ret none
          | some (_, out) => balanceTaggedReference ref scale threshold order target fuel
              (fun j => seeds j.succ) (commitTaggedArc bins d r out)

theorem balanceTaggedReference_checked [Fintype I] {v : Fin k → Valuation} (ref : Fin k)
    (scale threshold : Fin k → ℝ) (order : List I) (target : I → ℝ) (targets : ∀ i, 0 ≤ target i)
    (fuel : ℕ) (seeds : Fin fuel → Fin cap → UnitPoint) (bins : TaggedReferenceBins I k)
    (good : ∀ j, TaggedParentChart.Correct v (bins j)) :
    Dialogue.Checked v (fun result => ∀ out, result = some out →
      (∀ j, TaggedParentChart.Correct v (out j)) ∧
      (fun i => total ref (taggedBinsPhysical out i)) =
        (executeReference order target fuel (fun i => total ref (taggedBinsPhysical bins i))).2 ∧
      ∀ (A : Type) [AddCommMonoid A] (w : Content A),
        (∑ i, w.cells (taggedBinsPhysical out i)) = ∑ i, w.cells (taggedBinsPhysical bins i))
      (fuel * (cap * (2 * (k + 1)))) (balanceTaggedReference ref scale threshold order target fuel seeds bins) := by
  induction fuel generalizing bins with
  | zero =>
    apply Dialogue.Checked.ret
    intro out eq
    cases eq
    exact ⟨good, rfl, fun _ _ _ => rfl⟩
  | succ fuel ih =>
    let physical := taggedBinsPhysical bins
    let values (i : I) := total ref (physical i)
    cases chosen : referencePair order values target with
    | none =>
      simp only [balanceTaggedReference, values, physical, chosen, executeReference]
      apply Dialogue.Checked.ret
      intro out eq
      cases eq
      exact ⟨good, rfl, fun _ _ _ => rfl⟩
    | some pair =>
      obtain ⟨d, r⟩ := pair
      have signs := referencePair_sound chosen
      have distinct : d ≠ r := fun h => by subst r; exact lt_asymm signs.1 signs.2
      simp only [balanceTaggedReference, values, physical, chosen, executeReference]
      rw [show (fuel + 1) * (cap * (2 * (k + 1))) =
        cap * (2 * (k + 1)) + fuel * (cap * (2 * (k + 1))) by
          rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]]
      have positive : 0 ≤ referenceAmount ref target physical d r :=
        (lt_min (sub_pos.mpr signs.1) (sub_pos.mpr signs.2)).le
      have supply : referenceAmount ref target physical d r ≤ total ref (taggedCells (bins d)) :=
        (min_le_left ..).trans (sub_le_self _ (targets d))
      have offers := taggedRetriedArc_checked v ref scale threshold _ (bins d) (good d)
        positive supply (List.ofFn (seeds 0))
      simp only [List.length_ofFn] at offers
      apply offers.bind
      intro offer checked
      cases offer with
      | none => exact .ret (by simp)
      | some item =>
        obtain ⟨u, result⟩ := item
        obtain ⟨_, passes, legal⟩ := checked u result rfl
        let next := commitTaggedArc bins d r result
        have nextGood := commitTaggedArc_correct (r := r) legal good
        have commit := commitTaggedArc_physical bins d r result
        have currentAmounts := commitReferenceArc_amounts legal.physical signs.1 signs.2
        apply Market.checked_imp (ih (fun j => seeds j.succ) next nextGood)
        intro answer verified out eq
        obtain ⟨sound, amounts, content⟩ := verified out eq
        refine ⟨sound, amounts.trans ?_, fun A _ w => (content A w).trans ?_⟩
        · change (executeReference order target fuel (fun j => total ref (taggedBinsPhysical next j))).2 = _
          rw [commit, currentAmounts]
        · change (∑ j, w.cells (taggedBinsPhysical next j)) = ∑ j, w.cells (physical j)
          rw [commit]
          exact commitReferenceArc_conserves (I := I) (bins := physical) (d := d) (r := r)
            legal.physical distinct w

theorem balanceTaggedReference_exact [Fintype I] {v : Fin k → Valuation} (ref : Fin k)
    (scale threshold : Fin k → ℝ) (order : List I) (covers : ∀ i, i ∈ order)
    (target : I → ℝ) (targets : ∀ i, 0 ≤ target i) (bins : TaggedReferenceBins I k)
    (good : ∀ j, TaggedParentChart.Correct v (bins j))
    (mass : (∑ j, total ref (taggedBinsPhysical bins j)) = ∑ j, target j)
    (seeds : Fin (Fintype.card I - 1) → Fin cap → UnitPoint) :
    Dialogue.Checked v (fun result => ∀ out, result = some out →
      (∀ j, TaggedParentChart.Correct v (out j)) ∧
      (∀ j, total ref (taggedBinsPhysical out j) = target j) ∧
      ∀ (A : Type) [AddCommMonoid A] (w : Content A),
        (∑ i, w.cells (taggedBinsPhysical out i)) = ∑ i, w.cells (taggedBinsPhysical bins i))
      ((Fintype.card I - 1) * (cap * (2 * (k + 1))))
      (balanceTaggedReference ref scale threshold order target (Fintype.card I - 1) seeds bins) := by
  have numerical := (executeReference_correct order target _ covers mass).2.1
  apply Market.checked_imp
    (balanceTaggedReference_checked ref scale threshold order target targets _ seeds bins good)
  intro result valid out eq
  obtain ⟨sound, totals, content⟩ := valid out eq
  exact ⟨sound, fun j => congrFun (totals.trans numerical) j, content⟩

structure TaggedBufferSplit (k : ℕ) where
  buffer : TaggedParentChart k
  kept : TaggedParentChart k

def TaggedBufferSplit.physical (out : TaggedBufferSplit k) : BufferSplit k :=
  ⟨taggedCells out.buffer, taggedCells out.kept⟩

def taggedOptionalBuffer (ref : Fin k) (scale threshold : Fin k → ℝ) (amount : ℝ)
    (C : TaggedParentChart k) (seeds : List UnitPoint) :
    Dialogue (Fin k) (Option (TaggedBufferSplit k)) :=
  if amount = 0 then .ret (some ⟨[], C⟩)
  else (taggedRetriedArc ref scale threshold amount C seeds).bind fun result =>
    .ret (result.map fun p => ⟨p.2.second.left, p.2.second.right⟩)

theorem taggedOptionalBuffer_checked (v : Fin k → Valuation) (ref : Fin k)
    (scale threshold : Fin k → ℝ) (amount : ℝ) (C : TaggedParentChart k)
    (good : C.Correct v) (nonnegative : 0 ≤ amount) (fits : amount ≤ total ref (taggedCells C))
    (seeds : List UnitPoint) :
    Dialogue.Checked v (fun result => ∀ out, result = some out →
      out.physical.Correct v ref (taggedCells C) amount ∧ out.buffer.Correct v ∧ out.kept.Correct v)
      (seeds.length * (2 * (k + 1))) (taggedOptionalBuffer ref scale threshold amount C seeds) := by
  unfold taggedOptionalBuffer
  by_cases zero : amount = 0
  · rw [if_pos zero]
    apply Dialogue.Checked.ret
    intro out eq
    cases eq
    refine ⟨⟨by simp [TaggedBufferSplit.physical, Sound, taggedCells],
      TaggedParentChart.sound good, by simp [TaggedBufferSplit.physical, taggedCells, total, zero],
      fun A _ w => by simp [TaggedBufferSplit.physical, taggedCells]⟩,
      by simp [TaggedParentChart.Correct], good⟩
  · rw [if_neg zero]
    have trials := taggedRetriedArc_checked v ref scale threshold amount C good nonnegative fits seeds
    simpa only [Nat.add_zero] using trials.bind (n := 0)
      (fun result => .ret (result.map fun p => ⟨p.2.second.left, p.2.second.right⟩))
      (p' := fun (result : Option (TaggedBufferSplit k)) => ∀ out, result = some out →
        out.physical.Correct v ref (taggedCells C) amount ∧ out.buffer.Correct v ∧ out.kept.Correct v)
      (fun result found => .ret (by
        intro out eq
        cases result with
        | none => simp at eq
        | some chosen =>
          obtain ⟨u, arc⟩ := chosen
          simp only [Option.map_some, Option.some.injEq] at eq
          subst out
          obtain ⟨_, _, cert⟩ := found u arc rfl
          exact ⟨⟨cert.second.physical.1, cert.second.physical.2.1,
            (circularCut_value cert.physical).1, fun A _ w => circularCut_conserves cert.physical w⟩,
            cert.second.left, cert.second.right⟩))

def removeTaggedBuffer (bins : TaggedReferenceBins I k) (first : I) (out : TaggedBufferSplit k) :
    TaggedReferenceBins I k := Function.update bins first out.kept

theorem removeTaggedBuffer_physical (bins : TaggedReferenceBins I k) (first : I) (out : TaggedBufferSplit k) :
    taggedBinsPhysical (removeTaggedBuffer bins first out) =
      removeBuffer (taggedBinsPhysical bins) first out.physical := by
  funext i
  by_cases h : i = first
  · subst i
    simp [taggedBinsPhysical, removeTaggedBuffer, removeBuffer, TaggedBufferSplit.physical]
  · simp [taggedBinsPhysical, removeTaggedBuffer, removeBuffer, Function.update_of_ne h]

def taggedCompactEqualizer [Fintype I] (ref : Fin k) (scale threshold : Fin k → ℝ)
    (first : I) (order : List I) (target : I → ℝ) (amount : ℝ) (bins : TaggedReferenceBins I k)
    (bufferSeeds : Fin cap → UnitPoint) (seeds : Fin (Fintype.card I - 1) → Fin cap → UnitPoint) :
    Dialogue (Fin k) (Option (TaggedParentChart k × TaggedReferenceBins I k)) :=
  (taggedOptionalBuffer ref scale threshold amount (bins first) (List.ofFn bufferSeeds)).bind fun result =>
    match result with
    | none => .ret none
    | some buffer =>
      (balanceTaggedReference ref scale threshold order target (Fintype.card I - 1) seeds
        (removeTaggedBuffer bins first buffer)).bind fun balanced =>
          .ret (balanced.map fun final => (buffer.buffer, final))

theorem taggedCompactEqualizer_checked [Fintype I] {v : Fin k → Valuation} (ref : Fin k)
    (scale threshold : Fin k → ℝ) (first : I) (order : List I) (covers : ∀ i, i ∈ order)
    (target : I → ℝ) (targets : ∀ i, 0 ≤ target i) (amount : ℝ) (nonneg : 0 ≤ amount)
    (bins : TaggedReferenceBins I k) (good : ∀ i, TaggedParentChart.Correct v (bins i))
    (fits : amount ≤ total ref (taggedCells (bins first)))
    (mass : (∑ i, total ref (taggedBinsPhysical bins i)) = amount + ∑ i, target i)
    (bufferSeeds : Fin cap → UnitPoint) (seeds : Fin (Fintype.card I - 1) → Fin cap → UnitPoint) :
    Dialogue.Checked v (fun result => ∀ buffer final, result = some (buffer, final) →
      buffer.Correct v ∧ (∀ i, TaggedParentChart.Correct v (final i)) ∧
      total ref (taggedCells buffer) = amount ∧ (∀ i, total ref (taggedBinsPhysical final i) = target i) ∧
      ∀ (A : Type) [AddCommMonoid A] (w : Content A),
        w.cells (taggedCells buffer) + (∑ i, w.cells (taggedBinsPhysical final i)) =
          ∑ i, w.cells (taggedBinsPhysical bins i))
      (cap * (2 * (k + 1)) + (Fintype.card I - 1) * (cap * (2 * (k + 1))))
      (taggedCompactEqualizer ref scale threshold first order target amount bins bufferSeeds seeds) := by
  unfold taggedCompactEqualizer
  have tries := taggedOptionalBuffer_checked v ref scale threshold amount (bins first) (good first)
    nonneg fits (List.ofFn bufferSeeds)
  rw [List.length_ofFn] at tries
  apply tries.bind
  intro result legal
  cases result with
  | none => exact .ret (by simp)
  | some buffer =>
    obtain ⟨phys, bufferGood, keptGood⟩ := legal buffer rfl
    let next := removeTaggedBuffer bins first buffer
    have nextGood (i : I) : TaggedParentChart.Correct v (next i) := by
      by_cases h : i = first
      · subst i
        simpa [next, removeTaggedBuffer] using keptGood
      · simpa [next, removeTaggedBuffer, Function.update_of_ne h] using good i
    have conserved (A : Type) [AddCommMonoid A] (w : Content A) :
        w.cells (taggedCells buffer.buffer) + (∑ i, w.cells (taggedBinsPhysical next i)) =
          ∑ i, w.cells (taggedBinsPhysical bins i) := by
      unfold next
      rw [removeTaggedBuffer_physical]
      exact removeBuffer_conserves (I := I) (bins := taggedBinsPhysical bins) (first := first) phys w
    have newMass : (∑ i, total ref (taggedBinsPhysical next i)) = ∑ i, target i := by
      have h := conserved ℝ (byValue (v ref))
      simp_rw [show ∀ i, (byValue (v ref)).cells (taggedBinsPhysical next i) =
        total ref (taggedBinsPhysical next i) from fun i => cells_actual (TaggedParentChart.sound (nextGood i)) ref,
        show ∀ i, (byValue (v ref)).cells (taggedBinsPhysical bins i) =
        total ref (taggedBinsPhysical bins i) from fun i => cells_actual (TaggedParentChart.sound (good i)) ref,
        cells_actual (TaggedParentChart.sound bufferGood) ref] at h
      have exactBuffer : total ref (taggedCells buffer.buffer) = amount := phys.2.2.1
      rw [exactBuffer, mass] at h
      exact add_left_cancel h
    have run := balanceTaggedReference_exact ref scale threshold order covers target targets next nextGood newMass seeds
    simpa only [Nat.add_zero] using run.bind (n := 0)
      (fun result => .ret (result.map fun final => (buffer.buffer, final)))
      (p' := fun result => ∀ b final, result = some (b, final) →
        TaggedParentChart.Correct v b ∧ (∀ i, TaggedParentChart.Correct v (final i)) ∧
        total ref (taggedCells b) = amount ∧ (∀ i, total ref (taggedBinsPhysical final i) = target i) ∧
        ∀ (A : Type) [AddCommMonoid A] (w : Content A),
          w.cells (taggedCells b) + (∑ i, w.cells (taggedBinsPhysical final i)) =
            ∑ i, w.cells (taggedBinsPhysical bins i))
      (fun result checked => .ret (by
        intro b final eq
        cases result with
        | none => simp at eq
        | some out =>
          simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at eq
          obtain ⟨rfl, rfl⟩ := eq
          obtain ⟨finished, totals, content⟩ := checked _ rfl
          refine ⟨bufferGood, finished, phys.2.2.1, totals, ?_⟩
          intro A _ w
          rw [content A w]
          exact conserved A w))

end
end Cake.Cubic
