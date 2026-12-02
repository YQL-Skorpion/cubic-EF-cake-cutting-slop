import Cake.Cubic.CompactTrialTaggedCharges
import Cake.Cubic.CompactTrialTaggedEqualizer

/-! The sum of the uncancelled parent-prefix jumps changes by at most
four certified endpoint charges per accepted reference arc. -/

namespace Cake.Cubic

open NearCubic NearCubic.Physical
open scoped BigOperators Classical
noncomputable section

variable {I : Type} {k cap : ℕ}

def taggedBinCharge [Fintype I] (scale : Fin k → ℝ) (i j : Fin k)
    (bins : TaggedReferenceBins I k) : ℝ := ∑ a, taggedCharge scale i j (bins a)

theorem commitTaggedArc_parentBounds {v : Fin k → Valuation} {d r : I} {ref : Fin k}
    {start amount : ℝ} {bins : TaggedReferenceBins I k} {out : TaggedArcResult k}
    (cert : TaggedArcPost v ref start amount (bins d) out) (scale : Fin k → ℝ) (H : ℝ)
    (parents : ∀ a, (bins a).parentsSatisfy (ParentRowBound scale H)) (a : I) :
    (commitTaggedArc bins d r out a).parentsSatisfy (ParentRowBound scale H) := by
  obtain ⟨L, R⟩ := cert.parentsSatisfy (parents d)
  unfold commitTaggedArc
  split
  · exact R
  split
  · exact TaggedParentChart.parentsSatisfy_append (parents a) L
  · exact parents a

theorem commitTaggedArc_charge [Fintype I] {d r : I} (distinct : d ≠ r)
    (bins : TaggedReferenceBins I k) (out : TaggedArcResult k) (scale : Fin k → ℝ)
    (i j : Fin k) (D : ℝ)
    (arc : taggedCharge scale i j out.second.left + taggedCharge scale i j out.second.right ≤
      taggedCharge scale i j (bins d) + D) :
    taggedBinCharge scale i j (commitTaggedArc bins d r out) ≤ taggedBinCharge scale i j bins + D := by
  let next := commitTaggedArc bins d r out
  let ch := taggedCharge scale i j
  let s := (Finset.univ.erase d).erase r
  have hdon : d ∈ (Finset.univ : Finset I) := Finset.mem_univ d
  have hrec : r ∈ (Finset.univ : Finset I).erase d := Finset.mem_erase.mpr ⟨Ne.symm distinct, Finset.mem_univ r⟩
  have sum (b : TaggedReferenceBins I k) :
      taggedBinCharge scale i j b = (∑ a ∈ s, ch (b a)) + ch (b r) + ch (b d) := by
    calc
      _ = (∑ a ∈ Finset.univ.erase d, ch (b a)) + ch (b d) :=
        (Finset.sum_erase_add _ _ hdon).symm
      _ = _ := congrArg (· + ch (b d)) (Finset.sum_erase_add _ (fun a => ch (b a)) hrec).symm
  have fixed : (∑ a ∈ s, ch (next a)) = ∑ a ∈ s, ch (bins a) := by
    apply Finset.sum_congr rfl
    intro a ha
    have facts := Finset.mem_erase.mp ha
    simp [next, commitTaggedArc, facts.1, (Finset.mem_erase.mp facts.2).1]
  have donate : next d = out.second.right := by simp [next, commitTaggedArc]
  have receive : next r = bins r ++ out.second.left := by simp [next, commitTaggedArc, distinct.symm]
  have join := taggedCharge_append scale i j (bins r) out.second.left
  change taggedBinCharge scale i j next ≤ _
  rw [sum next, sum bins, fixed, donate, receive]
  dsimp only [ch] at *
  linarith only [join, arc]

theorem balanceTaggedReference_charge [Fintype I] {v : Fin k → Valuation} (ref : Fin k)
    (scale threshold : Fin k → ℝ) (order : List I) (target : I → ℝ) (targets : ∀ i, 0 ≤ target i)
    (fuel : ℕ) (seeds : Fin fuel → Fin cap → UnitPoint) (bins : TaggedReferenceBins I k)
    (good : ∀ a, (bins a).Correct v) (i j : Fin k) (H : ℝ) (hH : 0 ≤ H)
    (bounded : ∀ a, threshold a ≤ H) (parents : ∀ a, (bins a).parentsSatisfy (ParentRowBound scale H)) :
    Dialogue.Checked v (fun result => ∀ out, result = some out →
      taggedBinCharge scale i j out ≤ taggedBinCharge scale i j bins + (fuel : ℝ) * (12 * H))
      (fuel * (cap * (2 * (k + 1)))) (balanceTaggedReference ref scale threshold order target fuel seeds bins) := by
  induction fuel generalizing bins with
  | zero =>
    apply Dialogue.Checked.ret
    intro out eq
    cases eq
    simp
  | succ fuel ih =>
    let physical := taggedBinsPhysical bins
    let values (a : I) := total ref (physical a)
    cases chosen : referencePair order values target with
    | none =>
      simp only [balanceTaggedReference, values, physical, chosen]
      apply Dialogue.Checked.ret
      intro out eq
      cases eq
      exact le_add_of_nonneg_right (by positivity)
    | some pair =>
      obtain ⟨d, r⟩ := pair
      have signs := referencePair_sound chosen
      have distinct : d ≠ r := fun h => by subst r; exact lt_asymm signs.1 signs.2
      simp only [balanceTaggedReference, values, physical, chosen]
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
      intro offer verified
      cases offer with
      | none => exact .ret (by simp)
      | some item =>
        obtain ⟨u, out⟩ := item
        obtain ⟨_, passed, legal⟩ := verified u out rfl
        have step := commitTaggedArc_charge distinct bins out scale i j _
          (legal.charge_certified scale threshold i j H hH bounded (parents d) passed)
        apply Market.checked_imp (ih (fun a => seeds a.succ) (commitTaggedArc bins d r out)
          (commitTaggedArc_correct legal good) (commitTaggedArc_parentBounds legal scale H parents))
        intro result ok final eq
        have later := ok final eq
        push_cast
        linarith only [step, later]

theorem taggedOptionalBuffer_charge {v : Fin k → Valuation} (ref : Fin k)
    (scale threshold : Fin k → ℝ) (amount : ℝ) (C : TaggedParentChart k) (seeds : List UnitPoint)
    (good : C.Correct v) (nonnegative : 0 ≤ amount) (fits : amount ≤ total ref (taggedCells C))
    (i j : Fin k) (H : ℝ) (hH : 0 ≤ H) (bounded : ∀ a, threshold a ≤ H)
    (parents : C.parentsSatisfy (ParentRowBound scale H)) :
    Dialogue.Checked v (fun result => ∀ out, result = some out →
      out.kept.Correct v ∧ out.kept.parentsSatisfy (ParentRowBound scale H) ∧
      taggedCharge scale i j out.buffer + taggedCharge scale i j out.kept ≤ taggedCharge scale i j C + 12 * H)
      (seeds.length * (2 * (k + 1))) (taggedOptionalBuffer ref scale threshold amount C seeds) := by
  unfold taggedOptionalBuffer
  split
  · apply Dialogue.Checked.ret
    intro out eq
    cases eq
    exact ⟨good, parents, by simpa [taggedCharge, taggedTrace] using
      (le_add_of_nonneg_right (by positivity) : taggedCharge scale i j C ≤ taggedCharge scale i j C + 12 * H)⟩
  · have trials := taggedRetriedArc_checked v ref scale threshold amount C good nonnegative fits seeds
    simpa only [Nat.add_zero] using trials.bind (n := 0)
      (fun result => .ret (result.map fun p => ⟨p.2.second.left, p.2.second.right⟩))
      (p' := fun (result : Option (TaggedBufferSplit k)) => ∀ out, result = some out →
        out.kept.Correct v ∧ out.kept.parentsSatisfy (ParentRowBound scale H) ∧
        taggedCharge scale i j out.buffer + taggedCharge scale i j out.kept ≤ taggedCharge scale i j C + 12 * H)
      (fun result found => .ret (by
        intro out eq
        cases result with
        | none => simp at eq
        | some chosen =>
          obtain ⟨u, arc⟩ := chosen
          simp only [Option.map_some, Option.some.injEq] at eq
          subst out
          obtain ⟨_, passed, legal⟩ := found u arc rfl
          exact ⟨legal.second.right, (legal.parentsSatisfy parents).2,
            legal.charge_certified scale threshold i j H hH bounded parents passed⟩))

theorem taggedCompactEqualizer_charge [Fintype I] {v : Fin k → Valuation} (ref : Fin k)
    (scale threshold : Fin k → ℝ) (first : I) (order : List I) (target : I → ℝ)
    (targets : ∀ a, 0 ≤ target a) (amount : ℝ) (nonneg : 0 ≤ amount)
    (bins : TaggedReferenceBins I k) (good : ∀ a, (bins a).Correct v)
    (fits : amount ≤ total ref (taggedCells (bins first))) (i j : Fin k) (H : ℝ) (hH : 0 ≤ H)
    (bounded : ∀ a, threshold a ≤ H) (parents : ∀ a, (bins a).parentsSatisfy (ParentRowBound scale H))
    (bufferSeeds : Fin cap → UnitPoint) (seeds : Fin (Fintype.card I - 1) → Fin cap → UnitPoint) :
    Dialogue.Checked v (fun result => ∀ buffer final, result = some (buffer, final) →
      taggedCharge scale i j buffer + taggedBinCharge scale i j final ≤
        taggedBinCharge scale i j bins + ((Fintype.card I - 1 : ℕ) + 1 : ℝ) * (12 * H))
      (cap * (2 * (k + 1)) + (Fintype.card I - 1) * (cap * (2 * (k + 1))))
      (taggedCompactEqualizer ref scale threshold first order target amount bins bufferSeeds seeds) := by
  unfold taggedCompactEqualizer
  have tries := taggedOptionalBuffer_charge ref scale threshold amount (bins first) (List.ofFn bufferSeeds)
    (good first) nonneg fits i j H hH bounded (parents first)
  rw [List.length_ofFn] at tries
  apply tries.bind
  intro result legal
  cases result with
  | none => exact .ret (by simp)
  | some buffer =>
    obtain ⟨keptGood, keptParents, upper⟩ := legal buffer rfl
    let next := removeTaggedBuffer bins first buffer
    have nextGood (a : I) : (next a).Correct v := by
      by_cases h : a = first
      · subst a
        simpa [next, removeTaggedBuffer] using keptGood
      · simpa [next, removeTaggedBuffer, Function.update_of_ne h] using good a
    have nextParents (a : I) : (next a).parentsSatisfy (ParentRowBound scale H) := by
      by_cases h : a = first
      · subst a
        simpa [next, removeTaggedBuffer] using keptParents
      · simpa [next, removeTaggedBuffer, Function.update_of_ne h] using parents a
    have account : taggedCharge scale i j buffer.buffer + taggedBinCharge scale i j next ≤
        taggedBinCharge scale i j bins + 12 * H := by
      unfold taggedBinCharge
      rw [← Finset.sum_erase_add _ (fun a => taggedCharge scale i j (next a)) (Finset.mem_univ first),
        ← Finset.sum_erase_add _ (fun a => taggedCharge scale i j (bins a)) (Finset.mem_univ first)]
      have fixed : (∑ a ∈ Finset.univ.erase first, taggedCharge scale i j (next a)) =
          ∑ a ∈ Finset.univ.erase first, taggedCharge scale i j (bins a) := by
        apply Finset.sum_congr rfl
        intro a ha
        simp [next, removeTaggedBuffer, Function.update_of_ne (Finset.mem_erase.mp ha).1]
      rw [fixed, show next first = buffer.kept by simp [next, removeTaggedBuffer]]
      linarith only [upper]
    have run := balanceTaggedReference_charge ref scale threshold order target targets _ seeds next
      nextGood i j H hH bounded nextParents
    simpa only [Nat.add_zero] using run.bind (n := 0)
      (fun result => .ret (result.map fun final => (buffer.buffer, final)))
      (p' := fun (result : Option (TaggedParentChart k × TaggedReferenceBins I k)) =>
        ∀ b final, result = some (b, final) → taggedCharge scale i j b + taggedBinCharge scale i j final ≤
          taggedBinCharge scale i j bins + ((Fintype.card I - 1 : ℕ) + 1 : ℝ) * (12 * H))
      (fun result checked => .ret (by
        intro b final eq
        cases result with
        | none => simp at eq
        | some out =>
          simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at eq
          obtain ⟨rfl, rfl⟩ := eq
          have rest := checked _ rfl
          linarith only [account, rest]))

end
end Cake.Cubic
