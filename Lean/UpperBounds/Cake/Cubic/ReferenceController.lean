import Cake.Cubic.ReferenceProposals

/-! The finite physical balancing controller, with a bounded proposal window
at each transfer. The program aborts the enclosing trial on a failed window.
Every successful result has exact reference totals and preserves the donor
and recipient charts' joint physical content. -/

namespace Cake.Cubic

open NearCubic NearCubic.Physical
open scoped BigOperators

noncomputable section

variable {I : Type*} {n cap : ℕ}

abbrev ReferenceBins (I : Type*) (n : ℕ) := I → List (Cell n)

def balanceReference (ref : Fin n) (order : List I) (target : I → ℝ)
    (test : ReferenceBins I n → I → I → ArcPieces n → Bool) :
    (fuel : ℕ) → (Fin fuel → Fin cap → UnitPoint) → ReferenceBins I n →
      Dialogue (Fin n) (Option (ReferenceBins I n))
  | 0, _, bins => .ret (some bins)
  | fuel + 1, seeds, bins =>
    match referencePair order (fun i => total ref (bins i)) target with
    | none => .ret (some bins)
    | some (donor, recipient) =>
      (referenceProposals ref target bins donor recipient (test bins donor recipient) (List.ofFn (seeds 0))).bind
        fun result => match result with
        | none => .ret none
        | some (_, arc) => balanceReference ref order target test fuel (fun j => seeds j.succ)
            (commitReferenceArc bins donor recipient arc)

theorem balanceReference_checked [Fintype I] {v : Fin n → Valuation} (ref : Fin n) (order : List I)
    (target : I → ℝ) (targets : ∀ i, 0 ≤ target i)
    (test : ReferenceBins I n → I → I → ArcPieces n → Bool)
    (invariant : ReferenceBins I n → Prop)
    (preserves : ∀ (bins : ReferenceBins I n) (d r : I) (seed : UnitPoint) (arc : ArcPieces n),
      invariant bins → test bins d r arc = true →
      arc.Correct v ref (bins d) ((seed : ℝ) * total ref (bins d)) (referenceAmount ref target bins d r) →
      invariant (commitReferenceArc bins d r arc))
    (fuel : ℕ) (seeds : Fin fuel → Fin cap → UnitPoint) (bins : ReferenceBins I n)
    (sound : ∀ i, Sound v (bins i)) (initial : invariant bins) :
    Dialogue.Checked v (fun done => ∀ result, done = some result →
      (∀ i, Sound v (result i)) ∧ invariant result ∧
      (fun i => total ref (result i)) = (executeReference order target fuel (fun i => total ref (bins i))).2 ∧
      ∀ (A : Type) [AddCommMonoid A] (w : Content A), (∑ i, w.cells (result i)) = ∑ i, w.cells (bins i))
      (fuel * (cap * (2 * (n + 1)))) (balanceReference ref order target test fuel seeds bins) := by
  induction fuel generalizing bins with
  | zero =>
    apply Dialogue.Checked.ret
    intro result eq
    cases eq
    exact ⟨sound, initial, rfl, fun _ _ _ => rfl⟩
  | succ fuel ih =>
    let values (i : I) := total ref (bins i)
    cases selected : referencePair order values target with
    | none =>
      simp only [balanceReference, values, selected, executeReference] at ⊢
      apply Dialogue.Checked.ret
      intro result eq
      cases eq
      exact ⟨sound, initial, rfl, fun _ _ _ => rfl⟩
    | some pair =>
      obtain ⟨d, r⟩ := pair
      have signs := referencePair_sound selected
      have distinct : d ≠ r := fun same => by subst r; exact lt_asymm signs.1 signs.2
      simp only [balanceReference, values, selected, executeReference] at ⊢
      rw [Nat.succ_mul, Nat.add_comm]
      have offers := referenceProposals_checked ref target bins d r (test bins d r) (sound d) (targets d)
        signs.1 signs.2 (List.ofFn (seeds 0))
      simp only [List.length_ofFn] at offers
      apply offers.bind
      intro proposed certified
      cases proposed with
      | none => exact .ret fun _ eq => by cases eq
      | some proposal =>
        obtain ⟨u, arc⟩ := proposal
        obtain ⟨_, passes, accepted⟩ := certified u arc rfl
        let next := commitReferenceArc bins d r arc
        have nextSound := commitReferenceArc_sound (r := r) accepted sound
        have nextValid := preserves bins d r u arc initial passes accepted
        have amounts := commitReferenceArc_amounts accepted signs.1 signs.2
        have rest := ih (fun j => seeds j.succ) next nextSound nextValid
        apply rest.post
        intro result valid allocation eq
        obtain ⟨good, valid, totals, agrees⟩ := valid allocation eq
        refine ⟨good, valid, totals.trans ?_, fun A _ w => (agrees A w).trans ?_⟩
        · change (executeReference order target fuel (fun i => total ref (next i))).2 = _
          rw [show (fun i => total ref (next i)) = referenceMove values target d r from amounts]
        · exact commitReferenceArc_conserves accepted distinct w

theorem balanceReference_exact [Fintype I] {v : Fin n → Valuation} (ref : Fin n) (order : List I)
    (orderCovers : ∀ i, i ∈ order) (target : I → ℝ) (targets : ∀ i, 0 ≤ target i)
    (test : ReferenceBins I n → I → I → ArcPieces n → Bool)
    (invariant : ReferenceBins I n → Prop)
    (preserves : ∀ (bins : ReferenceBins I n) (d r : I) (seed : UnitPoint) (arc : ArcPieces n),
      invariant bins → test bins d r arc = true →
      arc.Correct v ref (bins d) ((seed : ℝ) * total ref (bins d)) (referenceAmount ref target bins d r) →
      invariant (commitReferenceArc bins d r arc))
    (bins : ReferenceBins I n) (sound : ∀ i, Sound v (bins i)) (initial : invariant bins)
    (totalMass : (∑ i, total ref (bins i)) = ∑ i, target i)
    (seeds : Fin (Fintype.card I - 1) → Fin cap → UnitPoint) :
    let fuel := Fintype.card I - 1
    Dialogue.Checked v (fun done => ∀ result, done = some result →
      (∀ i, Sound v (result i)) ∧ invariant result ∧ (∀ i, total ref (result i) = target i) ∧
      ∀ (A : Type) [AddCommMonoid A] (w : Content A), (∑ i, w.cells (result i)) = ∑ i, w.cells (bins i))
      (fuel * (cap * (2 * (n + 1)))) (balanceReference ref order target test fuel seeds bins) := by
  have numerical := (executeReference_correct order target _ orderCovers totalMass).2.1
  have physical := balanceReference_checked ref order target targets test invariant preserves
    (Fintype.card I - 1) seeds bins sound initial
  apply physical.post
  intro _ valid result eq
  obtain ⟨good, valid, totals, conservation⟩ := valid result eq
  exact ⟨good, valid, fun i => congrFun (totals.trans numerical) i, conservation⟩

end
end Cake.Cubic
