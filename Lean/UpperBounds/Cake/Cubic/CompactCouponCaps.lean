import Cake.Cubic.CompactCouponRotation
import Cake.Cubic.GroupedTrainingLaw

/-! A recipient's capped sequence uses independent pairs, then selects the
first passing physical coupon. The bound permits any legal oracle to see
all of this recipient's proposal seeds. -/

namespace Cake.Cubic

open NearCubic NearCubic.Physical NearCubic.Dialogue MeasureTheory Set
open scoped Classical ENNReal
noncomputable section

variable {n cap : ℕ}

abbrev CompactCycleOwnerParams (n : ℕ) := List (PricedGroup n) × (CompactProposalTable n × ℝ)

theorem borel_compactCycleProposals (owner : Fin n) (B : ℕ) :
    BorelFamily (fun p : List (UnitPoint × UnitPoint) × CompactCycleOwnerParams n =>
      compactCycleProposals p.2.2.1.1 owner p.2.2.1.2 B p.2.1 p.2.2.2 p.1) := by
  have fixed (k : ℕ) : BorelFamily (fun p : (Fin k → UnitPoint × UnitPoint) × CompactCycleOwnerParams n =>
      compactCycleProposals p.2.2.1.1 owner p.2.2.1.2 B p.2.1 p.2.2.2 (List.ofFn p.1)) := by
    induction k with
    | zero => exact BorelFamily.ret measurable_const
    | succ k ih =>
      let P := (Fin (k+1) → UnitPoint × UnitPoint) × CompactCycleOwnerParams n
      have head : Measurable (fun p : P => p.1 0) := (measurable_pi_apply _).comp measurable_fst
      have tail : Measurable (fun p : P => fun j : Fin k => p.1 j.succ) :=
        measurable_pi_lambda _ fun j => (measurable_pi_apply j.succ).comp measurable_fst
      have tryFirst : BorelFamily (fun p : P => compactCycleProposal p.2.2.1.1 owner p.2.2.1.2 B p.2.1 (p.1 0) p.2.2.2) :=
        (borel_compactCycleProposal owner B).comp (measurable_snd.fst.prodMk
          (measurable_snd.snd.fst.prodMk (head.prodMk measurable_snd.snd.snd)))
      have retry : BorelFamily (fun p : P => compactCycleProposals p.2.2.1.1 owner p.2.2.1.2 B p.2.1 p.2.2.2
          (List.ofFn (fun j : Fin k => p.1 j.succ))) := ih.comp (tail.prodMk measurable_snd)
      have accept : BorelFamily (fun p : P × CompactSelectedCoupon n => Dialogue.ret (ι := Fin n) (some p.2)) :=
        BorelFamily.ret (measurable_option_some.comp measurable_snd)
      simp only [List.ofFn_succ,compactCycleProposals]
      apply tryFirst.bind
      convert borel_option_cases accept retry using 1
      funext p
      rcases p with ⟨_,_ | _⟩ <;> rfl
  exact borel_from_list_prod fixed

def compactCouponOwnerDialogue (owner : Fin n) (B : ℕ)
    (p : CompactCycleOwnerParams n × (Fin (cap+cap) → UnitPoint)) : Dialogue (Fin n) (Option (CompactSelectedCoupon n)) :=
  compactCycleProposals p.1.2.1.1 owner p.1.2.1.2 B p.1.1 p.1.2.2 (List.ofFn (trainingPair p.2))

theorem borel_compactCouponOwnerDialogue (owner : Fin n) (B : ℕ) :
    BorelFamily (compactCouponOwnerDialogue (cap := cap) owner B) :=
  (borel_compactCycleProposals owner B).comp (((measurable_list_ofFn cap).comp
    (measurable_pi_lambda _ fun j => (measurable_trainingPair j).comp measurable_snd)).prodMk measurable_fst)

def compactCouponOwnerMachine (owner : Fin n) (B : ℕ) (data : CompactCycleOwnerParams n) :
    TranscriptMachine (Fin n) (SeededState (cap+cap) (CompactCycleOwnerParams n)) :=
  seededMachine (borel_compactCouponOwnerDialogue owner B) data (fun _ _ => ∅) (fun _ => ∅)

def compactCouponOwnerOutput (owner : Fin n) (B : ℕ) (data : CompactCycleOwnerParams n)
    {v : Fin n → Valuation} (π : ReplyPolicy v) : RandomTape → Option (CompactSelectedCoupon n) :=
  seededOutput (borel_compactCouponOwnerDialogue (cap := cap) owner B) data
    (fun _ _ => ∅) (fun _ => ∅) π none (cap*(2*(n+1)))

theorem compactCycleProposals_all_reject {v : Fin n → Valuation} (owner : Fin n) (B : ℕ)
    (p : CompactCycleOwnerParams n) (bad : Set (UnitPoint × UnitPoint))
    (covered : ∀ seed, Dialogue.Checked v (fun result => result = none → seed ∈ bad)
      (2*(n+1)) (compactCycleProposal p.2.1.1 owner p.2.1.2 B p.1 seed p.2.2))
    (seeds : List (UnitPoint × UnitPoint)) :
    Dialogue.Checked v (fun result => result = none → ∀ seed ∈ seeds, seed ∈ bad)
      (seeds.length*(2*(n+1))) (compactCycleProposals p.2.1.1 owner p.2.1.2 B p.1 p.2.2 seeds) := by
  induction seeds with
  | nil => exact .ret (by simp)
  | cons seed rest ih =>
    simp only [compactCycleProposals,List.length_cons,Nat.add_mul,Nat.one_mul]
    rw [Nat.add_comm (rest.length*(2*(n+1)))]
    apply (covered seed).bind
    intro out first
    cases out with
    | none =>
      apply Market.checked_imp ih
      intro out checked empty u hu
      rcases List.mem_cons.mp hu with rfl | later
      · exact first rfl
      · exact checked empty _ later
    | some x => exact .ret (by simp)

theorem compactCouponOwner_failure_le {v : Fin n → Valuation} (π : ReplyPolicy v)
    (owner : Fin n) (B : ℕ) (p : CompactCycleOwnerParams n) (bad : Set (UnitPoint × UnitPoint))
    (measured : MeasurableSet bad) (covered : ∀ seed, Dialogue.Checked v (fun result => result = none → seed ∈ bad)
      (2*(n+1)) (compactCycleProposal p.2.1.1 owner p.2.1.2 B p.1 seed p.2.2)) :
    tapeLaw {tape | compactCouponOwnerOutput (cap := cap) owner B p π tape = none} ≤
      (uniformUnit.prod uniformUnit) bad ^ cap := by
  have product (tape : RandomTape) : compactCouponOwnerOutput (cap := cap) owner B p π tape = none →
      ∀ j : Fin cap, SeedMachine.tapePairs cap tape j ∈ bad := by
    have localChecked (seed : Fin (cap+cap) → UnitPoint) :=
      compactCycleProposals_all_reject owner B p bad covered (List.ofFn (trainingPair seed))
    have law := seededOutput_checked (borel_compactCouponOwnerDialogue (cap := cap) owner B)
      p (fun _ _ => ∅) (fun _ => ∅) π none tape
      (post := fun seed result => result = none → ∀ u ∈ List.ofFn (trainingPair seed), u ∈ bad)
      (fun seed => by simpa only [compactCouponOwnerDialogue, List.length_ofFn] using localChecked seed)
    intro none j
    exact law.1 none _ (List.mem_ofFn.mpr ⟨j,rfl⟩)
  let all : Set (Fin cap → UnitPoint × UnitPoint) := Set.pi Set.univ (fun _ => bad)
  have mAll : MeasurableSet all := MeasurableSet.pi (Set.to_countable _) (fun _ _ => measured)
  calc
    _ ≤ tapeLaw (SeedMachine.tapePairs cap ⁻¹' all) := measure_mono (by
      intro tape fail j _
      exact product tape fail j)
    _ = _ := by
      rw [← Measure.map_apply (SeedMachine.measurable_tapePairs cap) mAll, SeedMachine.tapePairs_law]
      simp [all, Measure.pi_pi]

end
end Cake.Cubic
