import LeanCubic.UpperBound.ProtocolDriver
import LeanCubic.UpperBound.TrialToolkit

/-!
# The last scale, step 2: outcomes, payments and the funded signed exchange

This module provides the parts of the last-scale procedure (Lemma C.5 with the Section F.5 decision
table at `E = ∅`) that every branch of that procedure ends in, together with its funded branch.
Everything is stated on a window of `[0, 1]` for an arbitrary valuation profile, so that a caller
can lift it to a recorded bank with `TrialToolkit.liftToChart`.

## Main results

* `UnitLastOutcome` and `UnitLastOutcome.Valid`: completions, continuations and divisions on lists
  of `CakeSlot`s, with the guarantees of `TrialOutcome.Valid` (`c_r = 84`, `c_gap = 19000`,
  `C_ref = 4`, at most `(1000 (k + 2))^10` unspent slots).
* `measuredExit_valid`: a recorded account whose matching meets the entrance tolerance, together with
  a set of its slots whose normalized means differ by at least `(1000k)^{-19000}`, is a valid
  measured division.
* `payFull` and `payFull_spec`: Lemma A.3 with every piece read in every measure. The payment either
  closes the designated comparisons with a positive tail, or names a part of the payment whose
  normalized value separates a buyer from the reference buyer.
* `payDiscrepancyExit_valid`, `payContinuationExit_valid`, `payGraphExit_valid`: the outcomes after a
  failed payment (a measured division on the saved account), a verified payment for designated
  edges (a continuation), and a verified payment for all edges outside a disconnected subgraph (a
  graph division).
* `fundedExchange` and `fundedExchange_spec`: the funded signed exchange of Lemma C.5. If the graph
  that survives the omission of edges of baseline forcing loss at least `ζ = g / (100k²)` is
  disconnected, the protocol pays for the omitted edges and divides. Otherwise it installs the
  exchange at the titles given by `LastScale.funded_exchange_degree_halving` and pays for the low
  readers there. Every run returns a valid outcome, and a continuation at least halves the degree of
  some title.
* `ownedLayout_valid` and `exchangeHosts_install`: the physical installation of Section C.3. Moving
  the two hosts with exchanged arms to the targets and their backups to the depot gives a valid
  layout, and its table differs from the saved one by the signed exchange up to four host-backup
  differences. These supply the installer fields of `FundedInput.Valid`.

The anchor withdrawal and its rebalancing, the completion of the working slots with the transfer
audit, and the unfunded placements are not part of this module.
-/

namespace LeanCubic.UpperBound.OracleLastStep2

open LeanCubic LeanCubic.UpperBound
open TrialToolkit.TK
open Set MeasureTheory
open scoped BigOperators

/-! ## Part A: Unit-level outcomes of the last scale -/

/-- Integral of a slot-indexed step function `f` against `v` on a list of slots. -/
noncomputable def slotStepIntegral (rem : List CakeSlot) (f : Fin rem.length → ℝ)
    (v : CakeValuation) : ℝ :=
  ∑ r : Fin rem.length, f r * v.val (rem.get r).toSet

/-- Evidence of a unit-level division on a slot list of length `L`. -/
inductive UnitEvidence (k L : ℕ)
  | graph
  | null
  | measured (Q : Fin L → ℝ) (r_range : ℝ) (i₁ i₂ : Fin k)

/-- Outcome of the last scale on a window of `[0, 1]`, with grants and banks given as lists of
`CakeSlot`s. -/
inductive UnitLastOutcome (k : ℕ)
  | completion (grants : Fin k → List CakeSlot) (M_fin : Fin k ≃ Fin k)
  | continuation (grants : Fin k → List CakeSlot) (tail : CakeSlot) (tailVal : Fin k → ℝ)
      (G' : BipOpenGraph (Fin k) (Fin k)) (newScores : Fin k → Fin k → ℝ) (M' : Fin k ≃ Fin k)
  | division (preGrants : Fin k → List CakeSlot) (rem : List CakeSlot) (remVals : Fin k → List ℝ)
      (preScores : Fin k → Fin k → ℝ) (G_div : BipOpenGraph (Fin k) (Fin k))
      (M_acct : Fin k ≃ Fin k) (refund : Fin k → Fin rem.length → ℝ) (w_star : ℝ)
      (ev : UnitEvidence k rem.length)

/-- Slot lists with pairwise disjoint slots. -/
def SlotsDisjoint (L : List CakeSlot) : Prop :=
  L.Pairwise (fun S₁ S₂ => Disjoint S₁.toSet S₂.toSet)

section Valid

variable {n k : ℕ} (V : Fin n → CakeValuation) (rd : Fin k → Fin n)

/-- Validity of unit evidence on `rem`, with residual density `1 - ∑ refund`. -/
def UnitEvidence.Valid (G_div : BipOpenGraph (Fin k) (Fin k)) (rem : List CakeSlot)
    (refund : Fin k → Fin rem.length → ℝ) : UnitEvidence k rem.length → Prop
  | .graph =>
      (∀ a : Fin k,
        0 < slotStepIntegral rem (fun r => 1 - ∑ b : Fin k, refund b r) (V (rd a))) ∧
      ¬ G_div.IsElementary
  | .null =>
      (∃ a : Fin k,
        slotStepIntegral rem (fun r => 1 - ∑ b : Fin k, refund b r) (V (rd a)) = 0) ∧
      (∃ a : Fin k,
        0 < slotStepIntegral rem (fun r => 1 - ∑ b : Fin k, refund b r) (V (rd a)))
  | .measured Q r_range i₁ i₂ =>
      (∀ a : Fin k,
        0 < slotStepIntegral rem (fun r => 1 - ∑ b : Fin k, refund b r) (V (rd a))) ∧
      (∀ r, 0 ≤ Q r ∧ Q r ≤ 1) ∧
      (1000 * (k : ℝ)) ^ (-(19000 : ℤ)) ≤ r_range ∧
      r_range ≤
        |slotStepIntegral rem (fun r => (1 - ∑ b : Fin k, refund b r) * Q r) (V (rd i₁)) /
            slotStepIntegral rem (fun r => 1 - ∑ b : Fin k, refund b r) (V (rd i₁)) -
          slotStepIntegral rem (fun r => (1 - ∑ b : Fin k, refund b r) * Q r) (V (rd i₂)) /
            slotStepIntegral rem (fun r => 1 - ∑ b : Fin k, refund b r) (V (rd i₂))|

/-- Semantic validity of a unit-level last-scale outcome on the window `bankSet`, mirroring
`TrialOutcome.Valid` with `c_r = 84`, `c_gap = 19000`, `C_ref = 4` and `C_atom = 10`. -/
def UnitLastOutcome.Valid (bankSet : Set ℝ) (G : BipOpenGraph (Fin k) (Fin k))
    (scores : Fin k → Fin k → ℝ) : UnitLastOutcome k → Prop
  | .completion grants M_fin =>
      (∀ b, SlotsDisjoint (grants b)) ∧
      (Pairwise fun b₁ b₂ : Fin k =>
        Disjoint (slotListSet (grants b₁)) (slotListSet (grants b₂))) ∧
      (⋃ b : Fin k, slotListSet (grants b)) = bankSet ∧
      G.IsPerfectMatching M_fin ∧
      (∀ a b : Fin k, (a, b) ∈ G.edges →
        scores a b + (V (rd a)).val (slotListSet (grants b)) ≤
          scores a (M_fin a) + (V (rd a)).val (slotListSet (grants (M_fin a))))
  | .continuation grants tail tailVal G' newScores M' =>
      (∀ b, SlotsDisjoint (grants b)) ∧
      (Pairwise fun b₁ b₂ : Fin k =>
        Disjoint (slotListSet (grants b₁)) (slotListSet (grants b₂))) ∧
      (∀ b, Disjoint (slotListSet (grants b)) tail.toSet) ∧
      (⋃ b : Fin k, slotListSet (grants b)) ∪ tail.toSet = bankSet ∧
      (∀ a, 0 < (V (rd a)).val tail.toSet) ∧
      (∀ a, tailVal a = (V (rd a)).val tail.toSet) ∧
      (∀ a b, (a, b) ∈ G'.edges →
        newScores a b = scores a b + (V (rd a)).val (slotListSet (grants b))) ∧
      G'.edges ⊆ G.edges ∧
      G'.numEdges < G.numEdges ∧
      G'.IsPerfectMatching M' ∧
      (∀ a, G'.rowShortfall newScores M' a ≤ tauParam k * (V (rd a)).val tail.toSet) ∧
      (∀ a b, (a, b) ∈ G.edges → (a, b) ∉ G'.edges →
        12 * (V (rd a)).val tail.toSet <
          (scores a (M' a) + (V (rd a)).val (slotListSet (grants (M' a)))) -
            (scores a b + (V (rd a)).val (slotListSet (grants b))))
  | .division preGrants rem remVals preScores G_div M_acct refund w_star ev =>
      (∀ b, SlotsDisjoint (preGrants b)) ∧
      SlotsDisjoint rem ∧
      (Pairwise fun b₁ b₂ : Fin k =>
        Disjoint (slotListSet (preGrants b₁)) (slotListSet (preGrants b₂))) ∧
      (∀ b, Disjoint (slotListSet (preGrants b)) (slotListSet rem)) ∧
      (⋃ b : Fin k, slotListSet (preGrants b)) ∪ slotListSet rem = bankSet ∧
      (∀ a, remVals a = rem.map (fun s => (V (rd a)).val s.toSet)) ∧
      (∀ a b, (a, b) ∈ G_div.edges →
        preScores a b = scores a b + (V (rd a)).val (slotListSet (preGrants b))) ∧
      G_div.edges ⊆ G.edges ∧
      (∀ a b, (a, b) ∈ G.edges → (a, b) ∉ G_div.edges →
        ∃ w, (a, w) ∈ G_div.edges ∧
          (V (rd a)).val (slotListSet rem) ≤
            (scores a w + (V (rd a)).val (slotListSet (preGrants w))) -
              (scores a b + (V (rd a)).val (slotListSet (preGrants b)))) ∧
      (∀ b r, 0 ≤ refund b r) ∧
      (1000 * (k : ℝ)) ^ (-(84 : ℤ)) ≤ w_star ∧
      (∀ r, w_star ≤ 1 - ∑ b : Fin k, refund b r) ∧
      (Finset.univ.filter (fun b : Fin k => ∃ r, refund b r ≠ 0)).card ≤ 2 * H_levels k + 4 ∧
      G_div.IsPerfectMatching M_acct ∧
      (∀ a, G_div.rowShortfall
          (fun a' b' => preScores a' b' + slotStepIntegral rem (refund b') (V (rd a')))
          M_acct a ≤
        tauParam k * slotStepIntegral rem (fun r => 1 - ∑ b : Fin k, refund b r) (V (rd a))) ∧
      UnitEvidence.Valid V rd G_div rem refund ev ∧
      rem.length ≤ (1000 * (k + 2)) ^ 10

end Valid

/-! ### Step-integral calculus on slot lists -/

lemma sum_fin_get_eq_map_sum {α : Type*} (L : List α) (g : α → ℝ) :
    ∑ r : Fin L.length, g (L.get r) = (L.map g).sum :=
  Fin.sum_univ_fun_getElem L g

lemma slotStepIntegral_const_one (v : CakeValuation) {rem : List CakeSlot}
    (hrem : SlotsDisjoint rem) :
    slotStepIntegral rem (fun _ => 1) v = v.val (slotListSet rem) := by
  unfold slotStepIntegral
  simp only [one_mul]
  rw [sum_fin_get_eq_map_sum rem (fun s => v.val s.toSet),
    val_slotListSet_eq_sum v rem hrem]

lemma slotStepIntegral_zero_refund_residual (v : CakeValuation) {k : ℕ} {rem : List CakeSlot}
    (hrem : SlotsDisjoint rem) :
    slotStepIntegral rem (fun r => 1 - ∑ _b : Fin k, (fun (_ : Fin k) (_ : Fin rem.length) =>
      (0 : ℝ)) _b r) v = v.val (slotListSet rem) := by
  simp only [Finset.sum_const_zero, sub_zero]
  exact slotStepIntegral_const_one v hrem

lemma slotStepIntegral_zero (v : CakeValuation) (rem : List CakeSlot) :
    slotStepIntegral rem (fun _ => 0) v = 0 := by
  simp [slotStepIntegral]


/-! ## Part B: The measured exit on a recorded account -/

/-- Indicator step function of a set of slot indices. -/
noncomputable def indicatorStep (rem : List CakeSlot) (S : Finset (Fin rem.length)) :
    Fin rem.length → ℝ :=
  fun r => if r ∈ S then 1 else 0

lemma slotStepIntegral_indicator (v : CakeValuation) (rem : List CakeSlot)
    (S : Finset (Fin rem.length)) :
    slotStepIntegral rem (fun r => (1 - ∑ _b : Fin k, (0 : ℝ)) * indicatorStep rem S r) v =
      ∑ r ∈ S, v.val (rem.get r).toSet := by
  unfold slotStepIntegral indicatorStep
  simp only [Finset.sum_const_zero, sub_zero, one_mul, ite_mul, zero_mul]
  rw [← Finset.sum_filter]
  congr 1
  ext r
  simp

/-- The measured exit on an account: the pre-grants stay, the recorded slots `rem` form the
unspent bank with no refunds, and the indicator of the slots `S` separates `i₁` from `i₂`. -/
noncomputable def measuredExit {k : ℕ} (preGrants : Fin k → List CakeSlot) (rem : List CakeSlot)
    (remVals : Fin k → List ℝ) (preScores : Fin k → Fin k → ℝ) (G : BipOpenGraph (Fin k) (Fin k))
    (M : Fin k ≃ Fin k) (S : Finset (Fin rem.length)) (r_range : ℝ) (i₁ i₂ : Fin k) :
    UnitLastOutcome k :=
  .division preGrants rem remVals preScores G M (fun _ _ => 0) 1
    (.measured (indicatorStep rem S) r_range i₁ i₂)

lemma inv_pow_84_le_one {k : ℕ} (hk : 1 ≤ k) : (1000 * (k : ℝ)) ^ (-(84 : ℤ)) ≤ 1 := by
  have h1 : (1 : ℝ) ≤ 1000 * (k : ℝ) := by
    have : (1 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  rw [zpow_neg]
  exact inv_le_one_of_one_le₀ (one_le_zpow₀ h1 (by norm_num))

theorem measuredExit_valid {n k : ℕ} (V : Fin n → CakeValuation) (rd : Fin k → Fin n)
    (hk : 1 ≤ k) (bankSet : Set ℝ) (G : BipOpenGraph (Fin k) (Fin k))
    (scores : Fin k → Fin k → ℝ)
    (preGrants : Fin k → List CakeSlot) (rem : List CakeSlot) (remVals : Fin k → List ℝ)
    (preScores : Fin k → Fin k → ℝ) (M : Fin k ≃ Fin k) (S : Finset (Fin rem.length))
    (r_range : ℝ) (i₁ i₂ : Fin k)
    (hpre : ∀ b, SlotsDisjoint (preGrants b)) (hrem : SlotsDisjoint rem)
    (hpw : Pairwise fun b₁ b₂ : Fin k =>
      Disjoint (slotListSet (preGrants b₁)) (slotListSet (preGrants b₂)))
    (hdisj : ∀ b, Disjoint (slotListSet (preGrants b)) (slotListSet rem))
    (hcover : (⋃ b : Fin k, slotListSet (preGrants b)) ∪ slotListSet rem = bankSet)
    (hremVals : ∀ a, remVals a = rem.map (fun s => (V (rd a)).val s.toSet))
    (hpreScores : ∀ a b, (a, b) ∈ G.edges →
      preScores a b = scores a b + (V (rd a)).val (slotListSet (preGrants b)))
    (hM : G.IsPerfectMatching M)
    (hshort : ∀ a, G.rowShortfall preScores M a ≤
      tauParam k * (V (rd a)).val (slotListSet rem))
    (hpos : ∀ a, 0 < (V (rd a)).val (slotListSet rem))
    (hr_lo : (1000 * (k : ℝ)) ^ (-(19000 : ℤ)) ≤ r_range)
    (hr_gap : r_range ≤
      |(∑ r ∈ S, (V (rd i₁)).val (rem.get r).toSet) / (V (rd i₁)).val (slotListSet rem) -
        (∑ r ∈ S, (V (rd i₂)).val (rem.get r).toSet) / (V (rd i₂)).val (slotListSet rem)|)
    (hlen : rem.length ≤ (1000 * (k + 2)) ^ 10) :
    UnitLastOutcome.Valid V rd bankSet G scores
      (measuredExit preGrants rem remVals preScores G M S r_range i₁ i₂) := by
  have hres : ∀ a, slotStepIntegral rem
      (fun r => 1 - ∑ b : Fin k, (fun (_ : Fin k) (_ : Fin rem.length) => (0 : ℝ)) b r)
      (V (rd a)) = (V (rd a)).val (slotListSet rem) :=
    fun a => slotStepIntegral_zero_refund_residual (V (rd a)) hrem
  have hzero : ∀ a, slotStepIntegral rem (fun _ => (0 : ℝ)) (V (rd a)) = 0 :=
    fun a => slotStepIntegral_zero (V (rd a)) rem
  refine ⟨hpre, hrem, hpw, hdisj, hcover, hremVals, hpreScores, subset_rfl, ?_, ?_, ?_, ?_,
    ?_, hM, ?_, ?_, hlen⟩
  · intro a b hab hnot
    exact absurd hab hnot
  · intro b r; exact le_rfl
  · exact inv_pow_84_le_one hk
  · intro r; simp
  · simp
  · intro a
    have hfun : (fun a' b' => preScores a' b' +
        slotStepIntegral rem ((fun (_ : Fin k) (_ : Fin rem.length) => (0 : ℝ)) b') (V (rd a'))) =
        preScores := by
      funext a' b'
      rw [hzero a', add_zero]
    rw [hfun, hres a]
    exact hshort a
  · refine ⟨fun a => (hres a).symm ▸ hpos a, fun r => ?_, hr_lo, ?_⟩
    · unfold indicatorStep; split_ifs <;> norm_num
    · rw [hres i₁, hres i₂, slotStepIntegral_indicator, slotStepIntegral_indicator]
      exact hr_gap


/-! ## Part C: A payment that reads every piece and keeps the whole partition -/

lemma sum_ite_lt_get_append {α : Type*} (g : α → ℝ) :
    ∀ (L₁ L₂ : List α),
      ∑ r : Fin (L₁ ++ L₂).length,
          (if r.val < L₁.length then g ((L₁ ++ L₂).get r) else 0) = (L₁.map g).sum
  | [], L₂ => by simp
  | x :: L₁, L₂ => by
      have ih := sum_ite_lt_get_append g L₁ L₂
      change ∑ r : Fin (L₁ ++ L₂).length.succ,
          (if r.val < L₁.length + 1 then g ((x :: (L₁ ++ L₂)).get r) else 0) = _
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, Fin.val_succ, List.get_cons_zero,
        Nat.succ_lt_succ_iff, List.map_cons, List.sum_cons]
      simp only [Nat.zero_lt_succ, ↓reduceIte]
      rw [← ih]
      rfl

/-- The recorded parts of a payment: a tail and one list of slots per title, each read in every
reader of `allReaders`. -/
structure PayParts (n k : ℕ) where
  vtail : ValuedSlot n
  vgrants : Fin k → List (ValuedSlot n)

namespace PayParts

variable {n k : ℕ}

def grants (P : PayParts n k) (l : Fin k) : List CakeSlot := (P.vgrants l).map ValuedSlot.slot

def tail (P : PayParts n k) : CakeSlot := P.vtail.slot

/-- Recorded value of grant `l` in reader `r`. -/
noncomputable def grantVal (P : PayParts n k) (r : Fin n) (l : Fin k) : ℝ :=
  ((P.vgrants l).map fun vs => vs.vals r).sum

/-- All slots of the payment, the tail first. -/
def allSlots (P : PayParts n k) : List CakeSlot :=
  P.tail :: (List.finRange k).flatMap P.grants

end PayParts

/-- Outcome of `payFull`. -/
inductive PayFullOutcome (n k : ℕ)
  | verified (P : PayParts n k)
  | discrepant (P : PayParts n k) (part : Option (Fin k)) (a : Fin k)

/-- The reference fraction of grant `l` in a payment with subsidies `p` and tail fraction `b`. -/
noncomputable def payRefFrac {k : ℕ} (p : Fin k → ℝ) (b : ℝ) (l : Fin k) : ℝ :=
  p l + (1 - b - ∑ l' : Fin k, p l') / (k : ℝ)

/-- **Lemma A.3 with full readings.** The reference buyer `r₀` cuts a tail of reference fraction
`b` from `runSlot` and recuts the rest of the pool into grants of reference fractions
`payRefFrac p b`; every buyer reads every slot. If every normalized reading lies within `e` of its
reference fraction, the payment is verified; otherwise the first failing part is returned. -/
noncomputable def payFull {n k : ℕ} (hk : 0 < k) (rd : Fin k → Fin n) (r₀ : Fin k)
    (runSlot : CakeSlot) (otherSlots : List CakeSlot) (poolVal : Fin k → ℝ) (runRefVal : ℝ)
    (p : Fin k → ℝ) (h τ' : ℝ) : RWTree n (PayFullOutcome n k) :=
  let refBank := poolVal r₀
  let b := paymentRefTailFrac h runRefVal refBank
  let e := paymentReadTol τ' b
  let quota : Fin k → ℝ := fun t => payRefFrac p b t * refBank
  let allReaders : Finset (Fin n) := (Finset.univ : Finset (Fin k)).image rd
  (RWTree.cut (rd r₀) runSlot.leftEnd (b * refBank) RWTree.pure).bind fun x_tail =>
    let tailSlot := runSlot.prefixAt x_tail
    (recutSlotPool (rd r₀) (runSlot.suffixAt x_tail :: otherSlots) hk quota).bind fun outSlots =>
      (evalSingleValuedSlot tailSlot allReaders).bind fun vtail =>
        (runFin k (fun l => evalValuedSlotList allReaders (outSlots l))).map fun vgrants =>
          let P : PayParts n k := ⟨vtail, vgrants⟩
          if hT : ∃ a : Fin k, e < |vtail.vals (rd a) / poolVal a - b| then
            .discrepant P none (Classical.choose hT)
          else if hG : ∃ al : Fin k × Fin k,
              e < |P.grantVal (rd al.1) al.2 / poolVal al.1 - payRefFrac p b al.2| then
            .discrepant P (some (Classical.choose hG).2) (Classical.choose hG).1
          else .verified P


namespace PayParts

variable {n k : ℕ}

/-- Physical and recording validity of payment parts carved from `runSlot :: otherSlots`. -/
def Valid (V : Fin n → CakeValuation) (rd : Fin k → Fin n) (runSlot : CakeSlot)
    (otherSlots : List CakeSlot) (P : PayParts n k) : Prop :=
  P.vtail.ValidFor V ((Finset.univ : Finset (Fin k)).image rd) ∧
  (∀ l, ∀ vs ∈ P.vgrants l, vs.ValidFor V ((Finset.univ : Finset (Fin k)).image rd)) ∧
  P.tail.toSet ⊆ runSlot.toSet ∧
  (∀ l, SlotsDisjoint (P.grants l)) ∧
  (Pairwise fun l₁ l₂ : Fin k => Disjoint (slotListSet (P.grants l₁)) (slotListSet (P.grants l₂))) ∧
  (∀ l, Disjoint (slotListSet (P.grants l)) P.tail.toSet) ∧
  (⋃ l : Fin k, slotListSet (P.grants l)) ∪ P.tail.toSet = slotListSet (runSlot :: otherSlots) ∧
  (∑ l : Fin k, (P.grants l).length) ≤ otherSlots.length + 1 + k

lemma Valid.tailVal {V : Fin n → CakeValuation} {rd : Fin k → Fin n} {runSlot : CakeSlot}
    {otherSlots : List CakeSlot} {P : PayParts n k} (hP : P.Valid V rd runSlot otherSlots)
    (a : Fin k) : P.vtail.vals (rd a) = (V (rd a)).val P.tail.toSet :=
  hP.1 (rd a) (Finset.mem_image_of_mem rd (Finset.mem_univ a))

lemma Valid.grantVal {V : Fin n → CakeValuation} {rd : Fin k → Fin n} {runSlot : CakeSlot}
    {otherSlots : List CakeSlot} {P : PayParts n k} (hP : P.Valid V rd runSlot otherSlots)
    (a l : Fin k) : P.grantVal (rd a) l = (V (rd a)).val (slotListSet (P.grants l)) := by
  unfold PayParts.grantVal
  rw [val_slotListSet_eq_sum (V (rd a)) (P.grants l) (hP.2.2.2.1 l)]
  unfold PayParts.grants
  rw [List.map_map]
  refine congrArg List.sum (List.map_congr_left fun vs hvs => ?_)
  exact hP.2.1 l vs hvs (rd a) (Finset.mem_image_of_mem rd (Finset.mem_univ a))

/-- The physical set of a part (`none` is the tail). -/
def partSet (P : PayParts n k) : Option (Fin k) → Set ℝ
  | none => P.tail.toSet
  | some l => slotListSet (P.grants l)

end PayParts

theorem payFull_spec {n k : ℕ} (V : Fin n → CakeValuation) (hk : 0 < k) (rd : Fin k → Fin n)
    (r₀ : Fin k) (runSlot : CakeSlot) (otherSlots : List CakeSlot)
    (hpw_pool : SlotsDisjoint (runSlot :: otherSlots))
    (poolVal : Fin k → ℝ) (runRefVal : ℝ)
    (hpoolVal : ∀ a, poolVal a = (V (rd a)).val (slotListSet (runSlot :: otherSlots)))
    (hpool_pos : ∀ a, 0 < poolVal a)
    (hrunRef : runRefVal = (V (rd r₀)).val runSlot.toSet) (hrun_pos : 0 < runRefVal)
    (G : BipOpenGraph (Fin k) (Fin k)) (A : Fin k → Fin k → ℝ) (M : Fin k ≃ Fin k)
    (p : Fin k → ℝ) (designated : Finset (Fin k × Fin k)) {h τ' : ℝ}
    (hM : G.IsPerfectMatching M)
    (hp_supp : G.IsSupportingSubsidy (fun i l => A i l / poolVal i) M p)
    (hp_sum : ∑ l : Fin k, p l ≤ 1 / 4)
    (hdesig_slack : ∀ i l, (i, l) ∈ designated →
      h ≤ BipOpenGraph.supportSlack (fun i' l' => A i' l' / poolVal i') M p i l)
    (hh_pos : 0 < h) (hτ'_pos : 0 < τ') :
    let b := paymentRefTailFrac h runRefVal (poolVal r₀)
    let e := paymentReadTol τ' b
    0 < b ∧ 0 < e ∧
    RWTree.Spec V
      (fun out =>
        match out with
        | .verified P =>
            P.Valid V rd runSlot otherSlots ∧
            (∀ a, 0 < (V (rd a)).val P.tail.toSet) ∧
            (∀ i l, (i, l) ∈ G.edges →
              (A i l + (V (rd i)).val (slotListSet (P.grants l))) -
                (A i (M i) + (V (rd i)).val (slotListSet (P.grants (M i)))) ≤
                τ' * (V (rd i)).val P.tail.toSet) ∧
            (∀ i l, (i, l) ∈ designated →
              30 * (V (rd i)).val P.tail.toSet <
                (A i (M i) + (V (rd i)).val (slotListSet (P.grants (M i)))) -
                  (A i l + (V (rd i)).val (slotListSet (P.grants l))))
        | .discrepant P part a =>
            P.Valid V rd runSlot otherSlots ∧
            e ≤ |(V (rd a)).val (P.partSet part) / poolVal a -
              (V (rd r₀)).val (P.partSet part) / poolVal r₀|)
      (1 + (otherSlots.length + 1 + k) + k + (otherSlots.length + 1 + k) * k)
      (payFull hk rd r₀ runSlot otherSlots poolVal runRefVal p h τ') := by
  dsimp only
  set B_set := slotListSet (runSlot :: otherSlots)
  set refBank := poolVal r₀
  set b := paymentRefTailFrac h runRefVal refBank
  set e := paymentReadTol τ' b
  set P_len := otherSlots.length + 1
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hrefBank_pos : 0 < refBank := hpool_pos r₀
  have hrun_le_bank : runRefVal ≤ refBank := by
    rw [hrunRef]
    change (V (rd r₀)).val runSlot.toSet ≤ poolVal r₀
    rw [hpoolVal r₀]
    exact (V (rd r₀)).val_mono (by dsimp [B_set]; rw [slotListSet_cons]; exact Set.subset_union_left)
  have hb_pos : 0 < b := by
    dsimp [b, paymentRefTailFrac]
    exact lt_min (lt_min (div_pos hh_pos (by norm_num)) (by norm_num))
      (div_pos (div_pos hrun_pos hrefBank_pos) zero_lt_two)
  have hb_le_h40 : b ≤ h / 40 :=
    le_trans (min_le_left _ _) (min_le_left _ _)
  have hb_le_40 : b ≤ 1 / 40 :=
    le_trans (min_le_left _ _) (min_le_right _ _)
  have hb_mul_le_run : b * refBank ≤ runRefVal := by
    have h1 : b ≤ (runRefVal / refBank) / 2 := min_le_right _ _
    have h2 : b * refBank ≤ ((runRefVal / refBank) / 2) * refBank :=
      mul_le_mul_of_nonneg_right h1 hrefBank_pos.le
    have h3 : ((runRefVal / refBank) / 2) * refBank = runRefVal / 2 := by
      field_simp [hrefBank_pos.ne']
    linarith
  have he_pos : 0 < e := by
    dsimp [e, paymentReadTol]
    have hm : 0 < min τ' 1 := lt_min hτ'_pos zero_lt_one
    positivity
  have he_le_b10 : e ≤ b / 10 := by
    dsimp [e, paymentReadTol]
    have : min τ' 1 ≤ 1 := min_le_right _ _
    nlinarith [hb_pos]
  have he_le_τb10 : e ≤ τ' * b / 10 := by
    dsimp [e, paymentReadTol]
    have : min τ' 1 ≤ τ' := min_le_left _ _
    nlinarith [hb_pos]
  refine ⟨hb_pos, he_pos, ?_⟩
  unfold payFull
  set refFrac : Fin k → ℝ := payRefFrac p b
  set quota : Fin k → ℝ := fun t => refFrac t * refBank
  have hrefFrac_nn : ∀ l, 0 ≤ refFrac l := by
    intro l
    have hp0 := hp_supp.1 l
    have hsurp : 0 < 1 - b - ∑ l' : Fin k, p l' := by linarith
    dsimp [refFrac, payRefFrac]
    exact add_nonneg hp0 (div_nonneg hsurp.le hk_pos.le)
  have hrefFrac_sum : ∑ l, refFrac l = 1 - b := by
    dsimp [refFrac, payRefFrac]
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_div_cancel₀ _ hk_pos.ne']
    ring
  have hquota_nn : ∀ t : Fin k, 0 ≤ quota t :=
    fun t => mul_nonneg (hrefFrac_nn t) hrefBank_pos.le
  have hrun_le_Icc : runRefVal ≤ (V (rd r₀)).val (Set.Icc runSlot.leftEnd 1) := by
    rw [hrunRef]
    exact (V (rd r₀)).val_mono (fun x hx => ⟨hx.1.le, hx.2.trans runSlot.hRight⟩)
  have hcut_spec : RWTree.Spec V
      (fun x_tail =>
        runSlot.leftEnd ≤ x_tail ∧ x_tail ≤ 1 ∧
        (V (rd r₀)).val (runSlot.prefixAt x_tail).toSet = b * refBank)
      1
      (RWTree.cut (rd r₀) runSlot.leftEnd (b * refBank) RWTree.pure) := by
    refine .cut runSlot.hLeft (runSlot.hLe.trans runSlot.hRight)
      (mul_pos hb_pos hrefBank_pos).le (hb_mul_le_run.trans hrun_le_Icc)
      fun x hLx hx1 hval => .pure ⟨hLx, hx1, ?_⟩
    have hclamp : runSlot.clamp x = min x runSlot.rightEnd := by
      unfold CakeSlot.clamp; exact max_eq_right (le_min hLx runSlot.hLe)
    by_cases hxR : x ≤ runSlot.rightEnd
    · have hc : runSlot.clamp x = x := by rw [hclamp, min_eq_left hxR]
      change (V (rd r₀)).val (Set.Ioc runSlot.leftEnd (runSlot.clamp x)) = b * refBank
      rw [hc, LastScale.val_Ioc_eq_val_Icc (V (rd r₀)) hLx, hval]
    · have hRx : runSlot.rightEnd ≤ x := le_of_not_ge hxR
      have hc : runSlot.clamp x = runSlot.rightEnd := by rw [hclamp, min_eq_right hRx]
      change (V (rd r₀)).val (Set.Ioc runSlot.leftEnd (runSlot.clamp x)) = b * refBank
      rw [hc]
      apply le_antisymm _ (hrunRef ▸ hb_mul_le_run)
      rw [← hval, ← LastScale.val_Ioc_eq_val_Icc (V (rd r₀)) hLx]
      exact (V (rd r₀)).val_mono (Set.Ioc_subset_Ioc le_rfl hRx)
  refine (hcut_spec.bind (q₂ := (P_len + k) + k + (P_len + k) * k)
    fun x_tail ⟨_, _, htail_ref⟩ => ?_).mono_budget (by omega)
  set tailSlot := runSlot.prefixAt x_tail
  set remRun := runSlot.suffixAt x_tail
  set remPool : List CakeSlot := remRun :: otherSlots
  obtain ⟨hdisj_run_other, hpw_other⟩ := List.pairwise_cons.mp hpw_pool
  have hPR_disj : Disjoint tailSlot.toSet remRun.toSet :=
    cakeSlot_prefix_suffix_disjoint runSlot x_tail
  have hPR_union : tailSlot.toSet ∪ remRun.toSet = runSlot.toSet :=
    cakeSlot_prefix_suffix_union runSlot x_tail
  have htail_sub_run : tailSlot.toSet ⊆ runSlot.toSet := by
    rw [← hPR_union]; exact Set.subset_union_left
  have hrem_sub_run : remRun.toSet ⊆ runSlot.toSet := by
    rw [← hPR_union]; exact Set.subset_union_right
  have hpw_remPool : remPool.Pairwise (fun S₁ S₂ => Disjoint S₁.toSet S₂.toSet) :=
    List.pairwise_cons.mpr ⟨fun T hT => (hdisj_run_other T hT).mono_left hrem_sub_run, hpw_other⟩
  have hdisj_rem_tail : Disjoint (slotListSet remPool) tailSlot.toSet := by
    rw [slotListSet_cons]
    refine Disjoint.union_left hPR_disj.symm ?_
    rw [Set.disjoint_left]
    intro y hyO hyT
    simp only [slotListSet, Set.mem_iUnion] at hyO
    rcases hyO with ⟨S, hS, hyS⟩
    exact Set.disjoint_left.mp ((hdisj_run_other S hS).mono_left htail_sub_run) hyT hyS
  have hunion_rem_tail : slotListSet remPool ∪ tailSlot.toSet = B_set := by
    dsimp [B_set, remPool]
    rw [slotListSet_cons, slotListSet_cons, Set.union_right_comm, Set.union_comm remRun.toSet,
      hPR_union]
  have hremPool_ref : (V (rd r₀)).val (slotListSet remPool) = (1 - b) * refBank := by
    have hu : (V (rd r₀)).val (slotListSet remPool) + (V (rd r₀)).val tailSlot.toSet =
        refBank := by
      rw [← (V (rd r₀)).val_union_disjoint hdisj_rem_tail tailSlot.measurableSet,
        hunion_rem_tail]
      exact (hpoolVal r₀).symm
    linarith
  have hquota_sum : ∑ t : Fin k, quota t = (V (rd r₀)).val (slotListSet remPool) := by
    dsimp [quota]
    rw [← Finset.sum_mul, hrefFrac_sum, hremPool_ref]
  have hrem_len : remPool.length = P_len := rfl
  have hrecut := recutSlotPool_spec V (rd r₀) remPool hpw_remPool hk quota hquota_nn hquota_sum
  rw [hrem_len] at hrecut
  refine (hrecut.bind (q₂ := k + (P_len + k) * k)
    fun outSlots ⟨hpw_out_each, hpw_out_cross, hunion_out, hval_out, hlen_out⟩ => ?_).mono_budget
    (by omega)
  set allReaders : Finset (Fin n) := (Finset.univ : Finset (Fin k)).image rd
  have hallR_card : allReaders.card ≤ k := by
    calc allReaders.card ≤ (Finset.univ : Finset (Fin k)).card := Finset.card_image_le
      _ = k := by rw [Finset.card_univ, Fintype.card_fin]
  have hlen_sum : ∑ t : Fin k, (outSlots t).length ≤ P_len + k := by
    have h1 : ∀ t : Fin k, (outSlots t).length ≤ ((outSlots t).length - 1) + 1 := fun t => by
      omega
    calc ∑ t : Fin k, (outSlots t).length ≤ ∑ t : Fin k, (((outSlots t).length - 1) + 1) :=
          Finset.sum_le_sum fun t _ => h1 t
      _ = (∑ t : Fin k, ((outSlots t).length - 1)) + k := by
          rw [Finset.sum_add_distrib]; simp
      _ ≤ P_len + k := by omega
  refine ((evalSingleValuedSlot_spec V tailSlot allReaders).mono_budget hallR_card).bind
    (q₂ := (P_len + k) * k) fun vtail ⟨hvtail_slot, hvtail_valid⟩ => ?_
  have hgrants_bud : (∑ l : Fin k, (outSlots l).length * allReaders.card) ≤ (P_len + k) * k := by
    calc (∑ l : Fin k, (outSlots l).length * allReaders.card)
        ≤ ∑ l : Fin k, (outSlots l).length * k :=
          Finset.sum_le_sum fun l _ => Nat.mul_le_mul_left _ hallR_card
      _ = (∑ l : Fin k, (outSlots l).length) * k := by rw [Finset.sum_mul]
      _ ≤ (P_len + k) * k := Nat.mul_le_mul_right _ hlen_sum
  have hev := (spec_runFin (V := V) k
    (fun l out => out.map ValuedSlot.slot = outSlots l ∧ ∀ vs ∈ out, vs.ValidFor V allReaders)
    (fun l => (outSlots l).length * allReaders.card)
    (fun l => evalValuedSlotList allReaders (outSlots l))
    (fun l => evalValuedSlotList_spec V allReaders (outSlots l))).mono_budget hgrants_bud
  refine hev.map fun vgrants hvgrants => ?_
  set P : PayParts n k := ⟨vtail, vgrants⟩
  have hgr : ∀ l, P.grants l = outSlots l := fun l => (hvgrants l).1
  have htl : P.tail = tailSlot := hvtail_slot
  have hPvalid : P.Valid V rd runSlot otherSlots := by
    refine ⟨hvtail_valid, fun l => (hvgrants l).2, ?_, fun l => ?_, ?_, fun l => ?_, ?_, ?_⟩
    · rw [htl]; exact htail_sub_run
    · rw [hgr]; exact hpw_out_each l
    · intro l₁ l₂ hne; rw [hgr, hgr]; exact hpw_out_cross hne
    · rw [hgr, htl]
      exact hdisj_rem_tail.mono_left
        (by rw [← hunion_out]; exact Set.subset_iUnion (fun l' => slotListSet (outSlots l')) l)
    · simp only [hgr, htl]
      rw [hunion_out, hunion_rem_tail]
    · simp only [hgr]; exact hlen_sum
  have htailVal_eq : ∀ a, P.vtail.vals (rd a) = (V (rd a)).val tailSlot.toSet := by
    intro a; rw [hPvalid.tailVal a, htl]
  have hgrantVal_eq : ∀ a l, P.grantVal (rd a) l = (V (rd a)).val (slotListSet (outSlots l)) := by
    intro a l; rw [hPvalid.grantVal a l, hgr]
  have href_grant_val : ∀ l, (V (rd r₀)).val (slotListSet (outSlots l)) = refFrac l * refBank :=
    fun l => hval_out l
  dsimp only
  split_ifs with hFailTail hFailG
  · set a_bad := Classical.choose hFailTail
    have hbad : e < |vtail.vals (rd a_bad) / poolVal a_bad - b| := Classical.choose_spec hFailTail
    refine ⟨hPvalid, ?_⟩
    change e ≤ |(V (rd a_bad)).val P.tail.toSet / poolVal a_bad -
      (V (rd r₀)).val P.tail.toSet / poolVal r₀|
    rw [htl, htail_ref, ← htailVal_eq a_bad]
    have : b * refBank / poolVal r₀ = b := mul_div_cancel_right₀ b hrefBank_pos.ne'
    rw [this]; exact hbad.le
  · set al := Classical.choose hFailG
    have hbad : e < |P.grantVal (rd al.1) al.2 / poolVal al.1 - payRefFrac p b al.2| :=
      Classical.choose_spec hFailG
    refine ⟨hPvalid, ?_⟩
    change e ≤ |(V (rd al.1)).val (slotListSet (P.grants al.2)) / poolVal al.1 -
      (V (rd r₀)).val (slotListSet (P.grants al.2)) / poolVal r₀|
    rw [hgr, href_grant_val, ← hgrantVal_eq al.1 al.2]
    have : refFrac al.2 * refBank / poolVal r₀ = refFrac al.2 :=
      mul_div_cancel_right₀ _ hrefBank_pos.ne'
    rw [this]; exact hbad.le
  · have htail_pass : ∀ a, |(V (rd a)).val tailSlot.toSet / poolVal a - b| ≤ e := by
      intro a; by_contra hgt
      exact hFailTail ⟨a, by rw [htailVal_eq a]; exact lt_of_not_ge hgt⟩
    have hgrant_pass : ∀ a l,
        |(V (rd a)).val (slotListSet (outSlots l)) / poolVal a - refFrac l| ≤ e := by
      intro a l; by_contra hgt
      exact hFailG ⟨(a, l), by rw [hgrantVal_eq a l]; exact lt_of_not_ge hgt⟩
    have htail_bounds : ∀ i,
        (9 / 10 : ℝ) * b * poolVal i ≤ (V (rd i)).val tailSlot.toSet ∧
        (V (rd i)).val tailSlot.toSet ≤ (11 / 10 : ℝ) * b * poolVal i := by
      intro i
      have hbi_pos : 0 < poolVal i := hpool_pos i
      obtain ⟨hlo, hhi⟩ := abs_le.mp (htail_pass i)
      have h1 : (b - e) * poolVal i ≤ (V (rd i)).val tailSlot.toSet := by
        have := mul_le_mul_of_nonneg_right
          (by linarith : b - e ≤ (V (rd i)).val tailSlot.toSet / poolVal i) hbi_pos.le
        rwa [div_mul_cancel₀ _ hbi_pos.ne'] at this
      have h2 : (V (rd i)).val tailSlot.toSet ≤ (b + e) * poolVal i := by
        have := mul_le_mul_of_nonneg_right
          (by linarith : (V (rd i)).val tailSlot.toSet / poolVal i ≤ b + e) hbi_pos.le
        rwa [div_mul_cancel₀ _ hbi_pos.ne'] at this
      have hlo_coef : (9 / 10 : ℝ) * b ≤ b - e := by linarith [he_le_b10]
      have hhi_coef : b + e ≤ (11 / 10 : ℝ) * b := by linarith [he_le_b10]
      exact ⟨(mul_le_mul_of_nonneg_right hlo_coef hbi_pos.le).trans h1,
        h2.trans (mul_le_mul_of_nonneg_right hhi_coef hbi_pos.le)⟩
    refine ⟨hPvalid, fun i => ?_, ?_, ?_⟩
    · rw [htl]
      exact lt_of_lt_of_le (mul_pos (mul_pos (by norm_num) hb_pos) (hpool_pos i))
        (htail_bounds i).1
    · intro i l hil
      rw [hgr, hgr, htl]
      have hiM : (i, M i) ∈ G.edges := hM i
      have hbi_pos : 0 < poolVal i := hpool_pos i
      have hsupp_il : A i l / poolVal i + refFrac l ≤ A i (M i) / poolVal i + refFrac (M i) := by
        have hs := hp_supp.2 i l hil
        dsimp [refFrac, payRefFrac]; linarith
      have herr_l := (abs_le.mp (hgrant_pass i l)).2
      have herr_M := (abs_le.mp (hgrant_pass i (M i))).1
      have hdiv_le :
          ((A i l + (V (rd i)).val (slotListSet (outSlots l))) -
            (A i (M i) + (V (rd i)).val (slotListSet (outSlots (M i))))) / poolVal i ≤ 2 * e := by
        have hrew : ((A i l + (V (rd i)).val (slotListSet (outSlots l))) -
            (A i (M i) + (V (rd i)).val (slotListSet (outSlots (M i))))) / poolVal i =
            (A i l / poolVal i + (V (rd i)).val (slotListSet (outSlots l)) / poolVal i) -
            (A i (M i) / poolVal i +
              (V (rd i)).val (slotListSet (outSlots (M i))) / poolVal i) := by
          field_simp [hbi_pos.ne']
        rw [hrew]; linarith
      have hmul_le :
          (A i l + (V (rd i)).val (slotListSet (outSlots l))) -
            (A i (M i) + (V (rd i)).val (slotListSet (outSlots (M i)))) ≤ 2 * e * poolVal i := by
        have := mul_le_mul_of_nonneg_right hdiv_le hbi_pos.le
        rwa [div_mul_cancel₀ _ hbi_pos.ne'] at this
      have htail_lo := (htail_bounds i).1
      have hcoef : 2 * e ≤ τ' * ((9 / 10 : ℝ) * b) := by
        have hτb_pos : 0 < τ' * b := mul_pos hτ'_pos hb_pos
        linarith [he_le_τb10]
      calc (A i l + (V (rd i)).val (slotListSet (outSlots l))) -
            (A i (M i) + (V (rd i)).val (slotListSet (outSlots (M i))))
          ≤ 2 * e * poolVal i := hmul_le
        _ ≤ (τ' * ((9 / 10 : ℝ) * b)) * poolVal i :=
            mul_le_mul_of_nonneg_right hcoef hbi_pos.le
        _ = τ' * ((9 / 10 : ℝ) * b * poolVal i) := by ring
        _ ≤ τ' * (V (rd i)).val tailSlot.toSet :=
            mul_le_mul_of_nonneg_left htail_lo hτ'_pos.le
    · intro i l hil_des
      rw [hgr, hgr, htl]
      have hbi_pos : 0 < poolVal i := hpool_pos i
      have hslack : h ≤ (A i (M i) / poolVal i + refFrac (M i)) -
          (A i l / poolVal i + refFrac l) := by
        have hs := hdesig_slack i l hil_des
        unfold BipOpenGraph.supportSlack at hs
        dsimp [refFrac, payRefFrac]; linarith
      have herr_l := (abs_le.mp (hgrant_pass i l)).2
      have herr_M := (abs_le.mp (hgrant_pass i (M i))).1
      have hdiv_ge :
          h - 2 * e ≤
            ((A i (M i) + (V (rd i)).val (slotListSet (outSlots (M i)))) -
              (A i l + (V (rd i)).val (slotListSet (outSlots l)))) / poolVal i := by
        have hrew : ((A i (M i) + (V (rd i)).val (slotListSet (outSlots (M i)))) -
            (A i l + (V (rd i)).val (slotListSet (outSlots l)))) / poolVal i =
            (A i (M i) / poolVal i +
              (V (rd i)).val (slotListSet (outSlots (M i))) / poolVal i) -
            (A i l / poolVal i + (V (rd i)).val (slotListSet (outSlots l)) / poolVal i) := by
          field_simp [hbi_pos.ne']
        rw [hrew]; linarith
      have hmul_ge :
          (h - 2 * e) * poolVal i ≤
            (A i (M i) + (V (rd i)).val (slotListSet (outSlots (M i)))) -
              (A i l + (V (rd i)).val (slotListSet (outSlots l))) := by
        have := mul_le_mul_of_nonneg_right hdiv_ge hbi_pos.le
        rwa [div_mul_cancel₀ _ hbi_pos.ne'] at this
      have htail_hi := (htail_bounds i).2
      have hcoef : (33 : ℝ) * b < h - 2 * e := by
        linarith [hb_le_h40, he_le_b10, hb_pos]
      calc 30 * (V (rd i)).val tailSlot.toSet
          ≤ 30 * ((11 / 10 : ℝ) * b * poolVal i) :=
            mul_le_mul_of_nonneg_left htail_hi (by norm_num)
        _ = (33 : ℝ) * b * poolVal i := by ring
        _ < (h - 2 * e) * poolVal i :=
            mul_lt_mul_of_pos_right hcoef hbi_pos
        _ ≤ (A i (M i) + (V (rd i)).val (slotListSet (outSlots (M i)))) -
              (A i l + (V (rd i)).val (slotListSet (outSlots l))) := hmul_ge


/-! ## Part D: Exits built from a payment -/

section ListPlumbing

lemma slotListSet_flatMap {α : Type*} (f : α → List CakeSlot) :
    ∀ (L : List α), slotListSet (L.flatMap f) = ⋃ x ∈ L, slotListSet (f x)
  | [] => by simp
  | x :: L => by
      rw [List.flatMap_cons, slotListSet_append, slotListSet_flatMap f L]
      ext y; simp

lemma slotsDisjoint_append {L₁ L₂ : List CakeSlot} (h₁ : SlotsDisjoint L₁) (h₂ : SlotsDisjoint L₂)
    (h12 : Disjoint (slotListSet L₁) (slotListSet L₂)) : SlotsDisjoint (L₁ ++ L₂) := by
  refine List.pairwise_append.mpr ⟨h₁, h₂, fun S hS T hT => ?_⟩
  refine h12.mono ?_ ?_
  · intro x hx; simp only [slotListSet, Set.mem_iUnion]; exact ⟨S, hS, hx⟩
  · intro x hx; simp only [slotListSet, Set.mem_iUnion]; exact ⟨T, hT, hx⟩

lemma slotsDisjoint_cons {S : CakeSlot} {L : List CakeSlot} (hL : SlotsDisjoint L)
    (hS : Disjoint S.toSet (slotListSet L)) : SlotsDisjoint (S :: L) := by
  refine List.pairwise_cons.mpr ⟨fun T hT => hS.mono_right ?_, hL⟩
  intro x hx; simp only [slotListSet, Set.mem_iUnion]; exact ⟨T, hT, hx⟩

lemma slotsDisjoint_flatMap {α : Type*} (f : α → List CakeSlot) (hf : ∀ x, SlotsDisjoint (f x)) :
    ∀ (L : List α), L.Nodup →
      (∀ x ∈ L, ∀ y ∈ L, x ≠ y → Disjoint (slotListSet (f x)) (slotListSet (f y))) →
      SlotsDisjoint (L.flatMap f)
  | [], _, _ => List.Pairwise.nil
  | x :: L, hnd, hcross => by
      rw [List.flatMap_cons]
      obtain ⟨hxL, hndL⟩ := List.nodup_cons.mp hnd
      refine slotsDisjoint_append (hf x) (slotsDisjoint_flatMap f hf L hndL
        (fun a ha b hb hab => hcross a (List.mem_cons_of_mem x ha) b (List.mem_cons_of_mem x hb) hab))
        ?_
      rw [slotListSet_flatMap]
      rw [Set.disjoint_iUnion₂_right]
      intro y hy
      exact hcross x List.mem_cons_self y (List.mem_cons_of_mem x hy)
        (fun h => hxL (h ▸ hy))

end ListPlumbing

namespace PayParts

variable {n k : ℕ}

/-- The other titles' grants, flattened. -/
def restOf (P : PayParts n k) (l : Fin k) : List (ValuedSlot n) :=
  ((List.finRange k).filter (fun l' => l' ≠ l)).flatMap P.vgrants

/-- All grants flattened. -/
def allGrants (P : PayParts n k) : List (ValuedSlot n) :=
  (List.finRange k).flatMap P.vgrants

/-- The recorded slots of a part (`none` is the tail). -/
def partVS (P : PayParts n k) : Option (Fin k) → List (ValuedSlot n)
  | none => [P.vtail]
  | some l => P.vgrants l

/-- The recorded slots outside a part. -/
def restVS (P : PayParts n k) : Option (Fin k) → List (ValuedSlot n)
  | none => P.allGrants
  | some l => P.vtail :: P.restOf l

lemma map_slot_flatMap (f : Fin k → List (ValuedSlot n)) (L : List (Fin k)) :
    (L.flatMap f).map ValuedSlot.slot = L.flatMap (fun l => (f l).map ValuedSlot.slot) := by
  induction L with
  | nil => rfl
  | cons x L ih => simp [List.flatMap_cons, List.map_append, ih]

lemma Valid.split {V : Fin n → CakeValuation} {rd : Fin k → Fin n} {runSlot : CakeSlot}
    {otherSlots : List CakeSlot} {P : PayParts n k} (hP : P.Valid V rd runSlot otherSlots)
    (part : Option (Fin k)) :
    SlotsDisjoint ((P.partVS part).map ValuedSlot.slot) ∧
    SlotsDisjoint ((P.restVS part).map ValuedSlot.slot) ∧
    Disjoint (slotListSet ((P.partVS part).map ValuedSlot.slot))
      (slotListSet ((P.restVS part).map ValuedSlot.slot)) ∧
    slotListSet ((P.partVS part).map ValuedSlot.slot) = P.partSet part ∧
    slotListSet ((P.partVS part).map ValuedSlot.slot) ∪
      slotListSet ((P.restVS part).map ValuedSlot.slot) = slotListSet (runSlot :: otherSlots) ∧
    (∀ vs ∈ P.partVS part ++ P.restVS part,
      vs.ValidFor V ((Finset.univ : Finset (Fin k)).image rd)) := by
  obtain ⟨htailV, hgrV, _, hgdisj, hgcross, hgtail, hunion, _⟩ := hP
  have hgr_def : ∀ l, (P.vgrants l).map ValuedSlot.slot = P.grants l := fun l => rfl
  -- flattened grants over a nodup list of titles
  have hflat : ∀ (L : List (Fin k)), L.Nodup →
      SlotsDisjoint ((L.flatMap P.vgrants).map ValuedSlot.slot) ∧
      slotListSet ((L.flatMap P.vgrants).map ValuedSlot.slot) = ⋃ l ∈ L, slotListSet (P.grants l) := by
    intro L hL
    rw [map_slot_flatMap]
    refine ⟨slotsDisjoint_flatMap _ (fun l => hgdisj l) L hL
      (fun x _ y _ hxy => hgcross hxy), ?_⟩
    rw [slotListSet_flatMap]
    rfl
  have hall := hflat (List.finRange k) (List.nodup_finRange k)
  have hall_set : slotListSet (P.allGrants.map ValuedSlot.slot) = ⋃ l, slotListSet (P.grants l) := by
    rw [allGrants, hall.2]; ext y; simp
  have htail_disj_all : Disjoint P.tail.toSet (⋃ l, slotListSet (P.grants l)) := by
    rw [Set.disjoint_iUnion_right]; exact fun l => (hgtail l).symm
  have hvalid_all : ∀ vs ∈ P.allGrants, vs.ValidFor V ((Finset.univ : Finset (Fin k)).image rd) := by
    intro vs hvs
    obtain ⟨l, _, hl⟩ := List.mem_flatMap.mp hvs
    exact hgrV l vs hl
  cases part with
  | none =>
      refine ⟨List.pairwise_singleton _ _, hall.1, ?_, ?_, ?_, ?_⟩
      · change Disjoint (slotListSet [P.tail]) _
        rw [slotListSet_singleton]
        change Disjoint P.tail.toSet (slotListSet (P.allGrants.map ValuedSlot.slot))
        rw [hall_set]; exact htail_disj_all
      · change slotListSet [P.tail] = P.tail.toSet
        exact slotListSet_singleton _
      · change slotListSet [P.tail] ∪ slotListSet (P.allGrants.map ValuedSlot.slot) = _
        rw [slotListSet_singleton, hall_set, Set.union_comm]; exact hunion
      · intro vs hvs
        rcases List.mem_append.mp hvs with h1 | h2
        · rw [List.mem_singleton.mp h1]; exact htailV
        · exact hvalid_all vs h2
  | some l =>
      have hrest := hflat ((List.finRange k).filter (fun l' => l' ≠ l))
        ((List.nodup_finRange k).filter _)
      have hrest_set : slotListSet ((P.restOf l).map ValuedSlot.slot) =
          ⋃ l' ∈ (List.finRange k).filter (fun l' => l' ≠ l), slotListSet (P.grants l') := by
        rw [restOf, hrest.2]
      have hrest_set' : slotListSet ((P.restOf l).map ValuedSlot.slot) =
          ⋃ (l' : Fin k) (_ : l' ≠ l), slotListSet (P.grants l') := by
        rw [hrest_set]; ext y; simp
      have hrestVS : (P.restVS (some l)).map ValuedSlot.slot =
          P.tail :: (P.restOf l).map ValuedSlot.slot := rfl
      have hpartVS : (P.partVS (some l)).map ValuedSlot.slot = P.grants l := rfl
      have htail_disj_rest : Disjoint P.tail.toSet (slotListSet ((P.restOf l).map ValuedSlot.slot)) := by
        rw [hrest_set', Set.disjoint_iUnion₂_right]
        exact fun l' _ => (hgtail l').symm
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hpartVS]; exact hgdisj l
      · rw [hrestVS]; exact slotsDisjoint_cons hrest.1 htail_disj_rest
      · rw [hpartVS, hrestVS, slotListSet_cons]
        refine Disjoint.union_right (hgtail l) ?_
        rw [hrest_set', Set.disjoint_iUnion₂_right]
        exact fun l' hl' => hgcross (Ne.symm hl')
      · rw [hpartVS]; rfl
      · rw [hpartVS, hrestVS, slotListSet_cons, hrest_set', ← hunion]
        ext y
        simp only [Set.mem_union, Set.mem_iUnion]
        constructor
        · rintro (hy | hy | ⟨l', _, hy⟩)
          · exact Or.inl ⟨l, hy⟩
          · exact Or.inr hy
          · exact Or.inl ⟨l', hy⟩
        · rintro (⟨l', hy⟩ | hy)
          · by_cases hl' : l' = l
            · subst hl'; exact Or.inl hy
            · exact Or.inr (Or.inr ⟨l', hl', hy⟩)
          · exact Or.inr (Or.inl hy)
      · intro vs hvs
        rcases List.mem_append.mp hvs with h1 | h2
        · exact hgrV l vs h1
        · rcases List.mem_cons.mp h2 with h3 | h4
          · rw [h3]; exact htailV
          · obtain ⟨l', _, hl'⟩ := List.mem_flatMap.mp h4
            exact hgrV l' vs hl'

lemma length_partVS_add_restVS (P : PayParts n k) (part : Option (Fin k)) :
    (P.partVS part).length + (P.restVS part).length = 1 + ∑ l : Fin k, (P.vgrants l).length := by
  have hall : P.allGrants.length = ∑ l : Fin k, (P.vgrants l).length := by
    rw [allGrants, List.length_flatMap, Fin.sum_univ_def]
  cases part with
  | none =>
      change 1 + P.allGrants.length = _
      rw [hall]
  | some l =>
      change (P.vgrants l).length + ((P.restOf l).length + 1) = _
      have hrest : (P.restOf l).length + (P.vgrants l).length =
          ∑ l' : Fin k, (P.vgrants l').length := by
        rw [restOf, List.length_flatMap,
          ← List.sum_toFinset _ ((List.nodup_finRange k).filter _)]
        have : ((List.finRange k).filter (fun l' => l' ≠ l)).toFinset = Finset.univ.erase l := by
          ext x; simp
        rw [this, Finset.sum_erase_add _ _ (Finset.mem_univ l)]
      omega

end PayParts


/-- Title holdings outside the paying bank, each read by every buyer. -/
structure HoldLayout (k : ℕ) where
  hold : Fin k → List CakeSlot
  tbl : Fin k → Fin k → ℝ

/-- Validity of a holding layout covering `outside`. -/
def HoldLayout.Valid {n k : ℕ} (V : Fin n → CakeValuation) (rd : Fin k → Fin n)
    (outside : Set ℝ) (L : HoldLayout k) : Prop :=
  (∀ t, SlotsDisjoint (L.hold t)) ∧
  (Pairwise fun t₁ t₂ : Fin k => Disjoint (slotListSet (L.hold t₁)) (slotListSet (L.hold t₂))) ∧
  (⋃ t : Fin k, slotListSet (L.hold t)) = outside ∧
  (∀ a t, L.tbl a t = (V (rd a)).val (slotListSet (L.hold t)))

lemma HoldLayout.Valid.hold_subset {n k : ℕ} {V : Fin n → CakeValuation} {rd : Fin k → Fin n}
    {outside : Set ℝ} {L : HoldLayout k} (hL : L.Valid V rd outside) (t : Fin k) :
    slotListSet (L.hold t) ⊆ outside := by
  rw [← hL.2.2.1]; exact Set.subset_iUnion (fun t' => slotListSet (L.hold t')) t

/-- The measured exit after a failed payment: the saved holdings stay, the payment's recorded
slots (failing part first) form the unspent bank, and the failing part separates `a` from `r₀`. -/
noncomputable def payDiscrepancyExit {n k : ℕ} (rd : Fin k → Fin n) (r₀ : Fin k)
    (L₀ : HoldLayout k) (scores : Fin k → Fin k → ℝ) (G : BipOpenGraph (Fin k) (Fin k))
    (M₀ : Fin k ≃ Fin k) (P : PayParts n k) (part : Option (Fin k)) (a : Fin k) (e : ℝ) :
    UnitLastOutcome k :=
  measuredExit L₀.hold ((P.partVS part).map ValuedSlot.slot ++ (P.restVS part).map ValuedSlot.slot)
    (fun a' => (P.partVS part ++ P.restVS part).map fun vs => vs.vals (rd a'))
    (fun a' t => scores a' t + L₀.tbl a' t) G M₀
    (Finset.univ.filter fun r => r.val < ((P.partVS part).map ValuedSlot.slot).length) e a r₀

theorem payDiscrepancyExit_valid {n k : ℕ} (V : Fin n → CakeValuation) (rd : Fin k → Fin n)
    (hk : 1 ≤ k) (r₀ : Fin k) (bankSet outside : Set ℝ) (runSlot : CakeSlot)
    (otherSlots : List CakeSlot)
    (hout_disj : Disjoint outside (slotListSet (runSlot :: otherSlots)))
    (hout_cover : outside ∪ slotListSet (runSlot :: otherSlots) = bankSet)
    (L₀ : HoldLayout k) (hL₀ : L₀.Valid V rd outside)
    (scores : Fin k → Fin k → ℝ) (G : BipOpenGraph (Fin k) (Fin k)) (M₀ : Fin k ≃ Fin k)
    (hM₀ : G.IsPerfectMatching M₀)
    (poolVal : Fin k → ℝ)
    (hpoolVal : ∀ a, poolVal a = (V (rd a)).val (slotListSet (runSlot :: otherSlots)))
    (hpool_pos : ∀ a, 0 < poolVal a)
    (hshort : ∀ a, G.rowShortfall (fun a' t => scores a' t + L₀.tbl a' t) M₀ a ≤
      tauParam k * poolVal a)
    (P : PayParts n k) (hP : P.Valid V rd runSlot otherSlots) (part : Option (Fin k)) (a : Fin k)
    {e : ℝ} (he_lo : (1000 * (k : ℝ)) ^ (-(19000 : ℤ)) ≤ e)
    (hgap : e ≤ |(V (rd a)).val (P.partSet part) / poolVal a -
      (V (rd r₀)).val (P.partSet part) / poolVal r₀|)
    (hlen : 1 + (otherSlots.length + 1 + k) ≤ (1000 * (k + 2)) ^ 10) :
    UnitLastOutcome.Valid V rd bankSet G scores
      (payDiscrepancyExit rd r₀ L₀ scores G M₀ P part a e) := by
  obtain ⟨hpart_d, hrest_d, hpr_d, hpart_set, hpr_union, hvalid⟩ := hP.split part
  set partS := (P.partVS part).map ValuedSlot.slot
  set restS := (P.restVS part).map ValuedSlot.slot
  have hrem_set : slotListSet (partS ++ restS) = slotListSet (runSlot :: otherSlots) := by
    rw [slotListSet_append]; exact hpr_union
  have hrem_val : ∀ a', (V (rd a')).val (slotListSet (partS ++ restS)) = poolVal a' := by
    intro a'; rw [hrem_set, hpoolVal]
  have hS_sum : ∀ a', ∑ r ∈ (Finset.univ.filter fun r : Fin (partS ++ restS).length =>
        r.val < partS.length), (V (rd a')).val ((partS ++ restS).get r).toSet =
      (V (rd a')).val (P.partSet part) := by
    intro a'
    rw [Finset.sum_filter, sum_ite_lt_get_append (fun s => (V (rd a')).val s.toSet) partS restS,
      ← val_slotListSet_eq_sum (V (rd a')) partS hpart_d, hpart_set]
  refine measuredExit_valid V rd hk bankSet G scores L₀.hold (partS ++ restS) _ _ M₀ _ e a r₀
    hL₀.1 (slotsDisjoint_append hpart_d hrest_d hpr_d) hL₀.2.1 ?_ ?_ ?_ ?_ hM₀ ?_ ?_ he_lo ?_ ?_
  · intro b
    rw [hrem_set]
    exact hout_disj.mono_left (hL₀.hold_subset b)
  · rw [hrem_set, hL₀.2.2.1]; exact hout_cover
  · intro a'
    rw [List.map_append, List.map_append, List.map_map, List.map_map]
    have hcongr : ∀ (L : List (ValuedSlot n)), (∀ vs ∈ L,
        vs.ValidFor V ((Finset.univ : Finset (Fin k)).image rd)) →
        L.map (fun vs => vs.vals (rd a')) =
          L.map ((fun s => (V (rd a')).val s.toSet) ∘ ValuedSlot.slot) := by
      intro L hL
      refine List.map_congr_left fun vs hvs => ?_
      exact hL vs hvs (rd a') (Finset.mem_image_of_mem rd (Finset.mem_univ a'))
    rw [hcongr _ (fun vs hvs => hvalid vs (List.mem_append_left _ hvs)),
      hcongr _ (fun vs hvs => hvalid vs (List.mem_append_right _ hvs))]
  · intro a' b _
    rw [hL₀.2.2.2 a' b]
  · intro a'
    rw [hrem_val]; exact hshort a'
  · intro a'
    rw [hrem_val]; exact hpool_pos a'
  · rw [hS_sum, hS_sum, hrem_val, hrem_val]; exact hgap
  · rw [List.length_append]
    have h1 := P.length_partVS_add_restVS part
    have h2 : ∑ l : Fin k, (P.vgrants l).length ≤ otherSlots.length + 1 + k := by
      have := hP.2.2.2.2.2.2.2
      simpa [PayParts.grants] using this
    simp only [partS, restS, List.length_map]
    omega


lemma rowShortfall_le_of_forall {k : ℕ} {G : BipOpenGraph (Fin k) (Fin k)}
    (A : Fin k → Fin k → ℝ) (M : Fin k ≃ Fin k) (a : Fin k) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ l, (a, l) ∈ G.edges → A a l - A a (M a) ≤ c) :
    G.rowShortfall A M a ≤ c := by
  unfold BipOpenGraph.rowShortfall
  split_ifs with hne
  · exact Finset.sup'_le hne _ fun l hl => h l (G.mem_neighbors.mp hl)
  · exact hc

/-- Holdings plus payment grants, title by title. -/
def joinGrants {n k : ℕ} (L : HoldLayout k) (P : PayParts n k) (t : Fin k) : List CakeSlot :=
  L.hold t ++ P.grants t

section JoinFacts

variable {n k : ℕ} {V : Fin n → CakeValuation} {rd : Fin k → Fin n} {bankSet outside : Set ℝ}
  {runSlot : CakeSlot} {otherSlots : List CakeSlot} {L : HoldLayout k} {P : PayParts n k}

lemma joinGrants_facts
    (hout_disj : Disjoint outside (slotListSet (runSlot :: otherSlots)))
    (hout_cover : outside ∪ slotListSet (runSlot :: otherSlots) = bankSet)
    (hL : L.Valid V rd outside) (hP : P.Valid V rd runSlot otherSlots) :
    (∀ t, SlotsDisjoint (joinGrants L P t)) ∧
    (Pairwise fun t₁ t₂ : Fin k =>
      Disjoint (slotListSet (joinGrants L P t₁)) (slotListSet (joinGrants L P t₂))) ∧
    (∀ t, Disjoint (slotListSet (joinGrants L P t)) P.tail.toSet) ∧
    (⋃ t : Fin k, slotListSet (joinGrants L P t)) ∪ P.tail.toSet = bankSet ∧
    (∀ a t, (V (rd a)).val (slotListSet (joinGrants L P t)) =
      L.tbl a t + (V (rd a)).val (slotListSet (P.grants t))) := by
  obtain ⟨_, _, htail_sub, hgd, hgc, hgt, hunion, _⟩ := hP
  have hpool_sub : ∀ t, slotListSet (P.grants t) ⊆ slotListSet (runSlot :: otherSlots) := by
    intro t; rw [← hunion]
    exact Set.subset_union_of_subset_left
      (Set.subset_iUnion (fun t' => slotListSet (P.grants t')) t) _
  have htail_pool : P.tail.toSet ⊆ slotListSet (runSlot :: otherSlots) := by
    rw [← hunion]; exact Set.subset_union_right
  have hhp : ∀ t t', Disjoint (slotListSet (L.hold t)) (slotListSet (P.grants t')) :=
    fun t t' => (hout_disj.mono_left (hL.hold_subset t)).mono_right (hpool_sub t')
  refine ⟨fun t => slotsDisjoint_append (hL.1 t) (hgd t) (hhp t t), ?_, fun t => ?_, ?_,
    fun a t => ?_⟩
  · intro t₁ t₂ hne
    unfold joinGrants
    rw [slotListSet_append, slotListSet_append]
    refine Disjoint.union_left (Disjoint.union_right (hL.2.1 hne) (hhp t₁ t₂))
      (Disjoint.union_right (hhp t₂ t₁).symm (hgc hne))
  · unfold joinGrants
    rw [slotListSet_append]
    exact Disjoint.union_left ((hout_disj.mono_left (hL.hold_subset t)).mono_right htail_pool)
      (hgt t)
  · unfold joinGrants
    simp only [slotListSet_append, Set.iUnion_union_distrib]
    rw [hL.2.2.1, Set.union_assoc, hunion]; exact hout_cover
  · unfold joinGrants
    rw [slotListSet_append, (V (rd a)).val_union_disjoint (hhp t t) (measurableSet_slotListSet _),
      hL.2.2.2 a t]

end JoinFacts

/-- The continuation after a verified payment that closed the designated edges `D`. -/
noncomputable def payContinuationExit {n k : ℕ} (rd : Fin k → Fin n) (L : HoldLayout k)
    (scores : Fin k → Fin k → ℝ) (G : BipOpenGraph (Fin k) (Fin k)) (D : Finset (Fin k × Fin k))
    (M : Fin k ≃ Fin k) (P : PayParts n k) : UnitLastOutcome k :=
  .continuation (joinGrants L P) P.tail (fun a => P.vtail.vals (rd a)) ⟨G.edges \ D⟩
    (fun a t => scores a t + L.tbl a t + P.grantVal (rd a) t) M

theorem payContinuationExit_valid {n k : ℕ} (V : Fin n → CakeValuation) (rd : Fin k → Fin n)
    (bankSet outside : Set ℝ) (runSlot : CakeSlot) (otherSlots : List CakeSlot)
    (hout_disj : Disjoint outside (slotListSet (runSlot :: otherSlots)))
    (hout_cover : outside ∪ slotListSet (runSlot :: otherSlots) = bankSet)
    (L : HoldLayout k) (hL : L.Valid V rd outside)
    (scores : Fin k → Fin k → ℝ) (G : BipOpenGraph (Fin k) (Fin k))
    (D : Finset (Fin k × Fin k)) (hD : D ⊆ G.edges) (hDne : D.Nonempty)
    (M : Fin k ≃ Fin k) (hM : G.IsPerfectMatching M) (hMD : ∀ i, (i, M i) ∉ D)
    (P : PayParts n k) (hP : P.Valid V rd runSlot otherSlots)
    (htail_pos : ∀ a, 0 < (V (rd a)).val P.tail.toSet)
    (hshort : ∀ i l, (i, l) ∈ G.edges →
      ((scores i l + L.tbl i l) + (V (rd i)).val (slotListSet (P.grants l))) -
        ((scores i (M i) + L.tbl i (M i)) + (V (rd i)).val (slotListSet (P.grants (M i)))) ≤
        tauParam k * (V (rd i)).val P.tail.toSet)
    (hlead : ∀ i l, (i, l) ∈ D →
      30 * (V (rd i)).val P.tail.toSet <
        ((scores i (M i) + L.tbl i (M i)) + (V (rd i)).val (slotListSet (P.grants (M i)))) -
          ((scores i l + L.tbl i l) + (V (rd i)).val (slotListSet (P.grants l)))) :
    UnitLastOutcome.Valid V rd bankSet G scores (payContinuationExit rd L scores G D M P) := by
  obtain ⟨hjd, hjc, hjt, hjcov, hjval⟩ := joinGrants_facts hout_disj hout_cover hL hP
  have hgv : ∀ a t, P.grantVal (rd a) t = (V (rd a)).val (slotListSet (P.grants t)) :=
    fun a t => hP.grantVal a t
  refine ⟨hjd, hjc, hjt, hjcov, htail_pos, fun a => hP.tailVal a, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a t _
    rw [hjval]; simp only [hgv]; ring
  · exact Finset.sdiff_subset
  · exact Finset.card_lt_card (Finset.sdiff_ssubset hD hDne)
  · intro i
    exact Finset.mem_sdiff.mpr ⟨hM i, hMD i⟩
  · intro a
    refine rowShortfall_le_of_forall _ M a
      (mul_nonneg (tauParam_nonneg k) ((V (rd a)).val_nonneg _)) fun l hl => ?_
    have hl' := (Finset.mem_sdiff.mp hl).1
    have := hshort a l hl'
    simp only [hgv]; linarith
  · intro a b hab hnot
    have hbD : (a, b) ∈ D := by
      by_contra hnD
      exact hnot (Finset.mem_sdiff.mpr ⟨hab, hnD⟩)
    have h30 := hlead a b hbD
    have hpos := htail_pos a
    rw [hjval, hjval]
    linarith

/-- The graph division after a verified payment that closed every edge outside `Gs`. -/
noncomputable def payGraphExit {n k : ℕ} (rd : Fin k → Fin n) (L : HoldLayout k)
    (scores : Fin k → Fin k → ℝ) (Gs : BipOpenGraph (Fin k) (Fin k)) (M : Fin k ≃ Fin k)
    (P : PayParts n k) : UnitLastOutcome k :=
  .division (joinGrants L P) [P.tail] (fun a => [P.vtail.vals (rd a)])
    (fun a t => scores a t + L.tbl a t + P.grantVal (rd a) t) Gs M (fun _ _ => 0) 1 .graph

theorem payGraphExit_valid {n k : ℕ} (V : Fin n → CakeValuation) (rd : Fin k → Fin n)
    (hk : 1 ≤ k) (bankSet outside : Set ℝ) (runSlot : CakeSlot) (otherSlots : List CakeSlot)
    (hout_disj : Disjoint outside (slotListSet (runSlot :: otherSlots)))
    (hout_cover : outside ∪ slotListSet (runSlot :: otherSlots) = bankSet)
    (L : HoldLayout k) (hL : L.Valid V rd outside)
    (scores : Fin k → Fin k → ℝ) (G Gs : BipOpenGraph (Fin k) (Fin k))
    (hGs : Gs.edges ⊆ G.edges) (hnelem : ¬ Gs.IsElementary)
    (M : Fin k ≃ Fin k) (hM : Gs.IsPerfectMatching M)
    (P : PayParts n k) (hP : P.Valid V rd runSlot otherSlots)
    (htail_pos : ∀ a, 0 < (V (rd a)).val P.tail.toSet)
    (hshort : ∀ i l, (i, l) ∈ G.edges →
      ((scores i l + L.tbl i l) + (V (rd i)).val (slotListSet (P.grants l))) -
        ((scores i (M i) + L.tbl i (M i)) + (V (rd i)).val (slotListSet (P.grants (M i)))) ≤
        tauParam k * (V (rd i)).val P.tail.toSet)
    (hlead : ∀ i l, (i, l) ∈ G.edges → (i, l) ∉ Gs.edges →
      30 * (V (rd i)).val P.tail.toSet <
        ((scores i (M i) + L.tbl i (M i)) + (V (rd i)).val (slotListSet (P.grants (M i)))) -
          ((scores i l + L.tbl i l) + (V (rd i)).val (slotListSet (P.grants l)))) :
    UnitLastOutcome.Valid V rd bankSet G scores (payGraphExit rd L scores Gs M P) := by
  obtain ⟨hjd, hjc, hjt, hjcov, hjval⟩ := joinGrants_facts hout_disj hout_cover hL hP
  have hgv : ∀ a t, P.grantVal (rd a) t = (V (rd a)).val (slotListSet (P.grants t)) :=
    fun a t => hP.grantVal a t
  have hrem1 : SlotsDisjoint [P.tail] := List.pairwise_singleton _ _
  have hres : ∀ a, slotStepIntegral [P.tail]
      (fun r => 1 - ∑ b : Fin k, (fun (_ : Fin k) (_ : Fin [P.tail].length) => (0 : ℝ)) b r)
      (V (rd a)) = (V (rd a)).val P.tail.toSet := by
    intro a
    rw [slotStepIntegral_zero_refund_residual (V (rd a)) hrem1, slotListSet_singleton]
  refine ⟨hjd, hrem1, hjc, fun t => ?_, ?_, fun a => ?_, ?_, hGs, ?_, fun _ _ => le_rfl,
    inv_pow_84_le_one hk, fun _ => by simp, by simp, hM, fun a => ?_, ?_, ?_⟩
  · rw [slotListSet_singleton]; exact hjt t
  · rw [slotListSet_singleton]; exact hjcov
  · simp [hP.tailVal a]
  · intro a t _
    rw [hjval]; simp only [hgv]; ring
  · intro a b hab hnot
    refine ⟨M a, hM a, ?_⟩
    have h30 := hlead a b hab hnot
    have hpos := htail_pos a
    rw [slotListSet_singleton, hjval, hjval]
    linarith
  · have hfun : (fun a' b' => (fun a t => scores a t + L.tbl a t + P.grantVal (rd a) t) a' b' +
        slotStepIntegral [P.tail] ((fun (_ : Fin k) (_ : Fin [P.tail].length) => (0 : ℝ)) b')
          (V (rd a'))) = (fun a t => scores a t + L.tbl a t + P.grantVal (rd a) t) := by
      funext a' b'
      rw [slotStepIntegral_zero, add_zero]
    rw [hfun, hres a]
    refine rowShortfall_le_of_forall _ M a
      (mul_nonneg (tauParam_nonneg k) ((V (rd a)).val_nonneg _)) fun l hl => ?_
    have := hshort a l (hGs hl)
    simp only [hgv]; linarith
  · exact ⟨fun a => (hres a).symm ▸ htail_pos a, hnelem⟩
  · simp only [List.length_singleton]
    exact Nat.one_le_pow _ _ (by omega)


/-! ## Part E: The funded signed exchange at the last scale -/

/-- Inputs of a funded signed exchange: the paying bank `runSlot :: otherSlots` with its recorded
values, the saved holdings `L₀` and matching `M₀` outside it, the signed signal `y` in paying-bank
units with range `g`, and an installer placing the exchange at any two distinct titles. -/
structure FundedInput (n k : ℕ) where
  rd : Fin k → Fin n
  r₀ : Fin k
  runSlot : CakeSlot
  otherSlots : List CakeSlot
  poolVal : Fin k → ℝ
  runRefVal : ℝ
  G : BipOpenGraph (Fin k) (Fin k)
  scores : Fin k → Fin k → ℝ
  L₀ : HoldLayout k
  M₀ : Fin k ≃ Fin k
  y : Fin k → ℝ
  g : ℝ
  install : Fin k → Fin k → HoldLayout k

namespace FundedInput

variable {n k : ℕ} (I : FundedInput n k)

/-- Baseline table in paying-bank units. -/
noncomputable def baseTable : Fin k → Fin k → ℝ :=
  fun a t => (I.scores a t + I.L₀.tbl a t) / I.poolVal a

/-- Table of an installed layout in paying-bank units. -/
noncomputable def layoutTable (L : HoldLayout k) : Fin k → Fin k → ℝ :=
  fun a t => (I.scores a t + L.tbl a t) / I.poolVal a

/-- Pruning threshold `ζ = g / (100 k²)`. -/
noncomputable def ζ : ℝ := I.g / (100 * (k : ℝ) ^ 2)

/-- Forcing-loss level `g / (10 k)` of the low readers after the exchange. -/
noncomputable def hEx : ℝ := I.g / (10 * (k : ℝ))

/-- Reading tolerance of a payment with designated slack `s`. -/
noncomputable def readTol (s : ℝ) : ℝ :=
  paymentReadTol (tauParam k) (paymentRefTailFrac s I.runRefVal (I.poolVal I.r₀))

/-- The properties of the degree-halving choice used by the protocol. -/
def ExchChoice (hM : I.G.perfectMatchings.Nonempty) (j l : Fin k) (y' : Fin k → ℝ)
    (S : Finset (Fin k)) : Prop :=
  (y' = I.y ∨ y' = -I.y) ∧ l ≠ j ∧ S.Nonempty ∧ S ⊆ I.G.readers j ∧
  2 * (I.G.filterEdges (fun e => ¬ (e.2 = j ∧ e.1 ∈ S))).titleDeg j ≤ I.G.titleDeg j ∧
  ∀ (κ ε : ℝ) (E : Fin k → Fin k → ℝ), 1 / 2 ≤ κ → ε ≤ I.g / (8 * (k : ℝ)) →
    (∀ M ∈ I.G.perfectMatchings, ∀ M' ∈ I.G.perfectMatchings,
      |BipOpenGraph.matchingScore E M - BipOpenGraph.matchingScore E M'| ≤ ε) →
    ∀ u ∈ S, I.G.HasForcingLossAtLeast hM (LastScale.exchTable I.baseTable y' κ j l E) I.hEx u j

/-- The layout realizing `+y'` at `j` and `-y'` at `l`. -/
noncomputable def installFor (j l : Fin k) (y' : Fin k → ℝ) : HoldLayout k :=
  if y' = I.y then I.install j l else I.install l j

end FundedInput

open Classical in
/-- **The funded signed exchange.** If the graph surviving the omission of edges of baseline
forcing loss at least `ζ` is disconnected, pay for the omitted edges and divide along it.
Otherwise install the signed exchange at the titles chosen by `funded_exchange_degree_halving` and
pay for the low readers of `j`. A failed payment returns a measured division on the saved account. -/
noncomputable def fundedExchange {n k : ℕ} (hk : 0 < k) (I : FundedInput n k) :
    RWTree n (UnitLastOutcome k) :=
  if hMne : I.G.perfectMatchings.Nonempty then
    let Gs := LastScale.survivingGraph I.G hMne I.baseTable I.ζ
    if Gs.toSimpleGraph.Connected then
      if hex : ∃ (jl : Fin k × Fin k) (y' : Fin k → ℝ) (S : Finset (Fin k)),
          I.ExchChoice hMne jl.1 jl.2 y' S then
        let jl := Classical.choose hex
        let y' := Classical.choose (Classical.choose_spec hex)
        let S := Classical.choose (Classical.choose_spec (Classical.choose_spec hex))
        let L := I.installFor jl.1 jl.2 y'
        let A' := I.layoutTable L
        let D := S.image fun u => (u, jl.1)
        let M := Classical.choose (I.G.exists_max_matching hMne A')
        let p := I.G.minSubsidy (raisedTable A' D I.hEx) M
        (payFull hk I.rd I.r₀ I.runSlot I.otherSlots I.poolVal I.runRefVal p (I.hEx / k)
            (tauParam k)).map fun out =>
          match out with
          | .verified P => payContinuationExit I.rd L I.scores I.G D M P
          | .discrepant P part a =>
              payDiscrepancyExit I.rd I.r₀ I.L₀ I.scores I.G I.M₀ P part a (I.readTol (I.hEx / k))
      else .pure (.completion (fun _ => []) (Equiv.refl _))
    else
      let D := I.G.edges.filter fun e => I.G.HasForcingLossAtLeast hMne I.baseTable I.ζ e.1 e.2
      let M := Classical.choose (I.G.exists_max_matching hMne I.baseTable)
      let p := I.G.minSubsidy (raisedTable I.baseTable D I.ζ) M
      (payFull hk I.rd I.r₀ I.runSlot I.otherSlots I.poolVal I.runRefVal p (I.ζ / k)
          (tauParam k)).map fun out =>
        match out with
        | .verified P => payGraphExit I.rd I.L₀ I.scores Gs M P
        | .discrepant P part a =>
            payDiscrepancyExit I.rd I.r₀ I.L₀ I.scores I.G I.M₀ P part a (I.readTol (I.ζ / k))
  else .pure (.completion (fun _ => []) (Equiv.refl _))


/-- The contract of a funded signed exchange. -/
structure FundedInput.Valid {n k : ℕ} (V : Fin n → CakeValuation) (bankSet outside : Set ℝ)
    (t₀ ymax e_h : ℝ) (I : FundedInput n k) : Prop where
  hk2 : 2 ≤ k
  pool_disj : SlotsDisjoint (I.runSlot :: I.otherSlots)
  poolVal_eq : ∀ a, I.poolVal a = (V (I.rd a)).val (slotListSet (I.runSlot :: I.otherSlots))
  pool_pos : ∀ a, 0 < I.poolVal a
  runRef_eq : I.runRefVal = (V (I.rd I.r₀)).val I.runSlot.toSet
  runRef_pos : 0 < I.runRefVal
  out_disj : Disjoint outside (slotListSet (I.runSlot :: I.otherSlots))
  out_cover : outside ∪ slotListSet (I.runSlot :: I.otherSlots) = bankSet
  L₀_valid : I.L₀.Valid V I.rd outside
  M₀_perfect : I.G.IsPerfectMatching I.M₀
  t₀_nonneg : 0 ≤ t₀
  t₀_le : t₀ ≤ tauParam k
  M₀_short : ∀ a, I.G.rowShortfall (fun a' t => I.scores a' t + I.L₀.tbl a' t) I.M₀ a ≤
    t₀ * I.poolVal a
  g_pos : 0 < I.g
  range : ∃ i₁ i₂, I.g ≤ I.y i₂ - I.y i₁
  y_le : ∀ a, |I.y a| ≤ ymax
  install_valid : ∀ j l, j ≠ l → (I.install j l).Valid V I.rd outside
  install_err : ∀ j l, j ≠ l → ∀ a t,
    |((I.install j l).tbl a t - I.L₀.tbl a t) / I.poolVal a -
      ((if t = j then I.y a else 0) - (if t = l then I.y a else 0))| ≤ e_h
  e_h_nonneg : 0 ≤ e_h
  e_h_small : 16 * (k : ℝ) ^ 2 * e_h ≤ I.g
  afford : (k : ℝ) ^ 2 * (t₀ + 2 * ymax + 2 * e_h + I.g / (10 * (k : ℝ) ^ 2)) ≤ 1 / 4
  gap_floor : (1000 * (k : ℝ)) ^ (-(19000 : ℤ)) ≤ I.readTol (I.ζ / k)
  len : 1 + (I.otherSlots.length + 1 + k) ≤ (1000 * (k + 2)) ^ 10

section FundedHelpers

lemma rowShortfall_div_le {k : ℕ} {G : BipOpenGraph (Fin k) (Fin k)} (Aabs : Fin k → Fin k → ℝ)
    (c : Fin k → ℝ) (M : Fin k ≃ Fin k) {t : ℝ} (ht : 0 ≤ t) (a : Fin k) (hc : 0 < c a)
    (h : G.rowShortfall Aabs M a ≤ t * c a) :
    G.rowShortfall (fun a' t' => Aabs a' t' / c a') M a ≤ t := by
  refine rowShortfall_le_of_forall _ M a ht fun l hl => ?_
  have h1 := G.sub_le_rowShortfall Aabs M hl
  have h2 : Aabs a l - Aabs a (M a) ≤ t * c a := h1.trans h
  rw [← sub_div, div_le_iff₀ hc]; linarith

lemma abs_matchingScore_le {k : ℕ} (E : Fin k → Fin k → ℝ) {e : ℝ}
    (hE : ∀ a t, |E a t| ≤ e) (M : Fin k ≃ Fin k) :
    |BipOpenGraph.matchingScore E M| ≤ k * e := by
  unfold BipOpenGraph.matchingScore
  calc |∑ i : Fin k, E i (M i)| ≤ ∑ i : Fin k, |E i (M i)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin k, e := Finset.sum_le_sum fun i _ => hE i (M i)
    _ = k * e := by simp

lemma paymentRefTailFrac_mono {h₁ h₂ r B : ℝ} (h12 : h₁ ≤ h₂) :
    paymentRefTailFrac h₁ r B ≤ paymentRefTailFrac h₂ r B := by
  unfold paymentRefTailFrac
  exact min_le_min_right _ (min_le_min_right _ (by linarith))

lemma paymentReadTol_mono {τ b₁ b₂ : ℝ} (hb : b₁ ≤ b₂) (hτ : 0 ≤ min τ 1) :
    paymentReadTol τ b₁ ≤ paymentReadTol τ b₂ := by
  unfold paymentReadTol
  have := mul_le_mul_of_nonneg_left hb hτ
  linarith

lemma ite_sub_ite_abs_le {k : ℕ} (y : ℝ) {j l : Fin k} (hjl : l ≠ j) (t : Fin k) :
    |(if t = j then y else 0) - (if t = l then y else 0)| ≤ |y| := by
  split_ifs with h1 h2 h2
  · exact absurd (h2.symm.trans h1) hjl
  · simp
  · simp
  · simp

end FundedHelpers


theorem fundedExchange_spec {n k : ℕ} (V : Fin n → CakeValuation) (hk : 0 < k)
    (I : FundedInput n k) {bankSet outside : Set ℝ} {t₀ ymax e_h : ℝ}
    (hI : I.Valid V bankSet outside t₀ ymax e_h) :
    RWTree.Spec V
      (fun out => out.Valid V I.rd bankSet I.G I.scores ∧
        match out with
        | .continuation _ _ _ G' _ _ => ∃ j, 2 * G'.titleDeg j ≤ I.G.titleDeg j
        | _ => True)
      (1 + (I.otherSlots.length + 1 + k) + k + (I.otherSlots.length + 1 + k) * k)
      (fundedExchange hk I) := by
  classical
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  have hk1 : 1 ≤ k := hk
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hk1R : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  have hcard : Fintype.card (Fin k) = k := Fintype.card_fin k
  have hM₀mem : I.M₀ ∈ I.G.perfectMatchings := I.G.mem_perfectMatchings.mpr hI.M₀_perfect
  have hMne : I.G.perfectMatchings.Nonempty := ⟨I.M₀, hM₀mem⟩
  have hbase_short : ∀ a, I.G.rowShortfall I.baseTable I.M₀ a ≤ t₀ := fun a =>
    rowShortfall_div_le _ I.poolVal I.M₀ hI.t₀_nonneg a (hI.pool_pos a) (hI.M₀_short a)
  have hsaved : ∀ a, I.G.rowShortfall (fun a' t => I.scores a' t + I.L₀.tbl a' t) I.M₀ a ≤
      tauParam k * I.poolVal a :=
    fun a => (hI.M₀_short a).trans (mul_le_mul_of_nonneg_right hI.t₀_le (hI.pool_pos a).le)
  have hgpos := hI.g_pos
  have hζpos : 0 < I.ζ := by unfold FundedInput.ζ; positivity
  have hτpos : 0 < tauParam k := tauParam_pos hk
  have hymax : 0 ≤ ymax := (abs_nonneg _).trans (hI.y_le ⟨0, hk⟩)
  have h10 : (10 : ℝ) * k ≤ 100 * (k : ℝ) ^ 2 := by nlinarith
  have hζk_le_hEx : I.ζ / k ≤ I.hEx / k := by
    unfold FundedInput.ζ FundedInput.hEx
    apply div_le_div_of_nonneg_right _ hkR.le
    exact div_le_div_of_nonneg_left hgpos.le (by positivity) h10
  have hfloor_ζ := hI.gap_floor
  have hfloor_hEx : (1000 * (k : ℝ)) ^ (-(19000 : ℤ)) ≤ I.readTol (I.hEx / k) :=
    hfloor_ζ.trans (paymentReadTol_mono (paymentRefTailFrac_mono hζk_le_hEx)
      (le_min hτpos.le zero_le_one))
  unfold fundedExchange
  dsimp only
  split_ifs with hconn hex
  · -- Connected surviving graph: the signed exchange
    obtain ⟨hy', hlj, hSne, hSsub, hdeg, hforce⟩ :=
      Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hex))
    set jl := Classical.choose hex
    set y' := Classical.choose (Classical.choose_spec hex)
    set S := Classical.choose (Classical.choose_spec (Classical.choose_spec hex))
    set L := I.installFor jl.1 jl.2 y'
    set A' := I.layoutTable L
    set D := S.image fun u => (u, jl.1)
    set M := Classical.choose (I.G.exists_max_matching hMne A')
    obtain ⟨hMmem, hMopt⟩ := Classical.choose_spec (I.G.exists_max_matching hMne A')
    set p := I.G.minSubsidy (raisedTable A' D I.hEx) M
    have hjl_ne : jl.1 ≠ jl.2 := fun h => hlj h.symm
    -- the installed layout and its error table
    have hLvalid : L.Valid V I.rd outside := by
      by_cases hyy : y' = I.y
      · have hL : L = I.install jl.1 jl.2 := ite_eq_left hyy
        rw [hL]; exact hI.install_valid _ _ hjl_ne
      · have hL : L = I.install jl.2 jl.1 := ite_eq_right hyy
        rw [hL]; exact hI.install_valid _ _ hlj
    have hLerr : ∀ a t, |(L.tbl a t - I.L₀.tbl a t) / I.poolVal a -
        ((if t = jl.1 then y' a else 0) - (if t = jl.2 then y' a else 0))| ≤ e_h := by
      intro a t
      by_cases hyy : y' = I.y
      · have hL : L = I.install jl.1 jl.2 := ite_eq_left hyy
        rw [hL, hyy]; exact hI.install_err _ _ hjl_ne a t
      · have hL : L = I.install jl.2 jl.1 := ite_eq_right hyy
        have hyneg : y' = -I.y := hy'.resolve_left hyy
        have h := hI.install_err _ _ hlj a t
        rw [hL, hyneg]
        have hrw : ((if t = jl.1 then (-I.y) a else 0) - (if t = jl.2 then (-I.y) a else 0)) =
            ((if t = jl.2 then I.y a else 0) - (if t = jl.1 then I.y a else 0)) := by
          split_ifs <;> simp only [Pi.neg_apply] <;> ring
        rw [hrw]; exact h
    set E : Fin k → Fin k → ℝ := fun a t => A' a t - I.baseTable a t -
      1 * ((if t = jl.1 then y' a else 0) - (if t = jl.2 then y' a else 0))
    have hE : ∀ a t, |E a t| ≤ e_h := by
      intro a t
      have hdiff : A' a t - I.baseTable a t = (L.tbl a t - I.L₀.tbl a t) / I.poolVal a := by
        unfold A' FundedInput.layoutTable FundedInput.baseTable
        field_simp [(hI.pool_pos a).ne']
        ring
      have h := hLerr a t
      unfold E
      rw [hdiff, one_mul]
      exact h
    have hexch : LastScale.exchTable I.baseTable y' 1 jl.1 jl.2 E = A' := by
      funext a t
      unfold LastScale.exchTable E
      ring
    have herrM : ∀ M ∈ I.G.perfectMatchings, ∀ M' ∈ I.G.perfectMatchings,
        |BipOpenGraph.matchingScore E M - BipOpenGraph.matchingScore E M'| ≤
          2 * (k : ℝ) * e_h := by
      intro M _ M' _
      have h1 := abs_matchingScore_le E hE M
      have h2 := abs_matchingScore_le E hE M'
      calc |BipOpenGraph.matchingScore E M - BipOpenGraph.matchingScore E M'|
          ≤ |BipOpenGraph.matchingScore E M| + |BipOpenGraph.matchingScore E M'| :=
            abs_sub _ _
        _ ≤ k * e_h + k * e_h := add_le_add h1 h2
        _ = 2 * (k : ℝ) * e_h := by ring
    have hε : 2 * (k : ℝ) * e_h ≤ I.g / (8 * (k : ℝ)) := by
      rw [le_div_iff₀ (by positivity)]
      have h16 : 2 * (k : ℝ) * e_h * (8 * k) = 16 * (k : ℝ) ^ 2 * e_h := by ring
      linarith [hI.e_h_small]
    have hloss : ∀ u ∈ S, I.G.HasForcingLossAtLeast hMne A' I.hEx u jl.1 := by
      intro u hu
      have := hforce 1 (2 * (k : ℝ) * e_h) E (by norm_num) hε herrM u hu
      rwa [hexch] at this
    have hD : D ⊆ I.G.edges := by
      intro e he
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp he
      exact I.G.mem_readers.mp (hSsub hu)
    have hlossD : ∀ i l, (i, l) ∈ D → I.G.HasForcingLossAtLeast hMne A' I.hEx i l := by
      intro i l hil
      obtain ⟨u, hu, hEq⟩ := Finset.mem_image.mp hil
      simp only [Prod.mk.injEq] at hEq
      obtain ⟨rfl, rfl⟩ := hEq
      exact hloss u hu
    have hDne : D.Nonempty := hSne.image _
    -- shortfall of the saved matching on the exchanged table
    have hshort' : ∀ a, I.G.rowShortfall A' I.M₀ a ≤ t₀ + 2 * ymax + 2 * e_h := by
      intro a
      refine rowShortfall_le_of_forall _ I.M₀ a (by linarith [hI.t₀_nonneg, hI.e_h_nonneg])
        fun l' hl' => ?_
      have hb := (I.G.sub_le_rowShortfall I.baseTable I.M₀ hl').trans (hbase_short a)
      have hA' : ∀ t, A' a t = I.baseTable a t +
          ((if t = jl.1 then y' a else 0) - (if t = jl.2 then y' a else 0)) + E a t := by
        intro t; unfold E; ring
      have hy1 := ite_sub_ite_abs_le (y' a) hlj l'
      have hy2 := ite_sub_ite_abs_le (y' a) hlj (I.M₀ a)
      have hya : |y' a| ≤ ymax := by
        rcases hy' with h | h <;> rw [h]
        · exact hI.y_le a
        · simp only [Pi.neg_apply, abs_neg]; exact hI.y_le a
      have he1 := hE a l'
      have he2 := hE a (I.M₀ a)
      rw [hA', hA']
      have := abs_le.mp hy1
      have := abs_le.mp hy2
      have := abs_le.mp he1
      have := abs_le.mp he2
      linarith
    obtain ⟨hMD, -, hsupp, hslack, hsum, -⟩ := I.G.raisedTable_minSubsidy_properties hMne A'
      hM₀mem hMmem hMopt (by linarith [hI.t₀_nonneg, hI.e_h_nonneg]) hshort'
      (by unfold FundedInput.hEx; positivity) hD hlossD
    rw [hcard] at hslack hsum
    have hp_sum : ∑ l : Fin k, p l ≤ 1 / 4 := by
      refine hsum.trans (le_trans ?_ hI.afford)
      have : I.hEx / (k : ℝ) = I.g / (10 * (k : ℝ) ^ 2) := by
        unfold FundedInput.hEx; field_simp
      rw [this]
    have hMperf : I.G.IsPerfectMatching M := I.G.mem_perfectMatchings.mp hMmem
    obtain ⟨_, _, hpay⟩ := payFull_spec V hk I.rd I.r₀ I.runSlot I.otherSlots hI.pool_disj
      I.poolVal I.runRefVal hI.poolVal_eq hI.pool_pos hI.runRef_eq hI.runRef_pos I.G
      (fun i l => I.scores i l + L.tbl i l) M p D hMperf hsupp hp_sum
      (fun i l hil => hslack i l hil) (by unfold FundedInput.hEx; positivity) hτpos
    refine hpay.map fun out hout => ?_
    rcases out with P | ⟨P, part, a⟩
    · obtain ⟨hPv, htpos, hsh, hld⟩ := hout
      refine ⟨payContinuationExit_valid V I.rd bankSet outside I.runSlot I.otherSlots
        hI.out_disj hI.out_cover L hLvalid I.scores I.G D hD hDne M hMperf hMD P hPv htpos
        hsh hld, ?_⟩
      refine ⟨jl.1, le_trans ?_ hdeg⟩
      refine Nat.mul_le_mul_left 2 (Finset.card_le_card fun i hi => ?_)
      rw [BipOpenGraph.mem_readers] at hi ⊢
      obtain ⟨hiG, hiD⟩ := Finset.mem_sdiff.mp hi
      simp only [BipOpenGraph.filterEdges, Finset.mem_filter]
      refine ⟨hiG, fun ⟨_, hiS⟩ => hiD (Finset.mem_image.mpr ⟨i, hiS, rfl⟩)⟩
    · obtain ⟨hPv, hgap⟩ := hout
      exact ⟨payDiscrepancyExit_valid V I.rd hk1 I.r₀ bankSet outside I.runSlot I.otherSlots
        hI.out_disj hI.out_cover I.L₀ hI.L₀_valid I.scores I.G I.M₀ hI.M₀_perfect I.poolVal
        hI.poolVal_eq hI.pool_pos hsaved P hPv part a hfloor_hEx hgap hI.len, trivial⟩
  · -- Connected but no degree-halving choice: impossible
    exfalso
    obtain ⟨-, -, -, -, hrest⟩ := LastScale.funded_exchange_degree_halving I.G hMne
      (k := k) (le_of_eq hcard) I.baseTable I.y hgpos hI.range (ζ := I.ζ) rfl
    obtain ⟨j, l, y', iHigh, uMin, S, M₀', -, hy', hiHigh, hSsub, hScard, -, -, -, -, -, -,
      hlj, hforce, hdeg, -⟩ := hrest hconn
    have hSne : S.Nonempty := by
      have h1 : 1 ≤ I.G.titleDeg j := Finset.card_pos.mpr
        ⟨iHigh, LastScale.survivingGraph_readers_subset j hiHigh⟩
      exact Finset.card_pos.mp (by omega)
    exact hex ⟨(j, l), y', S, hy', hlj, hSne, hSsub, hdeg, hforce⟩
  · -- Disconnected surviving graph: pay for the pruned edges and divide
    set D := I.G.edges.filter fun e => I.G.HasForcingLossAtLeast hMne I.baseTable I.ζ e.1 e.2
    set M := Classical.choose (I.G.exists_max_matching hMne I.baseTable)
    obtain ⟨hMmem, hMopt⟩ := Classical.choose_spec (I.G.exists_max_matching hMne I.baseTable)
    set p := I.G.minSubsidy (raisedTable I.baseTable D I.ζ) M
    have hlossD : ∀ i l, (i, l) ∈ D → I.G.HasForcingLossAtLeast hMne I.baseTable I.ζ i l :=
      fun i l h => (Finset.mem_filter.mp h).2
    obtain ⟨-, -, hsupp, hslack, hsum, -⟩ := I.G.raisedTable_minSubsidy_properties hMne
      I.baseTable hM₀mem hMmem hMopt hI.t₀_nonneg hbase_short hζpos (Finset.filter_subset _ _)
      hlossD
    rw [hcard] at hslack hsum
    have hp_sum : ∑ l : Fin k, p l ≤ 1 / 4 := by
      refine hsum.trans (le_trans ?_ hI.afford)
      have hk2pos : (0 : ℝ) < (k : ℝ) ^ 2 := by positivity
      have h0 : 10 * (k : ℝ) ^ 2 ≤ 100 * (k : ℝ) ^ 2 * k := by
        have := mul_le_mul_of_nonneg_left hk1R (by positivity : (0 : ℝ) ≤ 100 * (k : ℝ) ^ 2)
        linarith
      have h1 : I.ζ / (k : ℝ) ≤ I.g / (10 * (k : ℝ) ^ 2) := by
        unfold FundedInput.ζ
        rw [div_div]
        exact div_le_div_of_nonneg_left hgpos.le (by positivity) h0
      have h2 : 0 ≤ 2 * ymax + 2 * e_h := by linarith [hI.e_h_nonneg]
      exact mul_le_mul_of_nonneg_left (by linarith) hk2pos.le
    have hMperf : I.G.IsPerfectMatching M := I.G.mem_perfectMatchings.mp hMmem
    have hMs : (LastScale.survivingGraph I.G hMne I.baseTable I.ζ).IsPerfectMatching M :=
      BipOpenGraph.mem_perfectMatchings.mp
        (LastScale.max_matching_mem_surviving I.G hMne I.baseTable hMmem hMopt hζpos)
    obtain ⟨_, _, hpay⟩ := payFull_spec V hk I.rd I.r₀ I.runSlot I.otherSlots hI.pool_disj
      I.poolVal I.runRefVal hI.poolVal_eq hI.pool_pos hI.runRef_eq hI.runRef_pos I.G
      (fun i l => I.scores i l + I.L₀.tbl i l) M p D hMperf hsupp hp_sum
      (fun i l hil => hslack i l hil) (by positivity) hτpos
    refine hpay.map fun out hout => ?_
    rcases out with P | ⟨P, part, a⟩
    · obtain ⟨hPv, htpos, hsh, hld⟩ := hout
      refine ⟨payGraphExit_valid V I.rd hk1 bankSet outside I.runSlot I.otherSlots hI.out_disj
        hI.out_cover I.L₀ hI.L₀_valid I.scores I.G _ (fun e he =>
          (LastScale.mem_survivingGraph_edges.mp he).1) (fun h => hconn h.1) M hMs P hPv htpos
        hsh ?_, trivial⟩
      intro i l hil hnot
      refine hld i l (Finset.mem_filter.mpr ⟨hil, ?_⟩)
      by_contra hnl
      exact hnot (LastScale.mem_survivingGraph_edges.mpr ⟨hil, hnl⟩)
    · obtain ⟨hPv, hgap⟩ := hout
      exact ⟨payDiscrepancyExit_valid V I.rd hk1 I.r₀ bankSet outside I.runSlot I.otherSlots
        hI.out_disj hI.out_cover I.L₀ hI.L₀_valid I.scores I.G I.M₀ hI.M₀_perfect I.poolVal
        hI.poolVal_eq hI.pool_pos hsaved P hPv part a hfloor_ζ hgap hI.len, trivial⟩


/-! ## Part G: Installing the exchange by moving whole pieces (Section C.3) -/

lemma sum_map_flatMap {α β : Type*} (f : α → List β) (g : β → ℝ) :
    ∀ (L : List α), ((L.flatMap f).map g).sum = (L.map fun x => ((f x).map g).sum).sum
  | [] => by simp
  | x :: L => by
      rw [List.flatMap_cons, List.map_append, List.sum_append, sum_map_flatMap f g L]
      simp

section Owned

variable {k : ℕ} {ι : Type} [Fintype ι]

/-- Holdings in which whole pieces are assigned to titles by `own`, on top of fixed bases. -/
noncomputable def ownedHold (base : Fin k → List CakeSlot) (piece : ι → List CakeSlot)
    (own : ι → Fin k) (t : Fin k) : List CakeSlot :=
  base t ++ (Finset.univ.filter fun i => own i = t).toList.flatMap piece

/-- Physical validity of fixed bases and movable pieces covering `outside`. -/
structure PiecesValid (outside : Set ℝ) (base : Fin k → List CakeSlot)
    (piece : ι → List CakeSlot) : Prop where
  base_disj : ∀ t, SlotsDisjoint (base t)
  base_cross : Pairwise fun t₁ t₂ : Fin k => Disjoint (slotListSet (base t₁)) (slotListSet (base t₂))
  piece_disj : ∀ i, SlotsDisjoint (piece i)
  piece_cross : Pairwise fun i₁ i₂ : ι => Disjoint (slotListSet (piece i₁)) (slotListSet (piece i₂))
  base_piece : ∀ t i, Disjoint (slotListSet (base t)) (slotListSet (piece i))
  cover : (⋃ t, slotListSet (base t)) ∪ (⋃ i, slotListSet (piece i)) = outside

lemma slotListSet_ownedHold (base : Fin k → List CakeSlot) (piece : ι → List CakeSlot)
    (own : ι → Fin k) (t : Fin k) :
    slotListSet (ownedHold base piece own t) =
      slotListSet (base t) ∪ ⋃ (i : ι) (_ : own i = t), slotListSet (piece i) := by
  unfold ownedHold
  rw [slotListSet_append, slotListSet_flatMap]
  congr 1
  ext x; simp

lemma ownedHold_disj {outside : Set ℝ} {base : Fin k → List CakeSlot} {piece : ι → List CakeSlot}
    (hv : PiecesValid outside base piece) (own : ι → Fin k) (t : Fin k) :
    SlotsDisjoint (ownedHold base piece own t) := by
  unfold ownedHold
  refine slotsDisjoint_append (hv.base_disj t)
    (slotsDisjoint_flatMap piece hv.piece_disj _ (Finset.nodup_toList _)
      (fun x _ y _ hxy => hv.piece_cross hxy)) ?_
  rw [slotListSet_flatMap, Set.disjoint_iUnion₂_right]
  exact fun i _ => hv.base_piece t i

lemma ownedHold_cross {outside : Set ℝ} {base : Fin k → List CakeSlot}
    {piece : ι → List CakeSlot} (hv : PiecesValid outside base piece) (own : ι → Fin k) :
    Pairwise fun t₁ t₂ : Fin k =>
      Disjoint (slotListSet (ownedHold base piece own t₁))
        (slotListSet (ownedHold base piece own t₂)) := by
  intro t₁ t₂ hne
  rw [slotListSet_ownedHold, slotListSet_ownedHold]
  refine Disjoint.union_left (Disjoint.union_right (hv.base_cross hne) ?_)
    (Disjoint.union_right ?_ ?_)
  · rw [Set.disjoint_iUnion₂_right]; exact fun i _ => hv.base_piece t₁ i
  · rw [Set.disjoint_iUnion₂_left]; exact fun i _ => (hv.base_piece t₂ i).symm
  · rw [Set.disjoint_iUnion₂_left]
    intro i hi
    rw [Set.disjoint_iUnion₂_right]
    intro i' hi'
    refine hv.piece_cross fun h => hne ?_
    rw [← hi, ← hi', h]

lemma ownedHold_cover {outside : Set ℝ} {base : Fin k → List CakeSlot}
    {piece : ι → List CakeSlot} (hv : PiecesValid outside base piece) (own : ι → Fin k) :
    (⋃ t, slotListSet (ownedHold base piece own t)) = outside := by
  rw [← hv.cover]
  simp_rw [slotListSet_ownedHold, Set.iUnion_union_distrib]
  congr 1
  ext x; simp only [Set.mem_iUnion]
  constructor
  · rintro ⟨t, i, _, hx⟩; exact ⟨i, hx⟩
  · rintro ⟨i, hx⟩; exact ⟨own i, i, rfl, hx⟩

lemma val_ownedHold {outside : Set ℝ} {base : Fin k → List CakeSlot}
    {piece : ι → List CakeSlot} (hv : PiecesValid outside base piece) (own : ι → Fin k)
    (v : CakeValuation) (t : Fin k) :
    v.val (slotListSet (ownedHold base piece own t)) =
      v.val (slotListSet (base t)) +
        ∑ i ∈ Finset.univ.filter (fun i => own i = t), v.val (slotListSet (piece i)) := by
  unfold ownedHold
  have hd : Disjoint (slotListSet (base t))
      (slotListSet ((Finset.univ.filter fun i => own i = t).toList.flatMap piece)) := by
    rw [slotListSet_flatMap, Set.disjoint_iUnion₂_right]
    exact fun i _ => hv.base_piece t i
  rw [slotListSet_append, v.val_union_disjoint hd (measurableSet_slotListSet _)]
  congr 1
  have hflat := slotsDisjoint_flatMap piece hv.piece_disj _
    (Finset.nodup_toList (Finset.univ.filter fun i => own i = t))
    (fun x _ y _ hxy => hv.piece_cross hxy)
  rw [val_slotListSet_eq_sum v _ hflat, sum_map_flatMap, Finset.sum_map_toList]
  exact Finset.sum_congr rfl fun i _ => (val_slotListSet_eq_sum v (piece i) (hv.piece_disj i)).symm

/-- The holding layout of an owner map, with its table computed from recorded values. -/
noncomputable def ownedLayout (base : Fin k → List CakeSlot) (piece : ι → List CakeSlot)
    (own : ι → Fin k) (baseVal : Fin k → Fin k → ℝ) (pieceVal : Fin k → ι → ℝ) : HoldLayout k :=
  ⟨ownedHold base piece own, fun a t =>
    baseVal a t + ∑ i ∈ Finset.univ.filter (fun i => own i = t), pieceVal a i⟩

lemma ownedLayout_valid {n : ℕ} (V : Fin n → CakeValuation) (rd : Fin k → Fin n)
    {outside : Set ℝ} {base : Fin k → List CakeSlot} {piece : ι → List CakeSlot}
    (hv : PiecesValid outside base piece) (own : ι → Fin k)
    {baseVal : Fin k → Fin k → ℝ} {pieceVal : Fin k → ι → ℝ}
    (hbv : ∀ a t, baseVal a t = (V (rd a)).val (slotListSet (base t)))
    (hpv : ∀ a i, pieceVal a i = (V (rd a)).val (slotListSet (piece i))) :
    (ownedLayout base piece own baseVal pieceVal).Valid V rd outside := by
  refine ⟨ownedHold_disj hv own, ownedHold_cross hv own, ownedHold_cover hv own, fun a t => ?_⟩
  change baseVal a t + ∑ i ∈ Finset.univ.filter (fun i => own i = t), pieceVal a i =
    (V (rd a)).val (slotListSet (ownedHold base piece own t))
  rw [val_ownedHold hv own (V (rd a)) t, hbv]
  congr 1
  exact Finset.sum_congr rfl fun i _ => hpv a i

lemma ownedLayout_tbl_sub (base : Fin k → List CakeSlot) (piece : ι → List CakeSlot)
    (own₀ own₁ : ι → Fin k) (baseVal : Fin k → Fin k → ℝ) (pieceVal : Fin k → ι → ℝ)
    (a t : Fin k) :
    (ownedLayout base piece own₁ baseVal pieceVal).tbl a t -
        (ownedLayout base piece own₀ baseVal pieceVal).tbl a t =
      ∑ i, pieceVal a i * ((if own₁ i = t then 1 else 0) - (if own₀ i = t then 1 else 0)) := by
  change (baseVal a t + ∑ i ∈ Finset.univ.filter (fun i => own₁ i = t), pieceVal a i) -
    (baseVal a t + ∑ i ∈ Finset.univ.filter (fun i => own₀ i = t), pieceVal a i) = _
  rw [Finset.sum_filter, Finset.sum_filter, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs <;> ring

end Owned


/-- The movable pieces of a signed exchange: one backup per title, and the two hosts at the depot
`d`, each split into its arm (`X`, `Y`) and the rest of the host. -/
structure ExchangeHosts (k : ℕ) where
  base : Fin k → List CakeSlot
  bk : Fin k → CakeSlot
  d : Fin k
  rest₁ : List CakeSlot
  X : CakeSlot
  rest₂ : List CakeSlot
  Y : CakeSlot

namespace ExchangeHosts

variable {k : ℕ} (Hs : ExchangeHosts k)

/-- Pieces: `inl t` is the backup of `t`; `inr 0, 1, 2, 3` are the rest of host one, the arm `X`,
the rest of host two and the arm `Y`. -/
def piece : Fin k ⊕ Fin 4 → List CakeSlot
  | .inl t => [Hs.bk t]
  | .inr i => ![Hs.rest₁, [Hs.X], Hs.rest₂, [Hs.Y]] i

/-- Owners before the exchange: every backup at home, both hosts at the depot. -/
def own₀ : Fin k ⊕ Fin 4 → Fin k
  | .inl t => t
  | .inr _ => Hs.d

/-- Owners after the exchange: host one with arm `Y` at `j`, host two with arm `X` at `l`, and the
backups of `j` and `l` at the depot. -/
def own₁ (j l : Fin k) : Fin k ⊕ Fin 4 → Fin k
  | .inl t => if t = j ∨ t = l then Hs.d else t
  | .inr i => ![j, l, l, j] i

end ExchangeHosts

/-- Recorded piece values of an exchange from per-piece readings. -/
def exchPieceVal {k : ℕ} (bkVal : Fin k → Fin k → ℝ) (r₁ x r₂ y : Fin k → ℝ) :
    Fin k → Fin k ⊕ Fin 4 → ℝ
  | a, .inl t => bkVal a t
  | a, .inr i => ![r₁ a, x a, r₂ a, y a] i

lemma indicator_bounds (p : Prop) [Decidable p] :
    0 ≤ (if p then (1 : ℝ) else 0) ∧ (if p then (1 : ℝ) else 0) ≤ 1 := by
  split_ifs <;> norm_num

theorem exchangeHosts_err {k : ℕ} (Hs : ExchangeHosts k) (baseVal : Fin k → Fin k → ℝ)
    (bkVal : Fin k → Fin k → ℝ) (r₁ x r₂ y : Fin k → ℝ) (pool : Fin k → ℝ)
    (hpool : ∀ a, 0 < pool a) {e_h : ℝ}
    (hint₁ : ∀ a t, |r₁ a + x a - bkVal a t| ≤ e_h / 4 * pool a)
    (hint₂ : ∀ a t, |r₂ a + y a - bkVal a t| ≤ e_h / 4 * pool a)
    {j l : Fin k} (hjl : j ≠ l) (a t : Fin k) :
    |((ownedLayout Hs.base Hs.piece (Hs.own₁ j l) baseVal (exchPieceVal bkVal r₁ x r₂ y)).tbl a t -
        (ownedLayout Hs.base Hs.piece Hs.own₀ baseVal (exchPieceVal bkVal r₁ x r₂ y)).tbl a t) /
        pool a -
      ((if t = j then (y a - x a) / pool a else 0) - (if t = l then (y a - x a) / pool a else 0))| ≤
      e_h := by
  rw [ownedLayout_tbl_sub, Fintype.sum_sum_type, Fin.sum_univ_four]
  have hown : ∀ c, Hs.own₁ j l (Sum.inl c) = if c = j ∨ c = l then Hs.d else c := fun _ => rfl
  have hinl : (∑ t' : Fin k, exchPieceVal bkVal r₁ x r₂ y a (Sum.inl t') *
      ((if Hs.own₁ j l (Sum.inl t') = t then 1 else 0) -
        (if Hs.own₀ (Sum.inl t') = t then 1 else 0))) =
      bkVal a j * ((if Hs.d = t then 1 else 0) - (if j = t then 1 else 0)) +
      bkVal a l * ((if Hs.d = t then 1 else 0) - (if l = t then 1 else 0)) := by
    rw [Finset.sum_eq_add j l hjl]
    · have hj : Hs.own₁ j l (Sum.inl j) = Hs.d := by rw [hown]; simp
      have hl : Hs.own₁ j l (Sum.inl l) = Hs.d := by rw [hown]; simp
      rw [hj, hl]
      rfl
    · intro c _ hc
      have hc' : Hs.own₁ j l (Sum.inl c) = c := by
        rw [hown]; exact ite_eq_right (by tauto)
      rw [hc']
      change bkVal a c * ((if c = t then 1 else 0) - (if c = t then 1 else 0)) = 0
      rw [sub_self, mul_zero]
    · simp
    · simp
  rw [hinl]
  change |(bkVal a j * ((if Hs.d = t then 1 else 0) - (if j = t then 1 else 0)) +
      bkVal a l * ((if Hs.d = t then 1 else 0) - (if l = t then 1 else 0)) +
      (r₁ a * ((if j = t then 1 else 0) - (if Hs.d = t then 1 else 0)) +
        x a * ((if l = t then 1 else 0) - (if Hs.d = t then 1 else 0)) +
        r₂ a * ((if l = t then 1 else 0) - (if Hs.d = t then 1 else 0)) +
        y a * ((if j = t then 1 else 0) - (if Hs.d = t then 1 else 0)))) / pool a -
      ((if t = j then (y a - x a) / pool a else 0) -
        (if t = l then (y a - x a) / pool a else 0))| ≤ e_h
  set Jt : ℝ := if j = t then 1 else 0 with hJt
  set Lt : ℝ := if l = t then 1 else 0 with hLt
  set Dt : ℝ := if Hs.d = t then 1 else 0 with hDt
  have hp := hpool a
  have hJ : (if t = j then (y a - x a) / pool a else 0) = Jt * ((y a - x a) / pool a) := by
    by_cases h : j = t
    · rw [hJt, ite_eq_left h, ite_eq_left h.symm, one_mul]
    · rw [hJt, ite_eq_right h, ite_eq_right (fun h' => h h'.symm), zero_mul]
  have hL : (if t = l then (y a - x a) / pool a else 0) = Lt * ((y a - x a) / pool a) := by
    by_cases h : l = t
    · rw [hLt, ite_eq_left h, ite_eq_left h.symm, one_mul]
    · rw [hLt, ite_eq_right h, ite_eq_right (fun h' => h h'.symm), zero_mul]
  set A₁ := r₁ a + x a - bkVal a j
  set A₂ := r₂ a + y a - bkVal a l
  have hkey : (bkVal a j * (Dt - Jt) + bkVal a l * (Dt - Lt) +
      (r₁ a * (Jt - Dt) + x a * (Lt - Dt) + r₂ a * (Lt - Dt) + y a * (Jt - Dt))) / pool a -
      (Jt * ((y a - x a) / pool a) - Lt * ((y a - x a) / pool a)) =
      (Jt * A₁ + Lt * A₂ - Dt * (A₁ + A₂)) / pool a := by
    field_simp
    ring
  rw [hJ, hL, hkey, abs_div, abs_of_pos hp, div_le_iff₀ hp]
  have hA₁ := hint₁ a j
  have hA₂ := hint₂ a l
  obtain ⟨hJ0, hJ1⟩ := indicator_bounds (j = t)
  obtain ⟨hL0, hL1⟩ := indicator_bounds (l = t)
  obtain ⟨hD0, hD1⟩ := indicator_bounds (Hs.d = t)
  have e1 : |Jt * A₁| ≤ |A₁| := by
    rw [abs_mul, abs_of_nonneg hJ0]; exact mul_le_of_le_one_left (abs_nonneg _) hJ1
  have e2 : |Lt * A₂| ≤ |A₂| := by
    rw [abs_mul, abs_of_nonneg hL0]; exact mul_le_of_le_one_left (abs_nonneg _) hL1
  have e3 : |Dt * (A₁ + A₂)| ≤ |A₁| + |A₂| := by
    rw [abs_mul, abs_of_nonneg hD0]
    exact (mul_le_of_le_one_left (abs_nonneg _) hD1).trans (abs_add_le _ _)
  calc |Jt * A₁ + Lt * A₂ - Dt * (A₁ + A₂)|
      ≤ |Jt * A₁| + |Lt * A₂| + |Dt * (A₁ + A₂)| := by
        calc _ ≤ |Jt * A₁ + Lt * A₂| + |Dt * (A₁ + A₂)| := abs_sub _ _
          _ ≤ _ := by linarith [abs_add_le (Jt * A₁) (Lt * A₂)]
    _ ≤ 2 * |A₁| + 2 * |A₂| := by linarith
    _ ≤ e_h * pool a := by linarith


/-- The holding layout of an exchange configuration under an owner map. -/
noncomputable def ExchangeHosts.layout {k : ℕ} (Hs : ExchangeHosts k) (own : Fin k ⊕ Fin 4 → Fin k)
    (baseVal bkVal : Fin k → Fin k → ℝ) (r₁ x r₂ y : Fin k → ℝ) : HoldLayout k :=
  ownedLayout Hs.base Hs.piece own baseVal (exchPieceVal bkVal r₁ x r₂ y)

/-- **Installing a signed exchange (Section C.3).** Moving host one with arm `Y` to `j`, host two
with arm `X` to `l`, and the backups of `j` and `l` to the depot gives a valid layout whose table
differs from the saved one by `+y'` at `j`, `-y'` at `l` (`y' = (v(Y) - v(X)) / pool`), up to `e_h`
in paying-bank units whenever every host is within `e_h / 4` of every backup there. -/
theorem exchangeHosts_install {n k : ℕ} (V : Fin n → CakeValuation) (rd : Fin k → Fin n)
    (outside : Set ℝ) (Hs : ExchangeHosts k) (hv : PiecesValid outside Hs.base Hs.piece)
    (baseVal bkVal : Fin k → Fin k → ℝ) (r₁ x r₂ y : Fin k → ℝ)
    (hbase : ∀ a t, baseVal a t = (V (rd a)).val (slotListSet (Hs.base t)))
    (hbk : ∀ a t, bkVal a t = (V (rd a)).val (Hs.bk t).toSet)
    (hr₁ : ∀ a, r₁ a = (V (rd a)).val (slotListSet Hs.rest₁))
    (hx : ∀ a, x a = (V (rd a)).val Hs.X.toSet)
    (hr₂ : ∀ a, r₂ a = (V (rd a)).val (slotListSet Hs.rest₂))
    (hy : ∀ a, y a = (V (rd a)).val Hs.Y.toSet)
    (pool : Fin k → ℝ) (hpool : ∀ a, 0 < pool a) {e_h : ℝ}
    (hint₁ : ∀ a t, |r₁ a + x a - bkVal a t| ≤ e_h / 4 * pool a)
    (hint₂ : ∀ a t, |r₂ a + y a - bkVal a t| ≤ e_h / 4 * pool a) :
    (Hs.layout Hs.own₀ baseVal bkVal r₁ x r₂ y).Valid V rd outside ∧
    (∀ j l, j ≠ l → (Hs.layout (Hs.own₁ j l) baseVal bkVal r₁ x r₂ y).Valid V rd outside) ∧
    (∀ j l, j ≠ l → ∀ a t,
      |((Hs.layout (Hs.own₁ j l) baseVal bkVal r₁ x r₂ y).tbl a t -
          (Hs.layout Hs.own₀ baseVal bkVal r₁ x r₂ y).tbl a t) / pool a -
        ((if t = j then (y a - x a) / pool a else 0) -
          (if t = l then (y a - x a) / pool a else 0))| ≤ e_h) := by
  have hpv : ∀ a i, exchPieceVal bkVal r₁ x r₂ y a i =
      (V (rd a)).val (slotListSet (Hs.piece i)) := by
    intro a i
    rcases i with t | i
    · change bkVal a t = (V (rd a)).val (slotListSet [Hs.bk t])
      rw [slotListSet_singleton, hbk]
    · fin_cases i
      · exact hr₁ a
      · change x a = (V (rd a)).val (slotListSet [Hs.X])
        rw [slotListSet_singleton, hx]
      · exact hr₂ a
      · change y a = (V (rd a)).val (slotListSet [Hs.Y])
        rw [slotListSet_singleton, hy]
  exact ⟨ownedLayout_valid V rd hv _ hbase hpv,
    fun j l _ => ownedLayout_valid V rd hv _ hbase hpv,
    fun j l hjl a t => exchangeHosts_err Hs baseVal bkVal r₁ x r₂ y pool hpool hint₁ hint₂ hjl a t⟩

end LeanCubic.UpperBound.OracleLastStep2
