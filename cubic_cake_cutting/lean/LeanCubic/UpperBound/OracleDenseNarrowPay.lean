import LeanCubic.UpperBound.OracleDensePropBridge

/-!
# Narrowing a failed layout reading to one slot

When the reading of a layout payment in `OracleDenseProp334` fails, Lemma F.2 measures the
indicator of the whole discrepant grant on the saved account. Each slot of the grant can triple
every entry of the held chart, so the chart can grow like `3 ^ (length of the grant)`. To keep the
chart short, this module narrows the failed reading to one slot of the grant first. Narrowing
divides the gap by the length of the grant, so the module also bounds that length, using the last
conjunct of `TK.recutSlotPool_spec`.

1. `Leaves P t` says that every leaf of the query tree `t` satisfies `P`, whatever the replies.
   `spec_and_leaves` adds such a property to a specification, and `spec_of_map` and `spec_and`
   combine specifications.
2. `leaves_recutSlotPool`: along every run, the recut of a pool into grants has at most as many
   extra fragments as the pool has slots. This is the last conjunct of `TK.recutSlotPool_spec`,
   which holds without the hypotheses of that specification.
3. `length_buildIndicatorUnspent_singleton`: Lemma F.2 on one slot triples the chart exactly.
4. `payClosedComparisonsSlot_spec_with_lengths` is `TK.payClosedComparisonsSlot_spec` together
   with `SlotPayLen`. A verified payment has at most `|others| + 1` extra fragments in its grants,
   and a discrepant piece has at most `|others| + 2` slots.
5. `payLayoutNarrow` pays a layout as `OracleDenseProp334.payLayout` does. On a failed reading, it
   first finds the slot of the piece with the largest gap (`TK.bestDiscrepantSlot`, which returns
   the two readings of that slot) and then applies Lemma F.2 to that slot alone. By
   `lay_gap_narrow`, the gap divided by at most `100 k + 10` is still a measured gap.
   `payLayoutNarrow_spec` proves the guarantees of every outcome and the bounds `OutFragBound`:
   a held chart of at most `max 1 (3 |E|)` entries, and grants with at most `|others| + 1` extra
   fragments beyond the holdings.
6. `runPlacementNarrow`, `runProp334ExchangeNarrow` and `runProp335CalibratedNarrow` are the runs
   of `OracleDenseProp334` with the narrowed payment. Their specifications add the bounds `PlFrag`
   and fit in `4/64` of the level budget (`queries_le_budget_narrow`).
   `runProp334ExchangeNarrow_done_any` and `runProp335CalibratedNarrow_done_root` return verified
   outcomes under the hypotheses of `OracleDensePropBridge.exchange_pays_any` and
   `OracleDensePropBridge.onePiece_pays_root`.

What the module leaves to its callers.
* The specifications assume that the pool has at most `100 k + 9` slots besides the run
  (`|others| + 2 ≤ 100 k + 10`). By `narrow_of_le`, `|others| ≤ 50 K + 8` suffices. Under this
  hypothesis the narrowing always runs. On a longer piece, `payLayoutNarrow` falls back to Lemma
  F.2 on the whole piece, as `payLayout` does.
-/

namespace LeanCubic.UpperBound.OracleDenseNarrowPay

open LeanCubic.UpperBound
open LeanCubic.UpperBound.TrialToolkit
open LeanCubic.UpperBound.OracleDenseTypes
open LeanCubic.UpperBound.OracleDenseAuditF5
open LeanCubic.UpperBound.OracleDenseProp334
open Set MeasureTheory
open scoped BigOperators

/-! ## Part 1: Properties of every leaf of a query tree -/

/-- Every leaf of a query tree satisfies `P`, whatever the replies. -/
inductive Leaves {n : ℕ} {α : Type} (P : α → Prop) : RWTree n α → Prop
  | pure {x : α} : P x → Leaves P (.pure x)
  | eval {i : Fin n} {a b : ℝ} {k : ℝ → RWTree n α} :
      (∀ r, Leaves P (k r)) → Leaves P (.eval i a b k)
  | cut {i : Fin n} {a t : ℝ} {k : ℝ → RWTree n α} :
      (∀ r, Leaves P (k r)) → Leaves P (.cut i a t k)

namespace Leaves

variable {n : ℕ} {α β : Type}

lemma triv : ∀ t : RWTree n α, Leaves (fun _ => True) t
  | .pure _ => .pure trivial
  | .eval _ _ _ k => .eval fun r => triv (k r)
  | .cut _ _ _ k => .cut fun r => triv (k r)

lemma mono {P Q : α → Prop} {t : RWTree n α} (h : Leaves P t) (himp : ∀ x, P x → Q x) :
    Leaves Q t := by
  induction h with
  | pure hp => exact .pure (himp _ hp)
  | eval _ ih => exact .eval ih
  | cut _ ih => exact .cut ih

lemma bind {P : α → Prop} {Q : β → Prop} {t : RWTree n α} {f : α → RWTree n β}
    (h : Leaves P t) (hf : ∀ x, P x → Leaves Q (f x)) : Leaves Q (t.bind f) := by
  induction h with
  | pure hp => exact hf _ hp
  | eval _ ih => exact .eval ih
  | cut _ ih => exact .cut ih

lemma map {P : α → Prop} {Q : β → Prop} {t : RWTree n α} {f : α → β}
    (h : Leaves P t) (hf : ∀ x, P x → Q (f x)) : Leaves Q (t.map f) :=
  h.bind fun x hx => .pure (hf x hx)

end Leaves

/-- A specification and a leaf property of the same tree combine. -/
lemma spec_and_leaves {n : ℕ} {α : Type} {V : Fin n → CakeValuation} {P Q : α → Prop} {q : ℕ}
    {t : RWTree n α} (hs : RWTree.Spec V P q t) (hl : Leaves Q t) :
    RWTree.Spec V (fun x => P x ∧ Q x) q t := by
  induction hs with
  | pure hp =>
    cases hl with
    | pure hq => exact .pure ⟨hp, hq⟩
  | eval ha0 hab hb1 _ ih =>
    cases hl with
    | eval hk => exact .eval ha0 hab hb1 (ih (hk _))
  | cut ha0 ha1 ht0 ht1 _ ih =>
    cases hl with
    | cut hk => exact .cut ha0 ha1 ht0 ht1 fun b h1 h2 h3 => ih b h1 h2 h3 (hk b)

/-! ## Part 2: Lengths of the pool recut -/

section Recut

variable {n : ℕ}

lemma leaves_fillOneSlotQuota (r : Fin n) :
    ∀ (wpool : List (CakeSlot × ℝ)) (q : ℝ),
      Leaves (fun res : List CakeSlot × List (CakeSlot × ℝ) =>
        (res.1.length - 1) + res.2.length ≤ wpool.length) (TK.fillOneSlotQuota r q wpool)
  | [], q => by
    simp only [TK.fillOneSlotQuota]
    exact .pure (by simp)
  | (S, vS) :: rest, q => by
    simp only [TK.fillOneSlotQuota]
    split_ifs with h1 h2
    · exact .pure (by simp)
    · exact .cut fun x => .pure (by simp)
    · refine (leaves_fillOneSlotQuota r rest (q - vS)).map fun res hres => ?_
      simp only [List.length_cons] at hres ⊢
      omega

lemma leaves_fillSlotQuotas (r : Fin n) :
    ∀ (qs : List ℝ) (wpool : List (CakeSlot × ℝ)),
      Leaves (fun res : List (List CakeSlot) × List (CakeSlot × ℝ) =>
        res.1.length = qs.length ∧
          (res.1.map fun L => L.length - 1).sum + res.2.length ≤ wpool.length)
        (TK.fillSlotQuotas r qs wpool)
  | [], wpool => by
    simp only [TK.fillSlotQuotas]
    exact .pure ⟨rfl, by simp⟩
  | q :: qs, wpool => by
    simp only [TK.fillSlotQuotas]
    refine (leaves_fillOneSlotQuota r wpool q).bind fun ⟨taken, rem⟩ h1 => ?_
    refine (leaves_fillSlotQuotas r qs rem).map fun ⟨rg, fr⟩ ⟨h2, h3⟩ => ?_
    simp only [List.length_cons, List.map_cons, List.sum_cons] at h1 h2 h3 ⊢
    exact ⟨by rw [h2], by omega⟩

lemma leaves_evalSlotsWithVals (r : Fin n) :
    ∀ pool : List CakeSlot,
      Leaves (fun w : List (CakeSlot × ℝ) => w.length = pool.length) (TK.evalSlotsWithVals r pool)
  | [] => .pure rfl
  | S :: rest => by
    simp only [TK.evalSlotsWithVals]
    exact .eval fun vS => (leaves_evalSlotsWithVals r rest).map fun w hw => by simp [hw]

lemma sum_getElem_eq_sum_map {β : Type} (f : β → ℕ) :
    ∀ (m : ℕ) (gs : List β) (h : gs.length = m),
      (∑ t : Fin m, f (gs[t.val]'(by omega))) = (gs.map f).sum := by
  intro m
  induction m with
  | zero =>
    intro gs h0
    cases gs with
    | nil => simp
    | cons _ _ => simp at h0
  | succ m' ih =>
    intro gs hlen
    cases gs with
    | nil => simp at hlen
    | cons hd tl =>
      have hlen' : tl.length = m' := by simp at hlen; exact hlen
      rw [Fin.sum_univ_succ, List.map_cons, List.sum_cons]
      congr 1
      exact ih tl hlen'

/-- **The recut fragments the pool by at most its length**, whatever the replies. -/
lemma leaves_recutSlotPool (r : Fin n) (pool : List CakeSlot) {m : ℕ} (hm : 0 < m)
    (quota : Fin m → ℝ) :
    Leaves (fun out : Fin m → List CakeSlot => (∑ t, ((out t).length - 1)) ≤ pool.length)
      (TK.recutSlotPool r pool hm quota) := by
  unfold TK.recutSlotPool
  refine (leaves_evalSlotsWithVals r pool).bind fun wpool hw => ?_
  refine (leaves_fillSlotQuotas r (List.ofFn quota) wpool).map
    fun ⟨grants, finalRem⟩ ⟨hlen_g, hlen_sum⟩ => ?_
  dsimp only at hlen_g hlen_sum ⊢
  rw [List.length_ofFn] at hlen_g
  rw [hw] at hlen_sum
  have hbase_eq : ∀ t : Fin m, (grants[t.val]?).getD [] = grants[t.val]'(by omega) := by
    intro t
    have hlt : t.val < grants.length := by omega
    simp [hlt]
  have hsum_grants :=
    sum_getElem_eq_sum_map (fun L : List CakeSlot => L.length - 1) m grants hlen_g
  set tl : Fin m := ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩ with htl
  have hpoint : ∀ t : Fin m,
      (if t.val = m - 1 then (grants[t.val]?).getD [] ++ finalRem.map Prod.fst
        else (grants[t.val]?).getD []).length - 1 ≤
        ((grants[t.val]'(by omega)).length - 1) + (if t = tl then finalRem.length else 0) := by
    intro t
    rw [hbase_eq t]
    by_cases ht : t = tl
    · rw [ht]
      have htv : tl.val = m - 1 := rfl
      simp only [htv, ↓reduceIte, List.length_append, List.length_map]
      omega
    · have htv : t.val ≠ m - 1 := fun h => ht (Fin.ext h)
      simp [ht, htv]
  calc _ ≤ ∑ t : Fin m, (((grants[t.val]'(by omega)).length - 1) +
          (if t = tl then finalRem.length else 0)) := Finset.sum_le_sum fun t _ => hpoint t
    _ = (∑ t : Fin m, ((grants[t.val]'(by omega)).length - 1)) + finalRem.length := by
        rw [Finset.sum_add_distrib, Finset.sum_ite_eq']
        simp
    _ = (grants.map fun L => L.length - 1).sum + finalRem.length := by rw [hsum_grants]
    _ ≤ pool.length := hlen_sum

end Recut

/-! ## Part 3: Lemma F.2 on a single slot -/

lemma length_splitFlaggedBy_false {Title : Type} (e : CakeSlot × (Title → ℝ) × Bool)
    (he : e.2.2 = false) (X : CakeSlot) : (TK.splitFlaggedBy e X).length = 3 := by
  unfold TK.splitFlaggedBy
  rw [he]
  simp

/-- **Lemma F.2 on one slot triples the chart.** -/
theorem length_buildIndicatorUnspent_singleton {Title : Type} [Fintype Title]
    (E : List (TK.WeightedSlot Title)) (X : CakeSlot) (w m : ℝ) :
    (TK.buildIndicatorUnspent E [X] w m).length = 3 * E.length := by
  unfold TK.buildIndicatorUnspent
  simp only [List.length_map, TK.splitFlaggedByList]
  induction E with
  | nil => simp
  | cons e E ih =>
    rw [List.map_cons, List.flatMap_cons, List.length_append, ih,
      length_splitFlaggedBy_false _ rfl, List.length_cons]
    ring

/-! ## Part 4: Fragment bounds of a pool payment (Lemma A.3) -/

/-- Fragment bounds of a pool payment whose pool has `P` slots besides the run: a verified
payment splits the pool into grants with at most `P + 1` extra fragments in total, and a
discrepant piece has at most `P + 2` slots. -/
def SlotPayLen {Buyer Title : Type} [Fintype Title] (P : ℕ) :
    TK.SlotPaymentOutcome Buyer Title → Prop
  | .verified grants _ _ _ => (∑ l, ((grants l).length - 1)) ≤ P + 1
  | .discrepant piece _ _ _ => piece.length ≤ P + 2

/-- The fragment bounds hold at every leaf of the payment, whatever the replies. -/
lemma leaves_payClosedComparisonsSlot {n k : ℕ} {Buyer Title : Type}
    [Fintype Buyer] [DecidableEq Buyer] [Fintype Title] [DecidableEq Title]
    (hk : 0 < k) (rd : Buyer → Fin n) (runSlot : CakeSlot) (otherSlots : List CakeSlot)
    (bankVal : Buyer → ℝ) (runRefVal : ℝ) (G : BipOpenGraph Buyer Title) (p : Title → ℝ)
    (i_ref : Buyer) (titleEquiv : Fin k ≃ Title) (h τ' : ℝ) :
    Leaves (SlotPayLen otherSlots.length)
      (TK.payClosedComparisonsSlot hk rd runSlot otherSlots bankVal runRefVal G p i_ref
        titleEquiv h τ') := by
  classical
  unfold TK.payClosedComparisonsSlot
  dsimp only
  refine (Leaves.triv _).bind fun x_tail _ => ?_
  refine (leaves_recutSlotPool _ _ hk _).bind fun outSlots hlen => ?_
  refine (Leaves.triv _).bind fun tailFn _ => ?_
  refine (Leaves.triv _).bind fun obs _ => ?_
  simp only [List.length_cons] at hlen
  split
  · exact .pure (by simp [SlotPayLen])
  · split
    · next hFailEdge =>
      refine (Leaves.triv _).map fun pieceFn _ => ?_
      simp only [SlotPayLen]
      have h1 := Finset.single_le_sum (f := fun t : Fin k => (outSlots t).length - 1)
        (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ (titleEquiv.symm (Classical.choose hFailEdge).2))
      omega
    · refine .pure ?_
      simp only [SlotPayLen]
      rw [Equiv.sum_comp titleEquiv.symm (fun t => (outSlots t).length - 1)]
      exact hlen

/-- **Lemma A.3 on a pool, with fragment bounds.** This is `TK.payClosedComparisonsSlot_spec`
together with `SlotPayLen`: a verified payment fragments the grants by at most
`otherSlots.length + 1` slots in total, and a discrepant piece has at most
`otherSlots.length + 2` slots. -/
theorem payClosedComparisonsSlot_spec_with_lengths {n k : ℕ} {Buyer Title : Type}
    [Fintype Buyer] [DecidableEq Buyer] [Fintype Title] [DecidableEq Title]
    (V : Fin n → CakeValuation)
    (hk : 0 < k)
    (hCardB : Fintype.card Buyer = k)
    (rd : Buyer → Fin n)
    (i_ref : Buyer)
    (runSlot : CakeSlot) (otherSlots : List CakeSlot)
    (hpw_pool : (runSlot :: otherSlots).Pairwise (fun S₁ S₂ => Disjoint S₁.toSet S₂.toSet))
    (bankVal : Buyer → ℝ) (runRefVal : ℝ)
    (hbankVal : ∀ i : Buyer, bankVal i = (V (rd i)).val (TK.slotListSet (runSlot :: otherSlots)))
    (hbank_pos : ∀ i : Buyer, 0 < bankVal i)
    (hrunRef : runRefVal = (V (rd i_ref)).val runSlot.toSet)
    (hrun_pos : 0 < runRefVal)
    (G : BipOpenGraph Buyer Title)
    (A : Buyer → Title → ℝ)
    (M : Buyer ≃ Title) (p : Title → ℝ)
    (designated : Finset (Buyer × Title))
    (titleEquiv : Fin k ≃ Title)
    {h τ' : ℝ}
    (hM : G.IsPerfectMatching M)
    (hp_supp : G.IsSupportingSubsidy (fun i l => A i l / bankVal i) M p)
    (hp_sum : ∑ l : Title, p l ≤ 1 / 4)
    (hdesig_sub : designated ⊆ G.edges)
    (hdesig_slack : ∀ i l, (i, l) ∈ designated →
      h ≤ BipOpenGraph.supportSlack (fun i' l' => A i' l' / bankVal i') M p i l)
    (hh_pos : 0 < h)
    (hτ'_pos : 0 < τ') :
    let B_set := TK.slotListSet (runSlot :: otherSlots)
    let refBank := bankVal i_ref
    let b := paymentRefTailFrac h runRefVal refBank
    let e := paymentReadTol τ' b
    let P_len := otherSlots.length + 1
    0 < b ∧ 0 < e ∧
    RWTree.Spec V
      (fun out =>
        (match out with
        | .verified grants tail openGrantVal tailVal =>
            (∀ l : Title, (grants l).Pairwise (fun S₁ S₂ => Disjoint S₁.toSet S₂.toSet)) ∧
            tail.toSet ⊆ runSlot.toSet ∧
            Pairwise (fun l₁ l₂ : Title =>
              Disjoint (TK.slotListSet (grants l₁)) (TK.slotListSet (grants l₂))) ∧
            (∀ l : Title, Disjoint (TK.slotListSet (grants l)) tail.toSet) ∧
            (⋃ l : Title, TK.slotListSet (grants l)) ∪ tail.toSet = B_set ∧
            (∀ i : Buyer, tailVal i = (V (rd i)).val tail.toSet) ∧
            (∀ i l, (i, l) ∈ G.edges →
              openGrantVal i l = (V (rd i)).val (TK.slotListSet (grants l))) ∧
            (∀ i : Buyer, 0 < (V (rd i)).val tail.toSet) ∧
            (∀ i l, (i, l) ∈ G.edges →
              (A i l + (V (rd i)).val (TK.slotListSet (grants l))) -
                (A i (M i) + (V (rd i)).val (TK.slotListSet (grants (M i)))) ≤
                τ' * (V (rd i)).val tail.toSet) ∧
            (∀ i l, (i, l) ∈ designated →
              30 * (V (rd i)).val tail.toSet <
                (A i (M i) + (V (rd i)).val (TK.slotListSet (grants (M i)))) -
                  (A i l + (V (rd i)).val (TK.slotListSet (grants l))))
        | .discrepant piece pieceVal i₁ i₂ =>
            piece.Pairwise (fun S₁ S₂ => Disjoint S₁.toSet S₂.toSet) ∧
            TK.slotListSet piece ⊆ B_set ∧
            (∀ i : Buyer, pieceVal i = (V (rd i)).val (TK.slotListSet piece)) ∧
            e ≤ |pieceVal i₂ / bankVal i₂ - pieceVal i₁ / bankVal i₁|) ∧
        SlotPayLen otherSlots.length out)
      (1 + P_len + 3 * k + 2 * k * P_len + ∑ l : Title, ((G.readers l).image rd).card)
      (TK.payClosedComparisonsSlot hk rd runSlot otherSlots bankVal runRefVal G p i_ref
        titleEquiv h τ') := by
  obtain ⟨hb, he, hs⟩ := TK.payClosedComparisonsSlot_spec V hk hCardB rd i_ref runSlot
    otherSlots hpw_pool bankVal runRefVal hbankVal hbank_pos hrunRef hrun_pos G A M p designated
    titleEquiv hM hp_supp hp_sum hdesig_sub hdesig_slack hh_pos hτ'_pos
  exact ⟨hb, he, spec_and_leaves hs (leaves_payClosedComparisonsSlot hk rd runSlot otherSlots
    bankVal runRefVal G p i_ref titleEquiv h τ')⟩

/-! ## Part 5: Two facts about specifications -/

section SpecFacts

variable {n : ℕ} {V : Fin n → CakeValuation}

/-- A specification of a mapped tree is a specification of the tree. -/
lemma spec_of_map {α β : Type} {P : β → Prop} {f : α → β} :
    ∀ (t : RWTree n α) {q : ℕ}, RWTree.Spec V P q (t.map f) →
      RWTree.Spec V (fun x => P (f x)) q t := by
  intro t
  induction t with
  | pure x =>
    intro q h
    change RWTree.Spec V P q (.pure (f x)) at h
    cases h with
    | pure hp => exact .pure hp
  | eval i a b k ih =>
    intro q h
    change RWTree.Spec V P q (.eval i a b fun r => (k r).map f) at h
    cases h with
    | eval ha0 hab hb1 hk => exact .eval ha0 hab hb1 (ih _ hk)
  | cut i a t k ih =>
    intro q h
    change RWTree.Spec V P q (.cut i a t fun r => (k r).map f) at h
    cases h with
    | cut ha0 ha1 ht0 ht1 hk =>
      exact .cut ha0 ha1 ht0 ht1 fun b h1 h2 h3 => ih b (hk b h1 h2 h3)

/-- Two specifications of the same tree combine, with the budget of the first. -/
lemma spec_and {α : Type} {P Q : α → Prop} {q q' : ℕ} {t : RWTree n α}
    (h₁ : RWTree.Spec V P q t) (h₂ : RWTree.Spec V Q q' t) :
    RWTree.Spec V (fun x => P x ∧ Q x) q t := by
  induction h₁ generalizing q' with
  | pure hp =>
    cases h₂ with
    | pure hq => exact .pure ⟨hp, hq⟩
  | eval ha0 hab hb1 _ ih =>
    cases h₂ with
    | eval _ _ _ hk => exact .eval ha0 hab hb1 (ih hk)
  | cut ha0 ha1 ht0 ht1 _ ih =>
    cases h₂ with
    | cut _ _ _ _ hk =>
      exact .cut ha0 ha1 ht0 ht1 fun b h1 h2 h3 => ih b h1 h2 h3 (hk b h1 h2 h3)

end SpecFacts

/-! ## Part 6: The measured gap of one slot -/

section Gap

variable {n K k : ℕ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {j₀ : ℕ}

/-- The reading tolerance of a layout payment is at least `N^{-2083} / 400`. -/
lemma readTol_ge (hinp : inp.Valid j₀ V) (hdense : inp.j ≤ GlobalComplexity.levelsH K)
    {h run bank : ℝ} (hh : ypow k 2000 ≤ h) (hbank : 0 < bank) (hrun : ypow k 40 * bank ≤ run) :
    ypow k 2083 / 400 ≤
      paymentReadTol (payTol K k inp.j) (paymentRefTailFrac h run bank) := by
  have hk : 1 ≤ k := by have := hinp.two_le_k; omega
  have hτ := payTol_ge hinp hdense
  have hb : ypow k 2000 / 40 ≤ paymentRefTailFrac h run bank := by
    unfold paymentRefTailFrac
    have h1 := ypow_le_one hk 2000
    have h40 := ypow_anti hk (show 40 ≤ 2000 by norm_num)
    have hr : ypow k 40 ≤ run / bank := by rw [le_div_iff₀ hbank]; linarith
    have h40p := ypow_pos hk 40
    refine le_min (le_min (by linarith) (by linarith)) (by linarith)
  have hmin : ypow k 83 ≤ min (payTol K k inp.j) 1 :=
    le_min hτ (by linarith [ypow_le_one hk 83])
  have hb0 : 0 ≤ ypow k 2000 / 40 := by have := (ypow_pos hk 2000).le; positivity
  unfold paymentReadTol
  rw [ypow_add' k (rfl : 83 + 2000 = 2083)]
  have h83 := (ypow_pos hk 83).le
  have := mul_le_mul hmin hb hb0 (le_trans h83 hmin)
  linarith

/-- **A failed reading narrowed to one slot of a piece of at most `100 k + 10` slots is still a
measured gap** after Lemma F.2 loses the residual floor `N^{-84}`. -/
lemma lay_gap_narrow (hinp : inp.Valid j₀ V) (hdense : inp.j ≤ GlobalComplexity.levelsH K)
    {h run bank : ℝ} (hh : ypow k 2000 ≤ h) (hbank : 0 < bank) (hrun : ypow k 40 * bank ≤ run)
    {len : ℕ} (hlen0 : 0 < len) (hlen : len ≤ 100 * k + 10) :
    gGap k ≤ ypow k 84 *
      (paymentReadTol (payTol K k inp.j) (paymentRefTailFrac h run bank) / len) / 2 := by
  have hk : 1 ≤ k := by have := hinp.two_le_k; omega
  have he := readTol_ge hinp hdense hh hbank hrun
  generalize paymentReadTol (payTol K k inp.j) (paymentRefTailFrac h run bank) = e at he
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hlen0' : (0 : ℝ) < len := by exact_mod_cast hlen0
  have hlen' : (len : ℝ) ≤ 110 * k := by
    have : (len : ℝ) ≤ 100 * k + 10 := by exact_mod_cast hlen
    linarith
  have hky := k_mul_y hk
  rw [← ypow_one] at hky
  have hy1 := ypow_pos hk 1
  unfold gGap
  rw [ypow_add' k (show 2167 + 16833 = 19000 by norm_num),
    ypow_add' k (show 84 + 2083 = 2167 by norm_num),
    ypow_add' k (show 2 + 16831 = 16833 by norm_num), ypow_add' k (show 1 + 1 = 2 by norm_num)]
  have h16 := ypow_le_one hk 16831
  have h16p := (ypow_pos hk 16831).le
  generalize ypow k 16831 = z at h16 h16p
  have h84 := ypow_pos hk 84
  have h2083 := ypow_pos hk 2083
  generalize ypow k 84 = a at h84 ⊢
  generalize ypow k 2083 = c at h2083 he ⊢
  generalize ypow k 1 = y at hky hy1 ⊢
  -- `a c y² z ≤ a c / (800 len)`, since `800 len y² ≤ 88000 k y² = 88 y ≤ 1`.
  have hac : 0 < a * c := mul_pos h84 h2083
  have hy : y ≤ 1 / 1000 := by
    have : (k : ℝ) * y ≤ k * (1 / 1000) := by rw [hky]; nlinarith
    exact le_of_mul_le_mul_left this (by linarith)
  have hlenyy : 800 * len * (y * y) ≤ 1 := by
    have e1 : 800 * (len : ℝ) * (y * y) ≤ 800 * (110 * k) * (y * y) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have e2 : 800 * (110 * (k : ℝ)) * (y * y) = 88000 * (k * y) * y := by ring
    rw [hky] at e2
    nlinarith
  have hrhs : a * c / (800 * len) ≤ a * (e / len) / 2 := by
    rw [div_le_iff₀ (by positivity)]
    have : a * (e / len) / 2 * (800 * len) = 400 * a * e := by field_simp; ring
    rw [this]
    nlinarith
  have hlhs : a * c * (y * y * z) ≤ a * c / (800 * len) := by
    rw [le_div_iff₀ (by positivity)]
    have e3 : y * y * z ≤ y * y := by nlinarith [mul_nonneg hy1.le hy1.le]
    have e4 : a * c * (y * y * z) * (800 * len) ≤ a * c * (y * y) * (800 * len) := by
      have : 0 ≤ a * c * (800 * len) := by positivity
      nlinarith
    nlinarith
  calc a * c * (y * y * z) = a * c * (y * y * z) := rfl
    _ ≤ a * (e / len) / 2 := hlhs.trans hrhs

end Gap

/-! ## Part 7: Paying a layout and narrowing a failed reading to one slot -/

/-- Fragment and chart-length bounds of an outcome. Its grants have at most `G_extra` extra
fragments beyond the slots `baseLen` of the holdings, and the held chart of a division has at
most `E_cap` entries. A division may also keep the saved grants `g₀`. -/
def OutFragBound {k : ℕ} (E_cap G_extra : ℕ) (baseLen : Fin k → ℕ) (g₀ : Fin k → List CakeSlot) :
    EnclosedLevelOutcome k → Prop
  | .completed grants _ => (∑ l, ((grants l).length - 1)) ≤ (∑ l, baseLen l) + G_extra
  | .continued grants _ _ _ _ => (∑ l, ((grants l).length - 1)) ≤ (∑ l, baseLen l) + G_extra
  | .earlyDivision acct _ => acct.E.length ≤ E_cap ∧
      ((∑ l, ((acct.grants l).length - 1)) ≤ (∑ l, baseLen l) + G_extra ∨ acct.grants = g₀)
  | .discrepancy _ _ _ => True

/-- The bounds survive more room in the holdings. -/
lemma OutFragBound.mono {k : ℕ} {E_cap G_extra : ℕ} {b b' : Fin k → ℕ}
    {g₀ : Fin k → List CakeSlot} (hb : ∑ l, b l ≤ ∑ l, b' l) :
    ∀ {out : EnclosedLevelOutcome k}, OutFragBound E_cap G_extra b g₀ out →
      OutFragBound E_cap G_extra b' g₀ out
  | .completed _ _, h => le_trans h (Nat.add_le_add_right hb _)
  | .continued _ _ _ _ _, h => le_trans h (Nat.add_le_add_right hb _)
  | .earlyDivision _ _, h => ⟨h.1, h.2.imp_left fun h' => le_trans h' (Nat.add_le_add_right hb _)⟩
  | .discrepancy _ _ _, _ => trivial

open Classical in
/-- **Paying a layout, with a failed reading narrowed to one slot.** As
`OracleDenseProp334.payLayout`, except that a failed reading of a piece of at most `100 k + 10`
slots first finds one slot `X` of the piece on which the two rows still differ by the gap divided
by the length of the piece (`TK.bestDiscrepantSlot`, which also returns the two readings of `X`).
Lemma F.2 then measures the indicator of `X` alone on the saved account, which triples the held
chart. -/
noncomputable def payLayoutNarrow {n K k : ℕ} (inp : EnclosedLevelInput n K k) (L : PayLayout k)
    (pl : LPlan k) : RWTree n (EnclosedLevelOutcome k) :=
  (TK.payClosedComparisonsSlot L.hk inp.reader L.run L.others L.bankVal L.runRef inp.G pl.p
      inp.r_ref pl.titleEquiv pl.h (payTol K k inp.j)).bind fun out =>
    match out with
    | .verified grants tail ogv _ =>
        .pure (if pl.G'.IsElementary then
          .continued (fun l => L.hold l ++ grants l) tail pl.G' pl.M
            (fun a b => pl.sc a b + ogv a b)
        else
          .earlyDivision ⟨fun l => L.hold l ++ grants l, [tailEntry tail], pl.G', pl.M⟩ .graph)
    | .discrepant piece pv i₁ i₂ =>
        if piece.length ≤ 100 * k + 10 ∧
            0 < |pv i₂ / L.bankVal i₂ - pv i₁ / L.bankVal i₁| then
          (TK.bestDiscrepantSlot (inp.reader i₁) (inp.reader i₂) (L.bankVal i₁) (L.bankVal i₂)
              piece).map fun res =>
            .earlyDivision ⟨L.acct.grants,
              TK.buildIndicatorUnspent L.acct.E [res.1] ((N_prec k)⁻¹ ^ TK.c_r_trial)
                ((res.2.1 / L.bankVal i₁ + res.2.2 / L.bankVal i₂) / 2),
              L.acct.G_div, L.acct.M_acct⟩ (.measured i₁ i₂)
        else
          .pure (.earlyDivision ⟨L.acct.grants,
            TK.buildIndicatorUnspent L.acct.E piece ((N_prec k)⁻¹ ^ TK.c_r_trial)
              ((pv i₁ / L.bankVal i₁ + pv i₂ / L.bankVal i₂) / 2), L.acct.G_div, L.acct.M_acct⟩
            (.measured i₁ i₂))

/-- Query count of a narrowed layout payment: the payment, and two readings of each slot of a
discrepant piece. -/
noncomputable def payCostNarrow {n K k : ℕ} (inp : EnclosedLevelInput n K k) (L : PayLayout k) :
    ℕ :=
  payCost inp L + 2 * (L.others.length + 2)

section PayLayoutNarrowSpec

variable {n K k : ℕ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {j₀ : ℕ}

/-- The narrowing hypothesis holds for a pool of at most `50 K + 9` slots, since `K < 2 k`. -/
lemma narrow_of_le (hinp : inp.Valid j₀ V) {others : List CakeSlot}
    (h : others.length ≤ 50 * K + 8) : others.length + 2 ≤ 100 * k + 10 := by
  have := hinp.K_lt
  omega

/-- The grants of a payment on top of holdings have at most the pool's fragments beyond the
holdings. -/
lemma sum_append_frag (hold grants : Fin k → List CakeSlot) {P : ℕ}
    (h : (∑ l, ((grants l).length - 1)) ≤ P) :
    (∑ l, ((hold l ++ grants l).length - 1)) ≤ (∑ l, (hold l).length) + P := by
  calc (∑ l, ((hold l ++ grants l).length - 1))
      ≤ ∑ l, ((hold l).length + ((grants l).length - 1)) :=
        Finset.sum_le_sum fun l _ => by rw [List.length_append]; omega
    _ = (∑ l, (hold l).length) + ∑ l, ((grants l).length - 1) := Finset.sum_add_distrib
    _ ≤ (∑ l, (hold l).length) + P := Nat.add_le_add_left h _

/-- **The narrowed layout payment meets the outcome guarantees and keeps the chart short.** When
the pool has at most `100 k + 9` slots, every outcome meets its guarantees, the held chart of a
division has at most `max 1 (3 |E|)` entries, and the grants have at most `|others| + 1` extra
fragments beyond the holdings. -/
theorem payLayoutNarrow_spec (C_w : ℝ) (hCw : 0 ≤ C_w) (hinp : inp.Valid j₀ V)
    (hdense : inp.j ≤ GlobalComplexity.levelsH K) {L : PayLayout k} {pl : LPlan k}
    (hL : L.Valid V inp) (hsc : ScOK V inp L pl) (hcert : LCert inp L.bankVal pl)
    (hnar : L.others.length + 2 ≤ 100 * k + 10) :
    RWTree.Spec V (fun out => out.Sem C_w V inp ∧
        OutFragBound (max 1 (3 * L.acct.E.length)) (L.others.length + 1)
          (fun l => (L.hold l).length) L.acct.grants out)
      (payCostNarrow inp L) (payLayoutNarrow inp L pl) := by
  classical
  have hk : 1 ≤ k := L.hk
  set A : Fin k → Fin k → ℝ := fun a l => inp.score V L.hold a l with hA_def
  set τ' := payTol K k inp.j with hτ'
  have hbank_pos : ∀ a, 0 < L.bankVal a := bank_pos_of hL
  have hbank : ∀ a, L.bankVal a = (V (inp.reader a)).val (TK.slotListSet (L.run :: L.others)) :=
    hL.bank
  have hrun_pos : 0 < L.runRef := by
    have := hbank_pos inp.r_ref
    have h40 := ypow_pos hk 40
    have := hL.run_frac
    nlinarith
  have hMG : inp.G.IsPerfectMatching pl.M := fun a => hcert.G'_sub (hcert.matching a)
  have hbv : ∀ a l, (a, l) ∈ inp.G.edges → A a l / L.bankVal a = pl.sc a l / L.bankVal a := by
    intro a l hal; rw [hsc a l hal]
  have hsupp : inp.G.IsSupportingSubsidy (fun a l => A a l / L.bankVal a) pl.M pl.p := by
    refine ⟨hcert.supp.1, fun a l hal => ?_⟩
    have := hcert.supp.2 a l hal
    simp only at this ⊢
    rw [hbv a l hal, hbv a (pl.M a) (hMG a)]
    exact this
  have hslack : ∀ a l, (a, l) ∈ inp.G.edges \ pl.G'.edges →
      pl.h ≤ BipOpenGraph.supportSlack (fun a' l' => A a' l' / L.bankVal a') pl.M pl.p a l := by
    intro a l hal
    have := hcert.slack a l hal
    unfold BipOpenGraph.supportSlack at this ⊢
    beta_reduce at this ⊢
    rw [hbv a l (Finset.mem_sdiff.mp hal).1, hbv a (pl.M a) (hMG a)]
    exact this
  have hh_pos : 0 < pl.h := lt_of_lt_of_le (ypow_pos hk 2000) hcert.h_floor
  have hτ_pos : 0 < τ' := payTol_pos hinp hdense
  obtain ⟨-, he_pos, hspec⟩ := payClosedComparisonsSlot_spec_with_lengths V L.hk
    (Fintype.card_fin k) inp.reader inp.r_ref L.run L.others hL.pool_pw L.bankVal L.runRef hbank
    hbank_pos hL.runRef hrun_pos inp.G A pl.M pl.p (inp.G.edges \ pl.G'.edges) pl.titleEquiv hMG
    hsupp hcert.p_sum Finset.sdiff_subset hslack hh_pos hτ_pos
  have hbudget : 1 + (L.others.length + 1) + 3 * k + 2 * k * (L.others.length + 1) +
      ∑ l, ((inp.G.readers l).image inp.reader).card ≤ payCost inp L := by
    have h2 := sum_image_readers_le inp (G := inp.G) subset_rfl
    unfold payCost
    omega
  have hold := payLayout_spec C_w hCw hinp hdense hL hsc hcert
  unfold payLayout at hold
  have hcomb := spec_and (spec_of_map _ hold) (hspec.mono_budget hbudget)
  unfold payLayoutNarrow payCostNarrow
  refine hcomb.bind fun out ⟨hsemOld, horig, hlen⟩ => ?_
  cases out with
  | verified grants tail ogv tv =>
    have hgr := sum_append_frag L.hold grants (P := L.others.length + 1) hlen
    refine .pure ⟨hsemOld, ?_⟩
    split
    · exact hgr
    · exact ⟨by simp, Or.inl hgr⟩
  | discrepant piece pv i₁ i₂ =>
    obtain ⟨hd1, hd2, hd3, hd4⟩ := horig
    have hplen : piece.length ≤ L.others.length + 2 := hlen
    have hcond : piece.length ≤ 100 * k + 10 ∧
        0 < |pv i₂ / L.bankVal i₂ - pv i₁ / L.bankVal i₁| :=
      ⟨by omega, lt_of_lt_of_le he_pos hd4⟩
    dsimp only
    rw [ite_eq_left hcond]
    have hgap0 : paymentReadTol (payTol K k inp.j) (paymentRefTailFrac pl.h L.runRef
        (L.bankVal inp.r_ref)) ≤
        |(V (inp.reader i₂)).val (TK.slotListSet piece) / L.bankVal i₂ -
          (V (inp.reader i₁)).val (TK.slotListSet piece) / L.bankVal i₁| := by
      rw [← hd3, ← hd3]; exact hd4
    refine ((TK.singleSlotOfDiscrepantPiece_spec V (inp.reader i₁) (inp.reader i₂)
      (L.bankVal i₁) (L.bankVal i₂) piece hd1 he_pos hgap0).mono_budget
      (by omega : 2 * piece.length ≤ 2 * (L.others.length + 2))).map
      fun res ⟨hmem, hsub, hv1, hv2, hg⟩ => ?_
    have hacct := hL.acct_valid
    set E₁ := L.acct.E with hE₁
    have hE₁set : TK.wslotSet E₁ = TK.slotListSet (L.run :: L.others) := hL.pool_set.symm
    have hpwE : (E₁.map TK.WeightedSlot.slot).Pairwise fun S T => Disjoint S.toSet T.toSet :=
      hacct.cover.rest_pw
    have hsubX : TK.slotListSet [res.1] ⊆ TK.wslotSet E₁ := by
      rw [TK.slotListSet_singleton, hE₁set]; exact hsub.trans hd2
    have hva : 0 < (V (inp.reader i₁)).val (TK.wslotSet E₁) := by
      have := hbank_pos i₁; rw [hbank] at this; rw [hE₁set]; exact this
    have hvb : 0 < (V (inp.reader i₂)).val (TK.wslotSet E₁) := by
      have := hbank_pos i₂; rw [hbank] at this; rw [hE₁set]; exact this
    have hw : (0 : ℝ) < (N_prec k)⁻¹ ^ TK.c_r_trial := floor_pos hk
    obtain ⟨f1, f2, f3, f4, f5, -, f7, f8, -, -, f11⟩ := TK.wslot_lemma_F2_full_bank [res.1] hw
      hpwE hsubX (fun e he => hacct.residual_floor e he)
      (fun e he => residual_le_one (hacct.refund_nonneg e he))
      (fun e he l => hacct.refund_nonneg e he l) (V (inp.reader i₁)) (V (inp.reader i₂)) hva hvb
    have hm : (res.2.1 / L.bankVal i₁ + res.2.2 / L.bankVal i₂) / 2 =
        ((V (inp.reader i₁)).val (TK.slotListSet [res.1]) /
            (V (inp.reader i₁)).val (TK.wslotSet E₁) +
          (V (inp.reader i₂)).val (TK.slotListSet [res.1]) /
            (V (inp.reader i₂)).val (TK.wslotSet E₁)) / 2 := by
      rw [hv1, hv2, hbank, hbank, ← hE₁set, TK.slotListSet_singleton]
    refine ⟨?_, ?_⟩
    · simp only [EnclosedLevelOutcome.Sem]
      rw [hm]
      refine ⟨valid_of_chart hacct f1 f2 f3 f4 f5 (fun e he => (f7 e he).1) f8, ?_, ?_⟩
      · intro a
        simp only [EnclosedAccount.effVal, f3]
        exact hL.acct_pos a
      · rw [gGap_eq]
        unfold EnclosedAccount.effMean EnclosedAccount.effVal
        refine le_trans ?_ f11
        have hlen0 : 0 < piece.length := List.length_pos_of_mem hmem
        have hgap := lay_gap_narrow hinp hdense hcert.h_floor (hbank_pos inp.r_ref) hL.run_frac
          hlen0 hcond.1
        have hq : |(V (inp.reader i₂)).val res.1.toSet / L.bankVal i₂ -
              (V (inp.reader i₁)).val res.1.toSet / L.bankVal i₁| =
            |(V (inp.reader i₁)).val (TK.slotListSet [res.1]) /
                (V (inp.reader i₁)).val (TK.wslotSet E₁) -
              (V (inp.reader i₂)).val (TK.slotListSet [res.1]) /
                (V (inp.reader i₂)).val (TK.wslotSet E₁)| := by
          rw [abs_sub_comm, hbank, hbank, ← hE₁set, TK.slotListSet_singleton]
        rw [hq] at hg
        rw [floor_eq]
        have h84 := (ypow_pos hk 84).le
        have := mul_le_mul_of_nonneg_left hg h84
        linarith
    · refine ⟨?_, Or.inr rfl⟩
      change (TK.buildIndicatorUnspent E₁ [res.1] _ _).length ≤ _
      rw [length_buildIndicatorUnspent_singleton]
      exact le_max_right _ _

end PayLayoutNarrowSpec

/-! ## Part 8: Choosing a placement and paying it with a narrowed failed reading -/

open Classical in
/-- **Choose a placement and pay it**, as `OracleDenseProp334.runPlacement`, with the layout paid
by `payLayoutNarrow`. -/
noncomputable def runPlacementNarrow {n K k m : ℕ} {ι C : Type} [Fintype ι]
    (inp : EnclosedLevelInput n K k) (P : Placement k m ι C) : RWTree n (PlOutcome k) :=
  (readHold inp (P.hold P.c₀)).bind fun T₀ =>
  (readBank inp P.pool).bind fun bank =>
  (readSlotIn (inp.reader inp.r_ref) P.run).bind fun rr =>
  (readProbes inp P.probes).bind fun pv =>
    if hM : inp.G.perfectMatchings.Nonempty then
      if hsel : ∃ c, ModelOK inp hM (P.mdl T₀ bank pv c) (P.thr c) then
        (readHold inp (P.hold (Classical.choose hsel))).bind fun T₁ =>
          if hpl : ypow k 40 * bank inp.r_ref ≤ rr ∧
              ∃ pl : LPlan k, LCert inp bank pl ∧ pl.sc = T₁ then
            (payLayoutNarrow inp (P.layout (Classical.choose hsel) bank rr)
              (Classical.choose hpl.2)).map PlOutcome.done
          else .pure .declined
      else .pure .declined
    else .pure .declined

/-- Fragment and chart-length bounds of a placement outcome. -/
def PlFrag {k : ℕ} (E_cap G_extra : ℕ) (baseLen : Fin k → ℕ)
    (g₀ : Fin k → List CakeSlot) : PlOutcome k → Prop
  | .done out => OutFragBound E_cap G_extra baseLen g₀ out
  | .declined => True

section PlacementNarrowSpec

variable {n K k m : ℕ} {ι C : Type} [Fintype ι] [Fintype C]
  {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {j₀ : ℕ}

/-- Queries of a placement whose payment narrows a failed reading. -/
noncomputable def costNarrow (inp : EnclosedLevelInput n K k) (P : Placement k m ι C) :
    ℕ :=
  readCost inp (P.hold P.c₀) + (P.pool.length * k + (1 + (m * k + (P.maxRead inp +
    (P.payQ inp + 2 * (P.others.length + 2))))))

lemma costNarrow_eq (inp : EnclosedLevelInput n K k) (P : Placement k m ι C) :
    costNarrow inp P = P.cost inp + 2 * (P.others.length + 2) := by
  unfold costNarrow Placement.cost
  omega

/-- **A placement with a narrowed payment returns a valid outcome, pays when it should, and keeps
the chart short.** As `OracleDenseProp334.runPlacement_spec`, and moreover, when every holding has
at most `B` slots and the pool at most `100 k + 9`, a verified return has a held chart of at most
`max 1 (3 |E|)` entries and grants with at most `|others| + 1` extra fragments beyond `k B`. -/
theorem runPlacementNarrow_spec (C_w : ℝ) (hCw : 0 ≤ C_w) (hinp : inp.Valid j₀ V)
    (hdense : inp.j ≤ GlobalComplexity.levelsH K) {P : Placement k m ι C} (hP : P.Valid V inp)
    (hnar : P.others.length + 2 ≤ 100 * k + 10) {B : ℕ} (hB : ∀ c t, (P.hold c t).length ≤ B) :
    RWTree.Spec V (fun o => o.Sem C_w V inp ∧
        (∀ hM : inp.G.perfectMatchings.Nonempty, P.Pays V inp hM → ∃ out, o = .done out) ∧
        PlFrag (max 1 (3 * P.acct.E.length)) (P.others.length + 1) (fun _ => B) P.acct.grants o)
      (costNarrow inp P) (runPlacementNarrow inp P) := by
  classical
  have hcov0 := hP.cover P.c₀
  unfold runPlacementNarrow costNarrow
  refine (readHold_spec V inp (fun t => hcov0.grants_pw t)).bind fun T₀ hT₀ => ?_
  refine (readBank_spec V inp hP.pool_pw).bind fun bank hbank => ?_
  refine (readSlotIn_spec V _ P.run).bind fun rr hrr => ?_
  refine (readProbes_spec V inp P.probes).bind fun pv hpv => ?_
  have hbank' : bank = P.bankTrue V inp := funext hbank
  have hpv' : pv = P.pvTrue V inp := funext fun i => funext fun a => hpv i a
  subst hT₀ hbank' hpv'
  by_cases hM : inp.G.perfectMatchings.Nonempty
  · rw [dite_eq_left hM]
    by_cases hsel : ∃ c, ModelOK inp hM (P.model V inp c) (P.thr c)
    · have hsel' : ∃ c, ModelOK inp hM (P.mdl (gTable V inp (P.hold P.c₀)) (P.bankTrue V inp)
          (P.pvTrue V inp) c) (P.thr c) := hsel
      rw [dite_eq_left hsel']
      set c := Classical.choose hsel' with hc
      have hcspec : ModelOK inp hM (P.model V inp c) (P.thr c) := Classical.choose_spec hsel'
      have hcov := hP.cover c
      have hle : readCost inp (P.hold c) ≤ P.maxRead inp :=
        Finset.le_sup (f := fun c => readCost inp (P.hold c)) (Finset.mem_univ c)
      refine ((readHold_spec V inp (fun t => hcov.grants_pw t)).bind
        (q₂ := P.payQ inp + 2 * (P.others.length + 2))
        fun T₁ hT₁ => ?_).mono_budget (Nat.add_le_add_right hle _)
      subst hT₁
      by_cases hpl : ypow k 40 * P.bankTrue V inp inp.r_ref ≤ rr ∧
          ∃ pl : LPlan k, LCert inp (P.bankTrue V inp) pl ∧ pl.sc = gTable V inp (P.hold c)
      · rw [dite_eq_left hpl]
        obtain ⟨hcert, hsc⟩ := Classical.choose_spec hpl.2
        have hL : (P.layout c (P.bankTrue V inp) rr).Valid V inp := by
          refine ⟨hP.acct_valid, hP.acct_pos, hP.pool_pw, hP.pool_set, hcov, fun a => rfl, ?_,
            hpl.1⟩
          rw [hrr]; rfl
        have hscOK : ScOK V inp (P.layout c (P.bankTrue V inp) rr) (Classical.choose hpl.2) := by
          intro a b hab
          rw [hsc]
          unfold gTable
          rw [ite_eq_left hab]
          rfl
        have hsum : ∑ l, (P.hold c l).length ≤ ∑ _l : Fin k, B :=
          Finset.sum_le_sum fun l _ => hB c l
        refine RWTree.Spec.map (payLayoutNarrow_spec C_w hCw hinp hdense hL hscOK hcert hnar)
          fun out ⟨hout, hfrag⟩ => ⟨hout, fun _ _ => ⟨out, rfl⟩, OutFragBound.mono hsum hfrag⟩
      · rw [dite_eq_right hpl]
        refine .pure ⟨trivial, fun hM' hpays => ?_, trivial⟩
        exfalso
        apply hpl
        refine ⟨?_, hpays.plan c hcspec⟩
        rw [hrr]; exact hpays.run_frac
    · have hsel' : ¬ ∃ c, ModelOK inp hM (P.mdl (gTable V inp (P.hold P.c₀)) (P.bankTrue V inp)
          (P.pvTrue V inp) c) (P.thr c) := hsel
      rw [dite_eq_right hsel']
      exact .pure ⟨trivial, fun hM' hpays => absurd hpays.sel hsel, trivial⟩
  · rw [dite_eq_right hM]
    exact .pure ⟨trivial, fun hM' _ => absurd hM' hM, trivial⟩

end PlacementNarrowSpec

/-! ## Part 9: The query budget and the two entry points -/

section EntryNarrow

variable {n K k : ℕ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {j₀ : ℕ}

/-- The extra readings of a narrowed failed reading fit in `1/64` of the level budget, so a
placement that fits in `3/64` with them fits in `4/64`. -/
theorem queries_le_budget_narrow {C_w : ℝ} {c : ℕ} (hCw : C_w_334 * c ≤ C_w)
    (hinp : inp.Valid j₀ V) (hdense : inp.j ≤ GlobalComplexity.levelsH K) {q x : ℕ}
    (hq : q ≤ c * (k + inp.activeEdges.card)) (hx : x ≤ c) :
    ((q + x : ℕ) : ℝ) ≤ (4 / 64 : ℝ) * levelWorkBudget C_w K inp.j := by
  have h3 := queries_le_budget hCw hinp hdense hq
  have hKA := OracleDenseAuditF5.K_le_budgetA hinp hdense
  have hK1 : (1 : ℝ) ≤ K := by
    have := hinp.two_le_k
    have := hinp.k_le
    exact_mod_cast (show 1 ≤ K by omega)
  have hpow : (1 : ℝ) ≤ (128 : ℝ) ^ (inp.j - 1) := one_le_pow₀ (by norm_num)
  have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg c
  have hCw' : 13000 * (c : ℝ) ≤ C_w := by unfold C_w_334 at hCw; exact hCw
  have hCw0 : 0 ≤ C_w := le_trans (by positivity) hCw'
  have hxR : (x : ℝ) ≤ c := by exact_mod_cast hx
  rw [levelWorkBudget_eq_budgetA] at h3 ⊢
  set A := GlobalComplexity.budgetA K (inp.j - 1)
  have hA1 : 1 ≤ A := hK1.trans hKA
  have e1 : C_w * 1 ≤ C_w * (128 : ℝ) ^ (inp.j - 1) := mul_le_mul_of_nonneg_left hpow hCw0
  have e2 : C_w * (128 : ℝ) ^ (inp.j - 1) * 1 ≤ C_w * (128 : ℝ) ^ (inp.j - 1) * A :=
    mul_le_mul_of_nonneg_left hA1 (by positivity)
  push_cast
  linarith

/-- **The funded signed exchange of Proposition 3.3.4, with a narrowed failed reading.** -/
noncomputable def runProp334ExchangeNarrow (inp : EnclosedLevelInput n K k) (hk : 0 < k)
    (acct : EnclosedAccount k) (run : CakeSlot) (others : List CakeSlot)
    (Hs : OracleLastStep2.ExchangeHosts k) (η lam : ℝ) : RWTree n (PlOutcome k) :=
  runPlacementNarrow inp (exchangePlacement hk acct run others Hs η lam)

/-- **The calibrated one-piece placement of Proposition 3.3.5, with a narrowed failed
reading.** -/
noncomputable def runProp335CalibratedNarrow (inp : EnclosedLevelInput n K k) (hk : 0 < k)
    (acct : EnclosedAccount k) (run : CakeSlot) (others : List CakeSlot) (O : OnePiece k)
    (lam : ℝ) : RWTree n (PlOutcome k) :=
  runPlacementNarrow inp (onePiecePlacement hk acct run others O lam)

/-- **Specification of the narrowed exchange.** As `runProp334Exchange_spec`, within `4/64` of
the level budget, and every verified return keeps the held chart at most `max 1 (3 |E|)` entries
long and its grants within `|others| + 1` extra fragments beyond the holdings. -/
theorem runProp334ExchangeNarrow_spec {C_w : ℝ} (hinp : inp.Valid j₀ V)
    (hdense : inp.j ≤ GlobalComplexity.levelsH K) (hk : 0 < k) {acct : EnclosedAccount k}
    {run : CakeSlot} {others : List CakeSlot} {Hs : OracleLastStep2.ExchangeHosts k} {η lam : ℝ}
    (hP : (exchangePlacement hk acct run others Hs η lam).Valid V inp)
    {B₀ Lp L : ℕ} (hB₀ : ∀ t, (Hs.base t).length ≤ B₀) (h1 : Hs.rest₁.length ≤ Lp)
    (h2 : Hs.rest₂.length ≤ Lp) (hLp : 1 ≤ Lp) (hL : others.length + 1 ≤ L)
    (hCw : C_w_334 * ((2 * (B₀ + 7 * Lp) + 4 * L + 2 + 9 : ℕ) : ℝ) ≤ C_w)
    (hnar : others.length + 2 ≤ 100 * k + 10) :
    SpecDep V (fun o q => (q : ℝ) ≤ (4 / 64 : ℝ) * levelWorkBudget C_w K inp.j ∧
        o.Sem C_w V inp ∧
        (∀ hM : inp.G.perfectMatchings.Nonempty,
          (exchangePlacement hk acct run others Hs η lam).Pays V inp hM → ∃ out, o = .done out) ∧
        PlFrag (max 1 (3 * acct.E.length)) (others.length + 1) (fun _ => B₀ + 7 * Lp)
          acct.grants o)
      (runProp334ExchangeNarrow inp hk acct run others Hs η lam) := by
  have hCw0 : 0 ≤ C_w := le_trans (by unfold C_w_334; positivity) hCw
  have hhold := exchange_hold_le hk acct run others Hs η lam hB₀ h1 h2 hLp
  have hspec := runPlacementNarrow_spec C_w hCw0 hinp hdense hP hnar hhold
  have hcost := Placement.cost_le (inp := inp) hk hhold hL
  refine (SpecDep.of_spec hspec).mono fun o q ⟨⟨hsem, hpay, hfrag⟩, hq⟩ =>
    ⟨?_, hsem, hpay, hfrag⟩
  rw [costNarrow_eq] at hq
  have hb := queries_le_budget_narrow hCw hinp hdense hcost (x := 2 * (others.length + 2))
    (by omega)
  have hq' : (q : ℝ) ≤ (((exchangePlacement hk acct run others Hs η lam).cost inp +
      2 * (others.length + 2) : ℕ) : ℝ) := by exact_mod_cast hq
  exact hq'.trans hb

/-- **Specification of the narrowed one-piece placement**, as for the exchange. -/
theorem runProp335CalibratedNarrow_spec {C_w : ℝ} (hinp : inp.Valid j₀ V)
    (hdense : inp.j ≤ GlobalComplexity.levelsH K) (hk : 0 < k) {acct : EnclosedAccount k}
    {run : CakeSlot} {others : List CakeSlot} {O : OnePiece k} {lam : ℝ}
    (hP : (onePiecePlacement hk acct run others O lam).Valid V inp)
    {B₀ Lp L : ℕ} (hB₀ : ∀ t, (O.base t).length ≤ B₀) (hD : ∀ s, (O.D s).length ≤ Lp)
    (hLp : 1 ≤ Lp) (hL : others.length + 1 ≤ L)
    (hCw : C_w_334 * ((2 * (B₀ + 3 * Lp) + 4 * L + 2 + 9 : ℕ) : ℝ) ≤ C_w)
    (hnar : others.length + 2 ≤ 100 * k + 10) :
    SpecDep V (fun o q => (q : ℝ) ≤ (4 / 64 : ℝ) * levelWorkBudget C_w K inp.j ∧
        o.Sem C_w V inp ∧
        (∀ hM : inp.G.perfectMatchings.Nonempty,
          (onePiecePlacement hk acct run others O lam).Pays V inp hM → ∃ out, o = .done out) ∧
        PlFrag (max 1 (3 * acct.E.length)) (others.length + 1) (fun _ => B₀ + 3 * Lp)
          acct.grants o)
      (runProp335CalibratedNarrow inp hk acct run others O lam) := by
  have hCw0 : 0 ≤ C_w := le_trans (by unfold C_w_334; positivity) hCw
  have hhold := onePiece_hold_le hk acct run others O lam hB₀ hD hLp
  have hspec := runPlacementNarrow_spec C_w hCw0 hinp hdense hP hnar hhold
  have hcost := Placement.cost_le (inp := inp) hk hhold hL
  refine (SpecDep.of_spec hspec).mono fun o q ⟨⟨hsem, hpay, hfrag⟩, hq⟩ =>
    ⟨?_, hsem, hpay, hfrag⟩
  rw [costNarrow_eq] at hq
  have hb := queries_le_budget_narrow hCw hinp hdense hcost (x := 2 * (others.length + 2))
    (by omega)
  have hq' : (q : ℝ) ≤ (((onePiecePlacement hk acct run others O lam).cost inp +
      2 * (others.length + 2) : ℕ) : ℝ) := by exact_mod_cast hq
  exact hq'.trans hb

end EntryNarrow

/-! ## Part 10: The narrowed runs return verified outcomes -/

section RunsNarrow

variable {n K k : ℕ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {j₀ : ℕ}

/-- **The narrowed exchange run of Proposition 3.3.4 returns a short verified outcome at every
dense level.** By `OracleDensePropBridge.exchange_pays_any` the placement pays, so the outcome is
`.done`, and `runProp334ExchangeNarrow_spec` bounds its chart and grants. -/
theorem runProp334ExchangeNarrow_done_any {C_w : ℝ} (hinp : inp.Valid j₀ V)
    (hdense : inp.j ≤ GlobalComplexity.levelsH K)
    (hroute : inp.j = 1 ∨
      (inp.G.numEdges : ℝ) ≤ 500 * GlobalComplexity.budgetA K (inp.j - 1) ∨
      OracleEncBotFull.ActivePublicNotRetained K inp)
    (hk : 0 < k) {acct : EnclosedAccount k}
    {run : CakeSlot} {others : List CakeSlot} {Hs : OracleLastStep2.ExchangeHosts k} {η lam : ℝ}
    (hP : (exchangePlacement hk acct run others Hs η lam).Valid V inp)
    {B₀ Lp L : ℕ} (hB₀ : ∀ t, (Hs.base t).length ≤ B₀) (h1 : Hs.rest₁.length ≤ Lp)
    (h2 : Hs.rest₂.length ≤ Lp) (hLp : 1 ≤ Lp) (hL : others.length + 1 ≤ L)
    (hCw : C_w_334 * ((2 * (B₀ + 7 * Lp) + 4 * L + 2 + 9 : ℕ) : ℝ) ≤ C_w)
    (hnar : others.length + 2 ≤ 100 * k + 10)
    (hrun : ypow k 40 * inp.mval V inp.r_ref (TK.slotListSet (run :: others)) ≤
      inp.mval V inp.r_ref run.toSet)
    {C_star : ℝ} (hC_star : 1 ≤ C_star)
    (hscale : ScaleConditions C_star K (GlobalComplexity.cutoffD K inp.j))
    {R_B R_T : Finset (Fin k)} (hret : inp.G.IsRetainedHeavyComponent
      (GlobalComplexity.cutoffD K inp.j) (OracleDensePropBridge.retCutNat K inp.j) R_B R_T)
    {g : ℝ} (hg : 0 < g)
    (hrange : ∃ i₁ ∈ R_B, ∃ i₂ ∈ R_B,
      g ≤ exZ V inp (run :: others) Hs i₂ - exZ V inp (run :: others) Hs i₁)
    (hlam : lam = g / (1600 * ((k : ℝ) + 1)) / (10 ^ 7 * ((K : ℝ) + 1) ^ 3))
    (hη0 : 0 < η) (hηle : η ≤ lam / (100 * ((K : ℝ) + 1)))
    {e_h : ℝ} (he_h : 0 ≤ e_h)
    (hint₁ : ∀ a t, |inp.mval V a (TK.slotListSet Hs.rest₁) + inp.mval V a Hs.X.toSet -
      inp.mval V a (Hs.bk t).toSet| ≤ e_h / 4 * inp.mval V a (TK.slotListSet (run :: others)))
    (hint₂ : ∀ a t, |inp.mval V a (TK.slotListSet Hs.rest₂) + inp.mval V a Hs.Y.toSet -
      inp.mval V a (Hs.bk t).toSet| ≤ e_h / 4 * inp.mval V a (TK.slotListSet (run :: others)))
    (hηfl : (k : ℝ) * ypow k 2000 ≤ η) (hlamfl : (k : ℝ) * ypow k 2000 ≤ lam - 2 * k * e_h)
    {M₀ : Fin k ≃ Fin k} (hM₀ : inp.G.IsPerfectMatching M₀) {t₀ zmax : ℝ}
    (ht₀ : ∀ a, inp.G.rowShortfall (exBase V inp (run :: others) Hs) M₀ a ≤ t₀)
    (hz : ∀ a, |exZ V inp (run :: others) Hs a| ≤ zmax) (ht0 : 0 ≤ t₀)
    (haff : 8 * (k : ℝ) ^ 2 * (t₀ + 2 * zmax + 2 * e_h) ≤ 1) :
    SpecDep V (fun o q => (q : ℝ) ≤ (4 / 64 : ℝ) * levelWorkBudget C_w K inp.j ∧
        o.Sem C_w V inp ∧ (∃ out, o = .done out) ∧
        PlFrag (max 1 (3 * acct.E.length)) (others.length + 1) (fun _ => B₀ + 7 * Lp)
          acct.grants o)
      (runProp334ExchangeNarrow inp hk acct run others Hs η lam) := by
  have hM := OracleDensePrelim.perfectMatchings_nonempty hinp
  have hpays := OracleDensePropBridge.exchange_pays_any hinp hdense hroute hk hP hM hrun hC_star
    hscale hret hg hrange hlam hη0 hηle he_h hint₁ hint₂ hηfl hlamfl hM₀ ht₀ hz ht0 haff
  exact (runProp334ExchangeNarrow_spec hinp hdense hk hP hB₀ h1 h2 hLp hL hCw hnar).mono
    fun _ _ ⟨hq, hsem, hdone, hfrag⟩ => ⟨hq, hsem, hdone hM hpays, hfrag⟩

/-- **The narrowed one-piece run of Proposition 3.3.5 returns a short verified outcome at a root
entrance**, by `OracleDensePropBridge.onePiece_pays_root`. -/
theorem runProp335CalibratedNarrow_done_root {C_w : ℝ} (hinp : inp.Valid j₀ V)
    (hdense : inp.j ≤ GlobalComplexity.levelsH K)
    (hroot : inp.j = 1 ∨
      (inp.G.numEdges : ℝ) ≤ 500 * GlobalComplexity.budgetA K (inp.j - 1))
    (hk : 0 < k) {acct : EnclosedAccount k}
    {run : CakeSlot} {others : List CakeSlot} {O : OnePiece k} {lam : ℝ}
    (hP : (onePiecePlacement hk acct run others O lam).Valid V inp)
    {B₀ Lp L : ℕ} (hB₀ : ∀ t, (O.base t).length ≤ B₀) (hD : ∀ s, (O.D s).length ≤ Lp)
    (hLp : 1 ≤ Lp) (hL : others.length + 1 ≤ L)
    (hCw : C_w_334 * ((2 * (B₀ + 3 * Lp) + 4 * L + 2 + 9 : ℕ) : ℝ) ≤ C_w)
    (hnar : others.length + 2 ≤ 100 * k + 10)
    (hrun : ypow k 40 * inp.mval V inp.r_ref (TK.slotListSet (run :: others)) ≤
      inp.mval V inp.r_ref run.toSet)
    {C_star : ℝ} (hC_star : 1 ≤ C_star)
    (hscale : ScaleConditions C_star K (GlobalComplexity.cutoffD K inp.j))
    {r : Fin k} (hJ : O.J ⊆ inp.G.neighbors r)
    (hJcard : 10 * GlobalComplexity.cutoffD K inp.j ≤ O.J.card)
    {g₀ e : ℝ} (hg₀ : 0 < g₀) (he : 0 ≤ e) (he_le : e ≤ g₀ / 1000)
    (hlam : lam = g₀ / (10000 * (k : ℝ)))
    (hmax : ∃ j ∈ O.J, ∃ i ∈ inp.G.readers j, g₀ ≤ |opZ V inp (run :: others) O i|)
    (hneutral : ∀ j ∈ O.J, (((GlobalComplexity.cutoffD K inp.j : ℕ) : ℝ) / 2) ≤
      (((inp.G.readers j).filter fun i => |opZ V inp (run :: others) O i| ≤ e).card : ℝ))
    (hprotected : ∀ j ∈ O.J, ∀ i ∈ inp.G.readers j,
      |opZ V inp (run :: others) O i| ≤ e ∨
        inp.G.IsProtectedIncidence (GlobalComplexity.cutoffD K inp.j) i j)
    {e_D : ℝ} (he_D : 0 ≤ e_D)
    (hDQ : ∀ h ∈ O.J, h ≠ O.h₀ → ∀ a, |inp.mval V a (TK.slotListSet (O.D h)) -
      inp.mval V a O.Qc.toSet| ≤ e_D * inp.mval V a (TK.slotListSet (run :: others)))
    (hlamfl : (k : ℝ) * ypow k 2000 ≤ lam - 2 * k * e_D)
    {M₀ : Fin k ≃ Fin k} (hM₀ : inp.G.IsPerfectMatching M₀) {t₀ zmax : ℝ}
    (ht₀ : ∀ a, inp.G.rowShortfall (opBase V inp (run :: others) O) M₀ a ≤ t₀)
    (hz : ∀ a, |opZ V inp (run :: others) O a| ≤ zmax) (ht0 : 0 ≤ t₀)
    (haff : 8 * (k : ℝ) ^ 2 * (t₀ + 2 * zmax + 2 * e_D) ≤ 1) :
    SpecDep V (fun o q => (q : ℝ) ≤ (4 / 64 : ℝ) * levelWorkBudget C_w K inp.j ∧
        o.Sem C_w V inp ∧ (∃ out, o = .done out) ∧
        PlFrag (max 1 (3 * acct.E.length)) (others.length + 1) (fun _ => B₀ + 3 * Lp)
          acct.grants o)
      (runProp335CalibratedNarrow inp hk acct run others O lam) := by
  have hM := OracleDensePrelim.perfectMatchings_nonempty hinp
  have hpays := OracleDensePropBridge.onePiece_pays_root hinp hdense hroot hk hP hM hrun hC_star
    hscale hJ hJcard hg₀ he he_le hlam hmax hneutral hprotected he_D hDQ hlamfl hM₀ ht₀ hz ht0
    haff
  exact (runProp335CalibratedNarrow_spec hinp hdense hk hP hB₀ hD hLp hL hCw hnar).mono
    fun _ _ ⟨hq, hsem, hdone, hfrag⟩ => ⟨hq, hsem, hdone hM hpays, hfrag⟩

end RunsNarrow

end LeanCubic.UpperBound.OracleDenseNarrowPay
