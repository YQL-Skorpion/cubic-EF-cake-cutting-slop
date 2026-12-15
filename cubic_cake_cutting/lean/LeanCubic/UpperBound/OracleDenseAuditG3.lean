import LeanCubic.UpperBound.OracleDenseTypes
import LeanCubic.UpperBound.AuditAndSettlement

/-!
# Appendix G.3 for a dense level: lifting a stopped layout in the incoming measures

The dense audit (Section F.5) is split into sub-specifications. This module is the one that keeps
the child's outcome (Appendix G.3). Given the two stopped layout records of a dense level-`j` call,
it settles the layout's reserve, reads the resulting physical pieces in the incoming measures of
the call, and lifts the child's outcome to an outcome of the call:

* a list of continuations to a continuation, a graph division or a null division;
* a completion to a completion;
* an unspent account to an unspent account of the call (graph, null or measured);
* a discrepancy on the child's slot to a measured division on the intact entrance account.

Every returned outcome is certified by the readings themselves, so its guarantee
`EnclosedLevelOutcome.Sem` holds without any assumption on how the child's model relates to the
call's measures. When a reading fails, the paper continues with the anchor and the small-tail
exits of Section F.5, which belong to other sub-specifications. In that case this module returns
an explicit hand-off (`G3Result.handoff`).

The extension `DenseAuditExtData` and `DenseAuditExtValid` record what the preliminary stage of
Section F.2 knows about the layouts beyond `DensePrelimState.Valid`: (a) each layout is already a
valid unspent account, (b) the child's table is converted from the call's table through recorded
debit intervals on the working slot, and (c) the recorded readings and size bounds. The audit's
soundness uses only the recorded readings of the placed pieces. The coverage theorems at the end
use (b) and (c) to show when the audit verifies an outcome:
* a discrepancy that the first child of a layout finds on `W_a` (`auditLayout_verifies_discrepancy`);
* every outcome of a first child that stopped, when the call's readers see the child's model
  exactly (`auditLayout_verifies_exact`);
* a list of continuations of any length in the same regime, following the witnesses of
  Section F.1 (`auditLayout_verifies_exact_continuation`).

The main result is `runDenseAuditG3_spec`.
-/

namespace LeanCubic.UpperBound.OracleDenseAuditG3

open LeanCubic.UpperBound
open LeanCubic.UpperBound.TrialToolkit
open LeanCubic.UpperBound.OracleDenseTypes
open Set MeasureTheory
open scoped BigOperators

/-! ## Part 1: Covers of a set by grants and held pieces -/

section Covers

variable {k : ℕ}

lemma mem_slotListSet {L : List CakeSlot} {x : ℝ} :
    x ∈ TK.slotListSet L ↔ ∃ S ∈ L, x ∈ S.toSet := by
  simp [TK.slotListSet]

lemma subset_slotListSet {L : List CakeSlot} {S : CakeSlot} (h : S ∈ L) :
    S.toSet ⊆ TK.slotListSet L :=
  fun _ hx => mem_slotListSet.mpr ⟨S, h, hx⟩

lemma slotListSet_subset_iff {L : List CakeSlot} {X : Set ℝ} :
    TK.slotListSet L ⊆ X ↔ ∀ S ∈ L, S.toSet ⊆ X := by
  constructor
  · intro h S hS
    exact (subset_slotListSet hS).trans h
  · intro h x hx
    obtain ⟨S, hS, hxS⟩ := mem_slotListSet.mp hx
    exact h S hS hxS

lemma disjoint_slotListSet_left {L : List CakeSlot} {X : Set ℝ} :
    Disjoint (TK.slotListSet L) X ↔ ∀ S ∈ L, Disjoint S.toSet X := by
  constructor
  · intro h S hS
    exact h.mono_left (subset_slotListSet hS)
  · intro h
    rw [Set.disjoint_left]
    intro x hx hxX
    obtain ⟨S, hS, hxS⟩ := mem_slotListSet.mp hx
    exact Set.disjoint_left.mp (h S hS) hxS hxX

lemma slotListSet_perm {L L' : List CakeSlot} (h : L.Perm L') :
    TK.slotListSet L = TK.slotListSet L' := by
  ext x
  simp only [mem_slotListSet]
  exact ⟨fun ⟨S, hS, hx⟩ => ⟨S, h.subset hS, hx⟩, fun ⟨S, hS, hx⟩ => ⟨S, h.symm.subset hS, hx⟩⟩

/-- The grants `g` and the held pieces `rest` partition the set `X`. This is `SlotCover` for an
arbitrary set, so that a list of reserve slots can be refined as well. -/
structure SetCover (X : Set ℝ) (g : Fin k → List CakeSlot) (rest : List CakeSlot) : Prop where
  grants_pw : ∀ b, (g b).Pairwise fun S T => Disjoint S.toSet T.toSet
  rest_pw : rest.Pairwise fun S T => Disjoint S.toSet T.toSet
  grants_disj : Pairwise fun b₁ b₂ =>
    Disjoint (TK.slotListSet (g b₁)) (TK.slotListSet (g b₂))
  grants_rest_disj : ∀ b, Disjoint (TK.slotListSet (g b)) (TK.slotListSet rest)
  cover : (⋃ b, TK.slotListSet (g b)) ∪ TK.slotListSet rest = X

namespace SetCover

variable {X : Set ℝ} {g g₁ g₂ : Fin k → List CakeSlot} {rest rest₁ rest₂ : List CakeSlot}

lemma ofSlotCover {W : CakeSlot} (h : SlotCover W g rest) : SetCover W.toSet g rest :=
  ⟨h.grants_pw, h.rest_pw, h.grants_disj, h.grants_rest_disj, h.cover⟩

lemma toSlotCover {W : CakeSlot} (h : SetCover W.toSet g rest) : SlotCover W g rest :=
  ⟨h.grants_pw, h.rest_pw, h.grants_disj, h.grants_rest_disj, h.cover⟩

lemma grant_subset (h : SetCover X g rest) (b : Fin k) : TK.slotListSet (g b) ⊆ X := by
  rw [← h.cover]
  exact Set.subset_union_of_subset_left (Set.subset_iUnion (fun b => TK.slotListSet (g b)) b) _

lemma rest_subset (h : SetCover X g rest) : TK.slotListSet rest ⊆ X := by
  rw [← h.cover]
  exact Set.subset_union_right

lemma perm (h : SetCover X g rest) {rest' : List CakeSlot} (hp : rest.Perm rest') :
    SetCover X g rest' where
  grants_pw := h.grants_pw
  rest_pw := (List.Perm.pairwise_iff (fun {_ _} hd => Disjoint.symm hd) hp).mp h.rest_pw
  grants_disj := h.grants_disj
  grants_rest_disj := fun b => by rw [← slotListSet_perm hp]; exact h.grants_rest_disj b
  cover := by rw [← slotListSet_perm hp]; exact h.cover

/-- Refining the held pieces `Xs` by a cover of their union. -/
lemma refine {Xs : List CakeSlot} (h₁ : SetCover X g₁ (Xs ++ rest₁))
    (h₂ : SetCover (TK.slotListSet Xs) g₂ rest₂) :
    SetCover X (fun b => g₁ b ++ g₂ b) (rest₂ ++ rest₁) := by
  set Y := TK.slotListSet Xs
  have hpw := List.pairwise_append.mp h₁.rest_pw
  have hYR : Disjoint Y (TK.slotListSet rest₁) := by
    rw [disjoint_slotListSet_left]
    intro S hS
    rw [disjoint_comm, disjoint_slotListSet_left]
    intro T hT
    exact (hpw.2.2 S hS T hT).symm
  have hg₁ : ∀ b, Disjoint (TK.slotListSet (g₁ b)) Y ∧
      Disjoint (TK.slotListSet (g₁ b)) (TK.slotListSet rest₁) := by
    intro b
    have := h₁.grants_rest_disj b
    rw [TK.slotListSet_append] at this
    exact ⟨this.mono_right Set.subset_union_left, this.mono_right Set.subset_union_right⟩
  have hg₂ : ∀ b, TK.slotListSet (g₂ b) ⊆ Y := h₂.grant_subset
  have hr₂ : TK.slotListSet rest₂ ⊆ Y := h₂.rest_subset
  refine ⟨fun b => ?_, ?_, fun b₁ b₂ hne => ?_, fun b => ?_, ?_⟩
  · refine List.pairwise_append.mpr ⟨h₁.grants_pw b, h₂.grants_pw b, fun S hS T hT => ?_⟩
    exact ((hg₁ b).1.mono (subset_slotListSet hS) ((subset_slotListSet hT).trans (hg₂ b)))
  · refine List.pairwise_append.mpr ⟨h₂.rest_pw, hpw.2.1, fun S hS T hT => ?_⟩
    exact hYR.mono ((subset_slotListSet hS).trans hr₂) (subset_slotListSet hT)
  · dsimp only
    rw [TK.slotListSet_append, TK.slotListSet_append]
    refine Disjoint.union_left (Disjoint.union_right (h₁.grants_disj hne) ?_)
      (Disjoint.union_right ?_ (h₂.grants_disj hne))
    · exact (hg₁ b₁).1.mono_right (hg₂ b₂)
    · exact ((hg₁ b₂).1.mono_right (hg₂ b₁)).symm
  · show Disjoint (TK.slotListSet (g₁ b ++ g₂ b)) (TK.slotListSet (rest₂ ++ rest₁))
    rw [TK.slotListSet_append, TK.slotListSet_append]
    refine Disjoint.union_left (Disjoint.union_right ((hg₁ b).1.mono_right hr₂) (hg₁ b).2)
      (Disjoint.union_right (h₂.grants_rest_disj b) (hYR.mono_left (hg₂ b)))
  · have hc₂ := h₂.cover
    calc (⋃ b, TK.slotListSet (g₁ b ++ g₂ b)) ∪ TK.slotListSet (rest₂ ++ rest₁)
        = (⋃ b, TK.slotListSet (g₁ b)) ∪
            (((⋃ b, TK.slotListSet (g₂ b)) ∪ TK.slotListSet rest₂) ∪ TK.slotListSet rest₁) := by
          ext x
          simp only [Set.mem_union, Set.mem_iUnion, TK.slotListSet_append]
          constructor
          · rintro (⟨b, hb | hb⟩ | hb | hb)
            · exact Or.inl ⟨b, hb⟩
            · exact Or.inr (Or.inl (Or.inl ⟨b, hb⟩))
            · exact Or.inr (Or.inl (Or.inr hb))
            · exact Or.inr (Or.inr hb)
          · rintro (⟨b, hb⟩ | (⟨b, hb⟩ | hb) | hb)
            · exact Or.inl ⟨b, Or.inl hb⟩
            · exact Or.inl ⟨b, Or.inr hb⟩
            · exact Or.inr (Or.inl hb)
            · exact Or.inr (Or.inr hb)
      _ = (⋃ b, TK.slotListSet (g₁ b)) ∪ (Y ∪ TK.slotListSet rest₁) := by rw [hc₂]
      _ = X := by rw [← h₁.cover, TK.slotListSet_append]

/-- A pairwise disjoint list held whole. -/
lemma held (rest : List CakeSlot) (hpw : rest.Pairwise fun S T => Disjoint S.toSet T.toSet) :
    SetCover (TK.slotListSet rest) (fun _ : Fin k => []) rest :=
  ⟨fun _ => List.Pairwise.nil, hpw, fun _ _ _ => by simp, fun _ => by simp, by simp⟩

/-- A slot cut into one piece per title. -/
lemma ofPartition (S : CakeSlot) (sub : Fin k → CakeSlot)
    (hdisj : Pairwise fun t₁ t₂ : Fin k => Disjoint (sub t₁).toSet (sub t₂).toSet)
    (hunion : (⋃ t, (sub t).toSet) = S.toSet) :
    SetCover S.toSet (fun t => [sub t]) [] :=
  ⟨fun _ => List.pairwise_singleton _ _, List.Pairwise.nil,
    fun t₁ t₂ hne => by simpa using hdisj hne, fun _ => by simp, by simpa using hunion⟩

lemma grants_union_eq (h : SetCover X g []) : (⋃ b, TK.slotListSet (g b)) = X := by
  simpa using h.cover

end SetCover

/-- The value of a list of pairwise disjoint slots is the sum of their values. -/
lemma val_slotListSet_of_pw (v : CakeValuation) {L : List CakeSlot}
    (hpw : L.Pairwise fun S T => Disjoint S.toSet T.toSet) :
    v.val (TK.slotListSet L) = (L.map fun S => v.val S.toSet).sum :=
  TK.val_slotListSet_eq_sum v L hpw

/-- The value of `L₁ ++ L₂` when the two lists are disjoint. -/
lemma val_slotListSet_append (v : CakeValuation) {L₁ L₂ : List CakeSlot}
    (hpw : (L₁ ++ L₂).Pairwise fun S T => Disjoint S.toSet T.toSet) :
    v.val (TK.slotListSet (L₁ ++ L₂)) =
      v.val (TK.slotListSet L₁) + (L₂.map fun S => v.val S.toSet).sum := by
  have h := List.pairwise_append.mp hpw
  rw [val_slotListSet_of_pw v hpw, val_slotListSet_of_pw v h.1, List.map_append, List.sum_append]

end Covers

/-! ## Part 2: Two reading subroutines -/

section Trees

variable {n : ℕ}

open Classical in
/-- Read every slot of `L` in every reader of `R`, one query per slot and reader, and return the
readings as a table. -/
noncomputable def evalTable (R : Finset (Fin n)) : List CakeSlot → RWTree n (CakeSlot → Fin n → ℝ)
  | [] => .pure fun _ _ => 0
  | S :: rest =>
      (TK.evalSlotListOnFinset [S] R).bind fun vS =>
        (evalTable R rest).map fun tbl T => if T = S then vS else tbl T

theorem evalTable_spec (V : Fin n → CakeValuation) (R : Finset (Fin n)) :
    ∀ L : List CakeSlot,
      RWTree.Spec V (fun tbl => ∀ S ∈ L, ∀ r ∈ R, tbl S r = (V r).val S.toSet)
        (L.length * R.card) (evalTable R L)
  | [] => .pure fun _ h => nomatch h
  | S :: rest => by
      classical
      have hb : (S :: rest).length * R.card = [S].length * R.card + rest.length * R.card := by
        simp [Nat.succ_mul, Nat.add_comm]
      rw [hb]
      refine (TK.evalSlotListOnFinset_spec V [S] R).bind fun vS hvS => ?_
      refine (evalTable_spec V R rest).map fun tbl htbl T hT r hr => ?_
      by_cases hTS : T = S
      · subst hTS
        simp [hvS r hr]
      · have hT' : T ∈ rest := by
          rcases List.mem_cons.mp hT with h | h
          · exact absurd h hTS
          · exact h
        simp [hTS, htbl T hT' r hr]

/-- Settle a list of reserve slots: each slot is cut into `k` consecutive pieces of equal value to
the reader `r`, and title `t` receives the `t`-th piece of every slot (Appendix G.3). -/
noncomputable def settleReserve (k : ℕ) (hk : 1 ≤ k) (r : Fin n) :
    List CakeSlot → RWTree n (Fin k → List CakeSlot)
  | [] => .pure fun _ => []
  | S :: rest =>
      (RWTree.eval r S.leftEnd S.rightEnd RWTree.pure).bind fun vS =>
        (TK.cutConsecutiveSubslots r k hk S (fun _ => vS / (k : ℝ))).bind fun sub =>
          (settleReserve k hk r rest).map fun res t => sub t :: res t

theorem settleReserve_spec (V : Fin n → CakeValuation) (k : ℕ) (hk : 1 ≤ k) (r : Fin n) :
    ∀ L : List CakeSlot, L.Pairwise (fun S T => Disjoint S.toSet T.toSet) →
      RWTree.Spec V
        (fun res => SetCover (TK.slotListSet L) res [] ∧ ∀ t, (res t).length = L.length)
        (L.length * k) (settleReserve k hk r L)
  | [], _ => .pure ⟨SetCover.held [] List.Pairwise.nil, fun _ => rfl⟩
  | S :: rest, hpw => by
      have hb : (S :: rest).length * k = 1 + ((k - 1) + rest.length * k) := by
        simp only [List.length_cons, Nat.succ_mul]; omega
      rw [hb]
      have hpw' := List.pairwise_cons.mp hpw
      refine RWTree.Spec.bind (RWTree.Spec.eval S.hLeft S.hLe S.hRight (.pure rfl)) fun vS hvS => ?_
      have hvS' : vS = (V r).val S.toSet := by
        rw [← hvS]; exact (LastScale.val_Ioc_eq_val_Icc (V r) S.hLe).symm
      have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
      have hq_nn : ∀ _t : Fin k, 0 ≤ vS / (k : ℝ) := fun _ => by
        rw [hvS']; exact div_nonneg ((V r).val_nonneg _) hkpos.le
      have hq_sum : ∑ _t : Fin k, vS / (k : ℝ) = (V r).val S.toSet := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hvS']
        field_simp
      refine (TK.cutConsecutiveSubslots_spec V r k hk S _ hq_nn hq_sum).bind fun sub hsub => ?_
      refine (settleReserve_spec V k hk r rest hpw'.2).map fun res ⟨hres, hlen⟩ => ?_
      refine ⟨?_, fun t => by simp [hlen t]⟩
      -- The cover of `S :: rest`: hold everything, then refine `S`, then refine `rest`.
      have h0 : SetCover (k := k) (TK.slotListSet (S :: rest)) (fun _ => []) ([S] ++ rest) :=
        SetCover.held (S :: rest) hpw
      have hS : SetCover (TK.slotListSet [S]) (fun t => [sub t]) [] := by
        rw [TK.slotListSet_singleton]
        exact SetCover.ofPartition S sub hsub.1.pairwise_disjoint hsub.2.1
      have h1 := h0.refine hS
      have h1' : SetCover (TK.slotListSet (S :: rest)) (fun t => [sub t]) (rest ++ []) := by
        simpa using h1
      have h2 := h1'.refine hres
      simpa using h2

end Trees

/-! ## Part 3: A measurement on the intact entrance account -/

section Entrance

variable {n K k : ℕ}

/-- The call's whole working slot, held with no refunds and the statistic `0`. -/
def wholeSlot (inp : EnclosedLevelInput n K k) : TK.WeightedSlot (Fin k) :=
  ⟨inp.W_slot, fun _ => 0, 0⟩

/-- The intact entrance account of the call: nothing is granted and the whole working slot is
held. It carries the Lemma F.2 statistic of the indicator of `X` with midpoint `m`. -/
noncomputable def entranceAccount (inp : EnclosedLevelInput n K k) (X : CakeSlot) (m : ℝ) :
    EnclosedAccount k where
  grants := fun _ => []
  E := TK.buildIndicatorUnspent [wholeSlot inp] [X] 1 m
  G_div := inp.G
  M_acct := inp.M₀

/-- Twice the measured-gap threshold of `EnclosedDivKind.Valid`: a normalized gap this large on a
sub-slot of the working slot is a measured division on the entrance account. -/
noncomputable def entranceGapThreshold (k : ℕ) : ℝ := 2 * (N_prec k)⁻¹ ^ TK.c_gap_trial

/-- Row `i`'s normalized value of `X` on the call's working slot. -/
noncomputable def normShare (V : Fin n → CakeValuation) (inp : EnclosedLevelInput n K k)
    (i : Fin k) (X : CakeSlot) : ℝ :=
  inp.mval V i X.toSet / inp.mval V i inp.W_slot.toSet

lemma inv_N_prec_pow_le_one (k : ℕ) (hk : 1 ≤ k) (c : ℕ) : (N_prec k)⁻¹ ^ c ≤ 1 := by
  have hN : (1 : ℝ) ≤ N_prec k := by
    unfold N_prec
    have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  exact pow_le_one₀ (inv_nonneg.mpr (by linarith)) (inv_le_one_of_one_le₀ hN)

lemma inv_N_prec_pow_pos (k : ℕ) (hk : 1 ≤ k) (c : ℕ) : 0 < (N_prec k)⁻¹ ^ c := by
  have hN : (0 : ℝ) < N_prec k := by
    unfold N_prec
    have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  positivity

/-- The entrance tolerance fits inside the division tolerance at every level of the call. -/
lemma tau_0_le_a_div_k {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {j₀ : ℕ}
    (hinp : inp.Valid j₀ V) :
    tau_0_tol TK.T_trial k ≤ a_tol TK.A_trial k inp.j / (k : ℝ) := by
  have hP := TK.precision_valid_large (K := K) (k := k) (j := inp.j) hinp.K_cutoff
    (by have := hinp.K_lt; omega) hinp.k_le (hinp.j₀_pos.trans hinp.j₀_le) hinp.j_le
  exact hP.depth.tau_0_lt_a_div_k.le

lemma refundTitles_eq_empty_of_zero {E : List (TK.WeightedSlot (Fin k))}
    (hE : ∀ e ∈ E, ∀ l, e.refund l = 0) (acct : EnclosedAccount k) (hacct : acct.E = E) :
    acct.refundTitles = ∅ := by
  classical
  unfold EnclosedAccount.refundTitles
  rw [Finset.filter_eq_empty_iff]
  rintro l - ⟨e, he, hne⟩
  rw [hacct] at he
  exact hne (hE e he l)

/-- Lemma F.2 on the intact entrance account (Section F.5, "Excessive difference on the entrance
bank"): two rows whose normalized values of a sub-slot `X` differ by `entranceGapThreshold k` give
a valid measured division. -/
theorem entrance_measured_sem {C_w : ℝ} {V : Fin n → CakeValuation}
    {inp : EnclosedLevelInput n K k} {j₀ : ℕ} (hinp : inp.Valid j₀ V)
    (X : CakeSlot) (hX : X.toSet ⊆ inp.W_slot.toSet) (i₁ i₂ : Fin k)
    (hgap : entranceGapThreshold k ≤ |normShare V inp i₁ X - normShare V inp i₂ X|) :
    (EnclosedLevelOutcome.earlyDivision
      (entranceAccount inp X ((normShare V inp i₁ X + normShare V inp i₂ X) / 2))
      (.measured i₁ i₂)).Sem C_w V inp := by
  have hk1 : 1 ≤ k := le_trans (by norm_num) hinp.two_le_k
  set E₀ : List (TK.WeightedSlot (Fin k)) := [wholeSlot inp] with hE₀
  have hE₀set : TK.wslotSet E₀ = inp.W_slot.toSet := by
    simp [hE₀, TK.wslotSet, wholeSlot]
  have hpw₀ : (E₀.map TK.WeightedSlot.slot).Pairwise (fun S₁ S₂ => Disjoint S₁.toSet S₂.toSet) := by
    simp [hE₀]
  have hres₀ : ∀ e ∈ E₀, TK.wslotResidual e = 1 := by
    intro e he
    simp only [hE₀, List.mem_singleton] at he
    subst he
    simp [TK.wslotResidual, wholeSlot]
  have hXsub : TK.slotListSet [X] ⊆ TK.wslotSet E₀ := by
    rw [TK.slotListSet_singleton, hE₀set]; exact hX
  set va := V (inp.reader i₁)
  set vb := V (inp.reader i₂)
  have hva : 0 < va.val (TK.wslotSet E₀) := by rw [hE₀set]; exact hinp.mval_pos i₁
  have hvb : 0 < vb.val (TK.wslotSet E₀) := by rw [hE₀set]; exact hinp.mval_pos i₂
  have hF2 := TK.wslot_lemma_F2_full_bank (E := E₀) [X] (w_star := 1) one_pos hpw₀ hXsub
    (fun e he => (hres₀ e he).ge) (fun e he => (hres₀ e he).le)
    (fun e he l => by simp only [hE₀, List.mem_singleton] at he; subst he; simp [wholeSlot])
    va vb hva hvb
  have hqa : va.val (TK.slotListSet [X]) / va.val (TK.wslotSet E₀) = normShare V inp i₁ X := by
    rw [TK.slotListSet_singleton, hE₀set]; rfl
  have hqb : vb.val (TK.slotListSet [X]) / vb.val (TK.wslotSet E₀) = normShare V inp i₂ X := by
    rw [TK.slotListSet_singleton, hE₀set]; rfl
  simp only [hqa, hqb] at hF2
  obtain ⟨hpw', hset', heff', hrefv', hrefE', hrefnn', hresid', hstat', _, _, hgapF2⟩ := hF2
  set acct := entranceAccount inp X ((normShare V inp i₁ X + normShare V inp i₂ X) / 2)
  have hacctE : acct.E = TK.buildIndicatorUnspent E₀ [X] 1
      ((normShare V inp i₁ X + normShare V inp i₂ X) / 2) := rfl
  have hzero : ∀ e ∈ acct.E, ∀ l, e.refund l = 0 := by
    intro e he l
    rw [hacctE] at he
    obtain ⟨e₀, he₀, hEq⟩ := hrefE' e he
    simp only [hE₀, List.mem_singleton] at he₀
    subst he₀
    rw [hEq]; rfl
  have heff : ∀ a, acct.effVal V inp a = inp.mval V a inp.W_slot.toSet := by
    intro a
    change TK.wslotEffVal _ acct.E = _
    rw [hacctE, heff']
    simp [hE₀, TK.wslotEffVal, TK.wslotResidual, wholeSlot, EnclosedLevelInput.mval]
  have hscore : ∀ a l, acct.effScore V inp a l = inp.A_mod a l := by
    intro a l
    change inp.score V acct.grants a l + TK.wslotRefundVal _ acct.E l = _
    rw [hacctE, hrefv']
    simp [hE₀, TK.wslotRefundVal, wholeSlot, EnclosedLevelInput.score, acct, entranceAccount,
      EnclosedLevelInput.mval]
  have hscore' : acct.effScore V inp = inp.A_mod := funext fun a => funext fun l => hscore a l
  have htau := tau_0_le_a_div_k hinp
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · -- cover
    refine ⟨fun _ => List.Pairwise.nil, ?_, fun _ _ _ => by simp [acct, entranceAccount],
      fun _ => by simp [acct, entranceAccount], ?_⟩
    · rw [hacctE]; exact hpw'
    · simp only [acct, entranceAccount, TK.slotListSet_nil, Set.iUnion_empty, Set.empty_union]
      change TK.wslotSet (TK.buildIndicatorUnspent E₀ [X] 1 _) = _
      rw [hset', hE₀set]
  · intro e he l
    rw [hacctE] at he
    exact hrefnn' e he l
  · intro e he
    rw [hacctE] at he
    exact (inv_N_prec_pow_le_one k hk1 _).trans (hresid' e he).1
  · intro e he
    rw [hacctE] at he
    exact hstat' e he
  · rw [refundTitles_eq_empty_of_zero hzero acct rfl]
    simp
  · exact subset_rfl
  · exact hinp.matching
  · intro a b hab hab'
    exact absurd hab hab'
  · intro a
    change inp.G.rowShortfall (acct.effScore V inp) inp.M₀ a ≤ _
    rw [hscore', heff]
    calc inp.G.rowShortfall inp.A_mod inp.M₀ a
        ≤ tau_0_tol TK.T_trial k * inp.mval V a inp.W_slot.toSet := hinp.entrance_shortfall a
      _ ≤ a_tol TK.A_trial k inp.j / (k : ℝ) * inp.mval V a inp.W_slot.toSet :=
          mul_le_mul_of_nonneg_right htau (hinp.mval_pos a).le
  · intro a
    rw [heff]; exact hinp.mval_pos a
  · have h1 : (N_prec k)⁻¹ ^ TK.c_gap_trial ≤
        1 * |normShare V inp i₁ X - normShare V inp i₂ X| / 2 := by
      unfold entranceGapThreshold at hgap
      linarith
    refine h1.trans (hgapF2.trans (le_of_eq ?_))
    rfl

end Entrance

/-! ## Part 4: What the preliminary stage records for the audit -/

section Ext

variable {n K k : ℕ}

/-- Kind of stock of Section C.2. Only comparable and fine stock carry a foreground. -/
inductive StockKind
  | equal
  | comparable
  | fine

/-- Runtime data that the preliminary stage of Section F.2 hands to the audit beyond
`DensePrelimState`. -/
structure DenseAuditExtData (n K k : ℕ) where
  /-- Debit intervals `L_{il}` on the working slot `W_a` of layout `a` (Appendix D and
  Section F.2). Full copies of the slot and a residual prefix appear with multiplicity. -/
  debits : Fin 2 → Fin k → Fin k → List CakeSlot
  /-- Common cap removed from every title of row `i` in layout `a` (Section F.2). -/
  commonCap : Fin 2 → Fin k → ℝ
  /-- Readings `σ_i(placed_a l)` taken in the entry audiences. -/
  placedVal : Fin 2 → Fin k → Fin k → ℝ
  /-- Matching of the entry account of layout `a`, at zero adjusted old deficit. -/
  entryMatching : Fin 2 → Fin k ≃ Fin k
  /-- Kind of stock and its foreground (Section F.4): face pairs `(P_s, Q_s)`, neutral front
  packets `I_s` and the calibration prefix `Z`. -/
  stockKind : StockKind
  faces : List (CakeSlot × CakeSlot)
  packets : List CakeSlot
  calibPrefix : Option CakeSlot
  /-- Upper caps of the payment-shell grants (Section F.2). -/
  shellCap : Fin 2 → Fin k → Fin k → ℝ
  /-- Title that holds the anchor host in layout `a`. -/
  anchorTitle : Fin 2 → Fin k
  /-- Tax multiplier `K_tax` of the anchor (Section F.5). -/
  K_tax : ℝ
  /-- The buyer attaining an anchor mark, whose shell readings the rebalancing needs
  (Section F.2), once the anchor sub-specification has chosen it. -/
  shellReader : Option (Fin n)

/-- Value of a list of slots counted with multiplicity. -/
noncomputable def listVal (v : CakeValuation) (L : List CakeSlot) : ℝ :=
  (L.map fun S => v.val S.toSet).sum

/-- A held slot with no refunds and the statistic `0`. -/
def plainSlot (S : CakeSlot) : TK.WeightedSlot (Fin k) :=
  ⟨S, fun _ => 0, 0⟩

/-- The entry account of layout `a` (Section F.2): the placed pieces are granted, and the working
slot and the reserve are held with no refunds. -/
def entryAccount (inp : EnclosedLevelInput n K k) (st : DensePrelimState n K k)
    (ext : DenseAuditExtData n K k) (a : Fin 2) : EnclosedAccount k where
  grants := (st.layout a).placed
  E := ((st.layout a).child.W_slot :: (st.layout a).reserve).map plainSlot
  G_div := inp.G
  M_acct := ext.entryMatching a

/-- What the preliminary stage of Section F.2 guarantees about the layouts beyond
`DensePrelimState.Valid`.
* (a) Each layout is already a valid unspent account, with a quarter of the division tolerance.
* (b) The child's table is the call's table converted through the recorded debit intervals
  (Section F.2 and Appendix D). In row `i` the call's adjusted score of `l` is the common cap
  minus the incoming value of the debit intervals, up to the one-sided compression error
  `b_i = bErr i`, and the child's entry is minus the child reader's value of the same intervals.
  An entry clipped at `4 σ_i(W_a)` only lowers the call's score.
* (c) The recorded readings and the sizes of the slots and the anchor. -/
structure DenseAuditExtValid (j₀ : ℕ) (V : Fin n → CakeValuation)
    (inp : EnclosedLevelInput n K k) (st : DensePrelimState n K k)
    (ext : DenseAuditExtData n K k) : Prop where
  entry_account : ∀ a, (entryAccount inp st ext a).Valid V inp
  entry_shortfall : ∀ a i,
    inp.G.rowShortfall ((entryAccount inp st ext a).effScore V inp) (ext.entryMatching a) i ≤
      a_tol TK.A_trial k inp.j / (k : ℝ) / 4 * (entryAccount inp st ext a).effVal V inp i
  debits_len : ∀ a i l, (ext.debits a i l).length ≤ 5
  debits_sub : ∀ a i l, ∀ S ∈ ext.debits a i l,
    S.toSet ⊆ (st.layout a).child.W_slot.toSet
  child_table : ∀ a i l, (i, l) ∈ inp.G.edges →
    (st.layout a).child.A_mod i l =
      -listVal (V ((st.layout a).child.reader i)) (ext.debits a i l)
  parent_table_le : ∀ a i l, (i, l) ∈ inp.G.edges →
    inp.A_mod i l + ext.placedVal a i l ≤
      ext.commonCap a i - listVal (V (inp.reader i)) (ext.debits a i l)
  parent_table_ge : ∀ a i l, (i, l) ∈ inp.G.edges →
    listVal (V (inp.reader i)) (ext.debits a i l) <
        4 * inp.mval V i (st.layout a).child.W_slot.toSet →
      ext.commonCap a i - listVal (V (inp.reader i)) (ext.debits a i l) - st.bErr i ≤
        inp.A_mod i l + ext.placedVal a i l
  K_tax_ge_one : 1 ≤ ext.K_tax
  bErr_le : ∀ i, ext.K_tax * st.bErr i ≤
    F_slot k / (200 * (k : ℝ)) * inp.mval V i inp.W_slot.toSet
  placedVal_eq : ∀ a i l, (i, l) ∈ inp.G.edges →
    ext.placedVal a i l = inp.mval V i (TK.slotListSet ((st.layout a).placed l))
  slot_share : ∀ a i,
    F_slot k / 2 * inp.mval V i inp.W_slot.toSet ≤ inp.mval V i (st.layout a).child.W_slot.toSet
  shell_le_cap : ∀ a i l, inp.mval V i ((st.layout a).shellGrants l).toSet ≤ ext.shellCap a i l
  anchor_placed : ∀ a, st.anchorHost ∈ (st.layout a).placed (ext.anchorTitle a)
  anchor_value : ∀ i,
    F_slot k / 2 * inp.mval V i inp.W_slot.toSet ≤ inp.mval V i st.anchorHost.toSet
  faces_sub : ∀ p ∈ ext.faces,
    p.1.toSet ⊆ inp.W_slot.toSet ∧ p.2.toSet ⊆ inp.W_slot.toSet
  packets_sub : ∀ I ∈ ext.packets, I.toSet ⊆ inp.W_slot.toSet
  calib_sub : ∀ Z ∈ ext.calibPrefix, Z.toSet ⊆ inp.W_slot.toSet

end Ext

/-! ## Part 5: What a stopped layout record gives -/

section Records

variable {n K k : ℕ}

/-- Grants of a returned outcome. -/
def outGrants : EnclosedLevelOutcome k → Fin k → List CakeSlot
  | .completed g _ => g
  | .continued g _ _ _ _ => g
  | .earlyDivision acct _ => acct.grants
  | .discrepancy _ _ _ => fun _ => []

/-- Pieces that a returned outcome leaves held on its working slot `W`. -/
def outRest (W : CakeSlot) : EnclosedLevelOutcome k → List CakeSlot
  | .completed _ _ => []
  | .continued _ T _ _ _ => [T]
  | .earlyDivision acct _ => acct.E.map TK.WeightedSlot.slot
  | .discrepancy _ _ _ => [W]

lemma out_cover {C_w : ℝ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k}
    {o : EnclosedLevelOutcome k} (h : o.Sem C_w V inp) :
    SetCover inp.W_slot.toSet (outGrants o) (outRest inp.W_slot o) := by
  cases o with
  | completed g M => exact SetCover.ofSlotCover h.1
  | continued g T G' M' newA => exact SetCover.ofSlotCover h.1
  | earlyDivision acct kind => exact SetCover.ofSlotCover h.1.cover
  | discrepancy D i₁ i₂ =>
      have := SetCover.held (k := k) [inp.W_slot] (List.pairwise_singleton _ _)
      simpa [outGrants, outRest] using this

/-- Grants of all steps of a layout, in order. -/
def listGrants (steps : List (ChildStep n K k)) (l : Fin k) : List CakeSlot :=
  (steps.map fun s => outGrants s.out l).flatten

@[simp] lemma listGrants_nil (l : Fin k) : listGrants ([] : List (ChildStep n K k)) l = [] := rfl

@[simp] lemma listGrants_cons (s : ChildStep n K k) (rest : List (ChildStep n K k)) (l : Fin k) :
    listGrants (s :: rest) l = outGrants s.out l ++ listGrants rest l := by
  simp [listGrants]

/-- Consecutive steps feed each other. -/
def FeedsChain : List (ChildStep n K k) → Prop
  | [] => True
  | [_] => True
  | s :: s' :: rest => s.Feeds s' ∧ FeedsChain (s' :: rest)

lemma feedsChain_of_indexed : ∀ (steps : List (ChildStep n K k)),
    (∀ i (h : i + 1 < steps.length), steps[i].Feeds steps[i + 1]) → FeedsChain steps
  | [], _ => trivial
  | [_], _ => trivial
  | s :: s' :: rest, h => by
      refine ⟨h 0 (by simp), feedsChain_of_indexed (s' :: rest) fun i hi => ?_⟩
      have := h (i + 1) (by simp at hi ⊢; omega)
      simpa using this

/-- What a step that feeds the next one returned. -/
lemma feeds_cont {s₁ s₂ : ChildStep n K k} (h : s₁.Feeds s₂) :
    ∃ g T G' M' newA, s₁.out = .continued g T G' M' newA ∧
      s₂.input.j = s₁.input.j ∧ s₂.input.buyers = s₁.input.buyers ∧
      s₂.input.inPB = s₁.input.inPB ∧ s₂.input.inPT = s₁.input.inPT ∧
      (∀ a, s₂.input.reader a = s₁.input.reader a) ∧
      s₂.input.W_slot = T ∧ s₂.input.G = G' ∧ s₂.input.M₀ = M' ∧ s₂.input.A_mod = newA := by
  unfold ChildStep.Feeds at h
  split at h
  · rename_i g T G' M' newA hout
    exact ⟨g, T, G', M', newA, hout, h⟩
  · exact h.elim

variable {C_w : ℝ} {V : Fin n → CakeValuation}

/-- The steps of a layout cover its working slot: the grants of all steps, and the pieces that the
last step holds. -/
theorem chain_cover : ∀ (s : ChildStep n K k) (rest : List (ChildStep n K k)),
    FeedsChain (s :: rest) → (∀ t ∈ s :: rest, t.out.Sem C_w V t.input) →
    SetCover s.input.W_slot.toSet (listGrants (s :: rest))
      (outRest ((s :: rest).getLast (List.cons_ne_nil _ _)).input.W_slot
        ((s :: rest).getLast (List.cons_ne_nil _ _)).out)
  | s, [], _, hsem => by
      have h := out_cover (hsem s (List.mem_singleton_self s))
      have hg : listGrants [s] = outGrants s.out := by funext l; simp [listGrants]
      rw [hg]
      simpa using h
  | s, s' :: rest, hch, hsem => by
      obtain ⟨g, T, G', M', newA, hout, -, -, -, -, -, hW, -⟩ := feeds_cont hch.1
      have ih := chain_cover s' rest hch.2 (fun t ht => hsem t (List.mem_cons_of_mem s ht))
      have hs := out_cover (hsem s List.mem_cons_self)
      rw [hout] at hs
      have h₁ : SetCover s.input.W_slot.toSet g ([T] ++ []) := by simpa [outGrants, outRest] using hs
      have h₂ : SetCover (TK.slotListSet [T]) (listGrants (s' :: rest))
          (outRest ((s' :: rest).getLast (List.cons_ne_nil _ _)).input.W_slot
            ((s' :: rest).getLast (List.cons_ne_nil _ _)).out) := by
        rw [TK.slotListSet_singleton, ← hW]; exact ih
      have h₃ := h₁.refine h₂
      have hg : listGrants (s :: s' :: rest) = fun l => g l ++ listGrants (s' :: rest) l := by
        funext l; rw [listGrants_cons, hout]; rfl
      rw [hg, List.getLast_cons (List.cons_ne_nil _ _)]
      simpa using h₃

/-- Graph that a step hands back: `G'` after a continuation, else its entrance graph. -/
lemma retGraph_sub {s : ChildStep n K k} (h : s.out.Sem C_w V s.input) :
    s.retGraph.edges ⊆ s.input.G.edges := by
  unfold ChildStep.retGraph
  split
  · rename_i g T G' M' newA hout
    rw [hout] at h
    exact h.2.2.1
  · exact subset_rfl

/-- Along a layout, graphs only shrink. -/
theorem chain_graphs : ∀ (s : ChildStep n K k) (rest : List (ChildStep n K k)),
    FeedsChain (s :: rest) → (∀ t ∈ s :: rest, t.out.Sem C_w V t.input) →
    ((s :: rest).getLast (List.cons_ne_nil _ _)).input.G.edges ⊆ s.input.G.edges ∧
      ((s :: rest).getLast (List.cons_ne_nil _ _)).retGraph.edges ⊆ s.retGraph.edges
  | s, [], _, _ => by simp
  | s, s' :: rest, hch, hsem => by
      obtain ⟨g, T, G', M', newA, hout, -, -, -, -, -, -, hG, -⟩ := feeds_cont hch.1
      have ih := chain_graphs s' rest hch.2 (fun t ht => hsem t (List.mem_cons_of_mem s ht))
      have hret : s.retGraph = G' := by unfold ChildStep.retGraph; rw [hout]
      have hs' := retGraph_sub (hsem s' (by simp))
      have hs := retGraph_sub (hsem s List.mem_cons_self)
      rw [List.getLast_cons (List.cons_ne_nil _ _)]
      refine ⟨ih.1.trans ?_, ih.2.trans ?_⟩
      · rw [hG, ← hret]; exact hs
      · rw [hret, ← hG]; exact hs'

/-- A step that continued hands back fewer edges. -/
lemma continued_numEdges_lt {s : ChildStep n K k} {g : Fin k → List CakeSlot} {T : CakeSlot}
    {G' : BipOpenGraph (Fin k) (Fin k)} {M' : Fin k ≃ Fin k} {newA : Fin k → Fin k → ℝ}
    (hout : s.out = .continued g T G' M' newA) (h : s.out.Sem C_w V s.input) :
    G'.numEdges < s.input.G.numEdges := by
  rw [hout] at h
  exact h.2.2.2.1

/-- A layout that ends in a continuation consists of continuations, and the charges of their
chains add up. -/
theorem chain_charge : ∀ (s : ChildStep n K k) (rest : List (ChildStep n K k)),
    FeedsChain (s :: rest) → (∀ t ∈ s :: rest, t.out.Sem C_w V t.input) →
    ((s :: rest).getLast (List.cons_ne_nil _ _)).IsContinued →
    ∃ c, ((s :: rest).length : ℝ) * GlobalComplexity.trialW C_w K s.input.j ≤ c ∧
      PhaseProgressChain C_w TK.c_ord_trial TK.c_sp_trial s.input.inPB s.input.inPT s.input.G
        ((s :: rest).getLast (List.cons_ne_nil _ _)).retGraph c
  | s, [], _, hsem, hcont => by
      have h := hsem s (List.mem_singleton_self s)
      simp only [List.getLast_singleton] at hcont ⊢
      obtain ⟨g, T, G', M', newA, hout⟩ :
          ∃ g T G' M' newA, s.out = .continued g T G' M' newA := by
        unfold ChildStep.IsContinued at hcont
        split at hcont
        · rename_i g T G' M' newA hout; exact ⟨g, T, G', M', newA, hout⟩
        · exact hcont.elim
      have hret : s.retGraph = G' := by unfold ChildStep.retGraph; rw [hout]
      rw [hret]
      rw [hout] at h
      obtain ⟨c, hc, hchain⟩ := h.2.2.2.2.2.2.2.2
      exact ⟨c, by simpa using hc, hchain⟩
  | s, s' :: rest, hch, hsem, hcont => by
      obtain ⟨g, T, G', M', newA, hout, hj, -, hPB, hPT, -, -, hG, -⟩ := feeds_cont hch.1
      rw [List.getLast_cons (List.cons_ne_nil _ _)] at hcont ⊢
      obtain ⟨c₂, hc₂, hchain₂⟩ :=
        chain_charge s' rest hch.2 (fun t ht => hsem t (List.mem_cons_of_mem s ht)) hcont
      have h := hsem s List.mem_cons_self
      rw [hout] at h
      obtain ⟨c₁, hc₁, hchain₁⟩ := h.2.2.2.2.2.2.2.2
      rw [hj, hPB, hPT, hG] at *
      refine ⟨c₁ + c₂, ?_, chain_trans hchain₁ hchain₂⟩
      have hlen : ((s :: s' :: rest).length : ℝ) = 1 + ((s' :: rest).length : ℝ) := by
        simp only [List.length_cons]; push_cast; ring
      rw [hlen, add_mul, one_mul]
      exact add_le_add hc₁ hc₂

/-- Every step of a layout keeps the level, the frame and the readers of its first step. -/
theorem chain_frame : ∀ (s : ChildStep n K k) (rest : List (ChildStep n K k)),
    FeedsChain (s :: rest) → ∀ t ∈ s :: rest,
      t.input.j = s.input.j ∧ t.input.buyers = s.input.buyers ∧ t.input.inPB = s.input.inPB ∧
        t.input.inPT = s.input.inPT ∧ ∀ a, t.input.reader a = s.input.reader a
  | s, [], _, t, ht => by
      rw [List.mem_singleton] at ht; subst ht; simp
  | s, s' :: rest, hch, t, ht => by
      obtain ⟨g, T, G', M', newA, hout, hj, hb, hPB, hPT, hrd, -⟩ := feeds_cont hch.1
      rcases List.mem_cons.mp ht with rfl | ht'
      · simp
      · obtain ⟨h1, h2, h3, h4, h5⟩ := chain_frame s' rest hch.2 t ht'
        exact ⟨h1.trans hj, h2.trans hb, h3.trans hPB, h4.trans hPT,
          fun a => (h5 a).trans (hrd a)⟩

/-- All steps but the last continued. -/
lemma chain_length_pos (s : ChildStep n K k) (rest : List (ChildStep n K k)) :
    0 < (s :: rest).length := by simp

end Records

/-! ## Part 6: Deciding the call's outcome from the readings -/

section Decide

variable {n K k : ℕ}

/-- Why the audit hands a layout on to the anchor and small-tail branches of Section F.5. -/
inductive G3Reason
  | emptyRecord
  | completionNotExact
  | continuationNotVerified
  | divisionNotVerified
  | discrepancyNotExcessive

/-- Result of the G.3 audit: an outcome of the call verified in its incoming measures, or a
hand-off of a layout to the anchor and small-tail branches of Section F.5. -/
inductive G3Result (k : ℕ)
  | verified (out : EnclosedLevelOutcome k)
  | handoff (layout : Fin 2) (reason : G3Reason)

/-- A verified result meets the call's postcondition. A hand-off carries no promise. -/
def G3Result.Valid (C_w : ℝ) (V : Fin n → CakeValuation) (inp : EnclosedLevelInput n K k) :
    G3Result k → Prop
  | .verified out => out.Sem C_w V inp
  | .handoff _ _ => True

/-- Pieces that the audit reads in every class reader: the tail of a continuation, the held chart
of a division, or the discrepant piece and the slot `W` on which the child measured it. -/
def heldPieces (W : CakeSlot) : EnclosedLevelOutcome k → List CakeSlot
  | .completed _ _ => []
  | .continued _ T _ _ _ => [T]
  | .earlyDivision acct _ => acct.E.map TK.WeightedSlot.slot
  | .discrepancy D _ _ => [D, W]

/-- The tail of a continuation, held as an unspent chart with no refunds. -/
def tailAccount (fg : Fin k → List CakeSlot) (T : CakeSlot) (G' : BipOpenGraph (Fin k) (Fin k))
    (M' : Fin k ≃ Fin k) : EnclosedAccount k :=
  ⟨fg, [plainSlot T], G', M'⟩

/-- The layout's stop pays for a continuation of the call: the list is full, or the local
stopping rule of level `j` fired (Section 3.4(b)). -/
def ChargeAvail (inp : EnclosedLevelInput n K k) (len : ℕ) (G' : BipOpenGraph (Fin k) (Fin k)) :
    Prop :=
  len = 128 ^ 3 ∨
    IsLevelStopStep K inp.j (embedToPhase inp.inPB inp.inPT inp.G)
      (embedToPhase inp.inPB inp.inPT G') ∨
    GlobalComplexity.budgetA K (GlobalComplexity.levelsH K) ≤
      (inp.G.numEdges : ℝ) - (G'.numEdges : ℝ)

open Classical in
/-- Decide the call's outcome from the last child's outcome `o` (returned on the slot `W`), the
call's grants `fg`, its readings `sc i l` of the scores, and the readings `rv i S` of held pieces.
Each branch returns an outcome only after checking its postcondition on the readings. -/
noncomputable def decideOutcome (inp : EnclosedLevelInput n K k) (a : Fin 2) (len : ℕ)
    (W : CakeSlot) (fg : Fin k → List CakeSlot) (sc : Fin k → Fin k → ℝ)
    (rv : Fin k → CakeSlot → ℝ) : EnclosedLevelOutcome k → G3Result k
  | .completed _ M =>
      if ∀ i l, (i, l) ∈ inp.G.edges → sc i l ≤ sc i (M i) then .verified (.completed fg M)
      else .handoff a .completionNotExact
  | .continued _ T G' M' _ =>
      if ChargeAvail inp len G' ∧ (∀ i, 0 < rv i T) ∧
          (∀ i l, (i, l) ∈ G'.edges →
            sc i l - sc i (M' i) ≤ u_cont_tol TK.T_trial K k inp.j * rv i T) ∧
          (∀ i b, (i, b) ∈ inp.G.edges → (i, b) ∉ G'.edges →
            gamma_margin K inp.j * rv i T ≤ sc i (M' i) - sc i b) then
        .verified (.continued fg T G' M' sc)
      else if (∀ i l, (i, l) ∈ G'.edges →
            sc i l - sc i (M' i) ≤ a_tol TK.A_trial k inp.j / (k : ℝ) * rv i T) ∧
          (∀ i b, (i, b) ∈ inp.G.edges → (i, b) ∉ G'.edges →
            gamma_margin K inp.j * rv i T ≤ sc i (M' i) - sc i b) then
        if ¬ G'.IsElementary ∧ (∀ i, 0 < rv i T) then
          .verified (.earlyDivision (tailAccount fg T G' M') .graph)
        else if (∃ i, rv i T = 0) ∧ (∃ i, 0 < rv i T) then
          .verified (.earlyDivision (tailAccount fg T G' M') .null)
        else .handoff a .continuationNotVerified
      else .handoff a .continuationNotVerified
  | .earlyDivision acct _ =>
      let ev : Fin k → ℝ := fun i => (acct.E.map fun e => TK.wslotResidual e * rv i e.slot).sum
      let rf : Fin k → Fin k → ℝ := fun i l => (acct.E.map fun e => e.refund l * rv i e.slot).sum
      let sv : Fin k → ℝ := fun i => (acct.E.map fun e => rv i e.slot).sum
      let si : Fin k → ℝ := fun i =>
        (acct.E.map fun e => TK.wslotResidual e * e.stat * rv i e.slot).sum
      let pa : EnclosedAccount k := ⟨fg, acct.E, acct.G_div, acct.M_acct⟩
      if (∀ i l, (i, l) ∈ acct.G_div.edges →
            (sc i l + rf i l) - (sc i (acct.M_acct i) + rf i (acct.M_acct i)) ≤
              a_tol TK.A_trial k inp.j / (k : ℝ) * ev i) ∧
          (∀ i b, (i, b) ∈ inp.G.edges → (i, b) ∉ acct.G_div.edges →
            ∃ w, (i, w) ∈ acct.G_div.edges ∧ gamma_margin K inp.j * sv i ≤ sc i w - sc i b) then
        if ∀ i, 0 < ev i then
          if ¬ acct.G_div.IsElementary then .verified (.earlyDivision pa .graph)
          else if h : ∃ p : Fin k × Fin k,
              (N_prec k)⁻¹ ^ TK.c_gap_trial ≤ |si p.1 / ev p.1 - si p.2 / ev p.2| then
            .verified (.earlyDivision pa (.measured h.choose.1 h.choose.2))
          else .handoff a .divisionNotVerified
        else if (∃ i, ev i = 0) ∧ (∃ i, 0 < ev i) then .verified (.earlyDivision pa .null)
        else .handoff a .divisionNotVerified
      else .handoff a .divisionNotVerified
  | .discrepancy D _ _ =>
      let sh : Fin k → CakeSlot → ℝ := fun i X => rv i X / rv i inp.W_slot
      if h : ∃ p : Fin k × Fin k, entranceGapThreshold k ≤ |sh p.1 D - sh p.2 D| then
        .verified (.earlyDivision
          (entranceAccount inp D ((sh h.choose.1 D + sh h.choose.2 D) / 2))
          (.measured h.choose.1 h.choose.2))
      else if h : ∃ p : Fin k × Fin k, entranceGapThreshold k ≤ |sh p.1 W - sh p.2 W| then
        .verified (.earlyDivision
          (entranceAccount inp W ((sh h.choose.1 W + sh h.choose.2 W) / 2))
          (.measured h.choose.1 h.choose.2))
      else .handoff a .discrepancyNotExcessive

lemma rowShortfall_le_of_forall {G : BipOpenGraph (Fin k) (Fin k)} {A : Fin k → Fin k → ℝ}
    {M : Fin k ≃ Fin k} {i : Fin k} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ l, (i, l) ∈ G.edges → A i l - A i (M i) ≤ c) : G.rowShortfall A M i ≤ c := by
  unfold BipOpenGraph.rowShortfall
  split
  · exact Finset.sup'_le _ _ fun l hl => h l (G.mem_neighbors.mp hl)
  · exact hc

lemma plainSlot_residual (S : CakeSlot) : TK.wslotResidual (plainSlot (k := k) S) = 1 := by
  simp [TK.wslotResidual, plainSlot]

/-- The tail of a continuation as an unspent account: everything but the guards and the shortfall
holds automatically. -/
lemma tailAccount_valid {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k}
    (hk : 1 ≤ k) {fg : Fin k → List CakeSlot} {T : CakeSlot} {G' : BipOpenGraph (Fin k) (Fin k)}
    {M' : Fin k ≃ Fin k} (hcov : SlotCover inp.W_slot fg [T]) (hsub : G'.edges ⊆ inp.G.edges)
    (hM' : G'.IsPerfectMatching M')
    (hlead : ∀ i b, (i, b) ∈ inp.G.edges → (i, b) ∉ G'.edges →
      gamma_margin K inp.j * inp.mval V i T.toSet ≤ inp.score V fg i (M' i) - inp.score V fg i b)
    (hshort : ∀ i l, (i, l) ∈ G'.edges →
      inp.score V fg i l - inp.score V fg i (M' i) ≤
        a_tol TK.A_trial k inp.j / (k : ℝ) * inp.mval V i T.toSet) :
    (tailAccount fg T G' M').Valid V inp ∧
      ∀ i, (tailAccount fg T G' M').effVal V inp i = inp.mval V i T.toSet := by
  have heff : ∀ i, (tailAccount fg T G' M').effVal V inp i = inp.mval V i T.toSet := by
    intro i
    simp [EnclosedAccount.effVal, tailAccount, TK.wslotEffVal, TK.wslotResidual,
      EnclosedLevelInput.mval, plainSlot]
  have hscore : ∀ i l, (tailAccount fg T G' M').effScore V inp i l = inp.score V fg i l := by
    intro i l
    simp [EnclosedAccount.effScore, tailAccount, TK.wslotRefundVal, plainSlot]
  have hset : TK.wslotSet [plainSlot (k := k) T] = T.toSet := by
    simp [TK.wslotSet, plainSlot]
  have ha_nn : 0 ≤ a_tol TK.A_trial k inp.j / (k : ℝ) := by unfold a_tol N_prec; positivity
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, hsub, hM', ?_, ?_⟩, heff⟩
  · simpa [tailAccount, plainSlot] using hcov
  · intro e he l; simp only [tailAccount, List.mem_singleton] at he; subst he; simp [plainSlot]
  · intro e he
    simp only [tailAccount, List.mem_singleton] at he; subst he
    rw [plainSlot_residual]; exact inv_N_prec_pow_le_one k hk _
  · intro e he; simp only [tailAccount, List.mem_singleton] at he; subst he; simp [plainSlot]
  · rw [refundTitles_eq_empty_of_zero (E := [plainSlot T])
      (fun e he l => by simp at he; subst he; rfl) _ rfl]
    simp
  · intro i b hb hb'
    refine ⟨M' i, hM' i, ?_⟩
    change gamma_margin K inp.j * inp.mval V i (TK.wslotSet [plainSlot T]) ≤ _
    rw [hset]; exact hlead i b hb hb'
  · intro i
    rw [heff]
    refine rowShortfall_le_of_forall
      (mul_nonneg ha_nn ((V (inp.reader i)).val_nonneg _)) fun l hl => ?_
    rw [hscore, hscore]
    exact hshort i l hl

/-- Facts about the last step that the decision uses. -/
structure DecideCtx (C_w : ℝ) (V : Fin n → CakeValuation) (inp : EnclosedLevelInput n K k)
    (len : ℕ) (W : CakeSlot) (fg : Fin k → List CakeSlot) (sc : Fin k → Fin k → ℝ)
    (rv : Fin k → CakeSlot → ℝ) (lastIn : EnclosedLevelInput n K k)
    (o : EnclosedLevelOutcome k) : Prop where
  sem : o.Sem C_w V lastIn
  slot : W = lastIn.W_slot
  slot_sub : W.toSet ⊆ inp.W_slot.toSet
  level : lastIn.j = inp.j + 1
  graph_sub : lastIn.G.edges ⊆ inp.G.edges
  cover : SetCover inp.W_slot.toSet fg (outRest W o)
  score : ∀ i l, (i, l) ∈ inp.G.edges → sc i l = inp.score V fg i l
  read : ∀ i, ∀ S ∈ inp.W_slot :: heldPieces W o, rv i S = inp.mval V i S.toSet
  strict : ∀ g T G' M' newA, o = .continued g T G' M' newA → G'.numEdges < inp.G.numEdges
  charge : ∀ g T G' M' newA, o = .continued g T G' M' newA → ChargeAvail inp len G' →
    ∃ c, GlobalComplexity.trialW C_w K inp.j ≤ c ∧
      PhaseProgressChain C_w TK.c_ord_trial TK.c_sp_trial inp.inPB inp.inPT inp.G G' c

/-- Every outcome that the decision returns meets the call's postcondition. -/
theorem decideOutcome_valid {C_w : ℝ} {V : Fin n → CakeValuation}
    {inp : EnclosedLevelInput n K k} {j₀ : ℕ} (hinp : inp.Valid j₀ V) (a : Fin 2) (len : ℕ)
    (W : CakeSlot) (fg : Fin k → List CakeSlot) (sc : Fin k → Fin k → ℝ)
    (rv : Fin k → CakeSlot → ℝ) (lastIn : EnclosedLevelInput n K k)
    (o : EnclosedLevelOutcome k) (ctx : DecideCtx C_w V inp len W fg sc rv lastIn o) :
    (decideOutcome inp a len W fg sc rv o).Valid C_w V inp := by
  classical
  have hk : 1 ≤ k := le_trans (by norm_num) hinp.two_le_k
  cases o with
  | completed g M =>
      have hsem := ctx.sem
      dsimp only [decideOutcome]
      split_ifs with hex
      · refine ⟨(ctx.cover).toSlotCover, fun i => ctx.graph_sub (hsem.2.1 i), fun i l hil => ?_⟩
        rw [← ctx.score i l hil, ← ctx.score i (M i) (ctx.graph_sub (hsem.2.1 i))]
        exact hex i l hil
      · trivial
  | continued g T G' M' newA =>
      have hsem := ctx.sem
      have hG'sub : G'.edges ⊆ inp.G.edges := hsem.2.2.1.trans ctx.graph_sub
      have hT : ∀ i, rv i T = inp.mval V i T.toSet := fun i =>
        ctx.read i T (by simp [heldPieces])
      have hcov : SlotCover inp.W_slot fg [T] := ctx.cover.toSlotCover
      have hM' : G'.IsPerfectMatching M' := hsem.2.2.2.2.1
      dsimp only [decideOutcome]
      split_ifs with h1 h2 h3 h4
      · obtain ⟨hch, hpos, hsh, hld⟩ := h1
        refine ⟨hcov, fun i => by rw [← hT]; exact hpos i, hG'sub,
          ctx.strict g T G' M' newA rfl, hM', fun i l hil => ctx.score i l (hG'sub hil),
          fun i => ?_, fun i b hb hb' => ?_, ctx.charge g T G' M' newA rfl hch⟩
        · have hu : 0 ≤ u_cont_tol TK.T_trial K k inp.j := by
            unfold u_cont_tol eps_g_tol tau_0_tol N_prec; positivity
          refine rowShortfall_le_of_forall
            (mul_nonneg hu ((V (inp.reader i)).val_nonneg _)) fun l hl => ?_
          rw [← hT]; exact hsh i l hl
        · rw [← ctx.score i (M' i) (hG'sub (hM' i)), ← ctx.score i b hb, ← hT]
          exact hld i b hb hb'
      · obtain ⟨hsh, hld⟩ := h2
        have hv := tailAccount_valid (V := V) hk hcov hG'sub hM'
          (fun i b hb hb' => by
            rw [← ctx.score i (M' i) (hG'sub (hM' i)), ← ctx.score i b hb, ← hT]
            exact hld i b hb hb')
          (fun i l hil => by
            rw [← ctx.score i (M' i) (hG'sub (hM' i)), ← ctx.score i l (hG'sub hil), ← hT]
            exact hsh i l hil)
        refine ⟨hv.1, fun i => ?_, h3.1⟩
        rw [hv.2, ← hT]; exact h3.2 i
      · obtain ⟨hsh, hld⟩ := h2
        have hv := tailAccount_valid (V := V) hk hcov hG'sub hM'
          (fun i b hb hb' => by
            rw [← ctx.score i (M' i) (hG'sub (hM' i)), ← ctx.score i b hb, ← hT]
            exact hld i b hb hb')
          (fun i l hil => by
            rw [← ctx.score i (M' i) (hG'sub (hM' i)), ← ctx.score i l (hG'sub hil), ← hT]
            exact hsh i l hil)
        refine ⟨hv.1, ?_, ?_⟩
        · obtain ⟨i, hi⟩ := h4.1; exact ⟨i, by rw [hv.2, ← hT]; exact hi⟩
        · obtain ⟨i, hi⟩ := h4.2; exact ⟨i, by rw [hv.2, ← hT]; exact hi⟩
      · trivial
      · trivial
  | earlyDivision acct kind =>
      have hsem := ctx.sem
      have hacct := hsem.1
      have hcov : SlotCover inp.W_slot fg (acct.E.map TK.WeightedSlot.slot) :=
        ctx.cover.toSlotCover
      have hEpw := hcov.rest_pw
      have hGd : acct.G_div.edges ⊆ inp.G.edges := hacct.G_div_sub.trans ctx.graph_sub
      have hread : ∀ i, ∀ e ∈ acct.E, rv i e.slot = inp.mval V i e.slot.toSet := fun i e he =>
        ctx.read i e.slot (List.mem_cons_of_mem _ (by
          simp only [heldPieces]; exact List.mem_map_of_mem he))
      set pa : EnclosedAccount k := ⟨fg, acct.E, acct.G_div, acct.M_acct⟩ with hpa
      have hev : ∀ i, (acct.E.map fun e => TK.wslotResidual e * rv i e.slot).sum =
          pa.effVal V inp i := by
        intro i
        simp only [EnclosedAccount.effVal, TK.wslotEffVal, hpa]
        congr 1
        refine List.map_congr_left fun e he => ?_
        rw [hread i e he]; rfl
      have hrf : ∀ i l, (acct.E.map fun e => e.refund l * rv i e.slot).sum =
          TK.wslotRefundVal (V (inp.reader i)) acct.E l := by
        intro i l
        simp only [TK.wslotRefundVal]
        congr 1
        refine List.map_congr_left fun e he => ?_
        rw [hread i e he]; rfl
      have hsv : ∀ i, (acct.E.map fun e => rv i e.slot).sum =
          inp.mval V i (TK.wslotSet acct.E) := by
        intro i
        simp only [TK.wslotSet, EnclosedLevelInput.mval]
        rw [val_slotListSet_of_pw _ hEpw, List.map_map]
        congr 1
        refine List.map_congr_left fun e he => ?_
        exact hread i e he
      have hsi : ∀ i, (acct.E.map fun e => TK.wslotResidual e * e.stat * rv i e.slot).sum =
          TK.wslotStatInt (V (inp.reader i)) acct.E := by
        intro i
        simp only [TK.wslotStatInt]
        congr 1
        refine List.map_congr_left fun e he => ?_
        rw [hread i e he]; rfl
      have heffScore : ∀ i l, (i, l) ∈ inp.G.edges →
          pa.effScore V inp i l = sc i l + (acct.E.map fun e => e.refund l * rv i e.slot).sum := by
        intro i l hil
        simp only [EnclosedAccount.effScore, hpa]
        rw [ctx.score i l hil, hrf]
      have hvalid : (∀ i l, (i, l) ∈ acct.G_div.edges →
            (sc i l + (acct.E.map fun e => e.refund l * rv i e.slot).sum) -
              (sc i (acct.M_acct i) +
                (acct.E.map fun e => e.refund (acct.M_acct i) * rv i e.slot).sum) ≤
              a_tol TK.A_trial k inp.j / (k : ℝ) *
                (acct.E.map fun e => TK.wslotResidual e * rv i e.slot).sum) →
          (∀ i b, (i, b) ∈ inp.G.edges → (i, b) ∉ acct.G_div.edges →
            ∃ w, (i, w) ∈ acct.G_div.edges ∧
              gamma_margin K inp.j * (acct.E.map fun e => rv i e.slot).sum ≤ sc i w - sc i b) →
          pa.Valid V inp := by
        intro hsh hgd
        refine ⟨hcov, hacct.refund_nonneg, hacct.residual_floor, hacct.stat_mem, ?_, hGd,
          hacct.matching, ?_, ?_⟩
        · have h1 := hacct.refund_titles
          have h2 : pa.refundTitles = acct.refundTitles := rfl
          rw [h2]
          refine h1.trans ?_
          rw [ctx.level]
          unfold refundCap
          omega
        · intro i b hb hb'
          obtain ⟨w, hw, hlead⟩ := hgd i b hb hb'
          refine ⟨w, hw, ?_⟩
          rw [← ctx.score i w (hGd hw), ← ctx.score i b hb]
          change gamma_margin K inp.j * inp.mval V i (TK.wslotSet acct.E) ≤ _
          rw [← hsv]; exact hlead
        · intro i
          have ha_nn : 0 ≤ a_tol TK.A_trial k inp.j / (k : ℝ) := by unfold a_tol N_prec; positivity
          have hev_nn : 0 ≤ pa.effVal V inp i := by
            rw [← hev]
            refine List.sum_nonneg fun x hx => ?_
            obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
            have hr : 0 ≤ TK.wslotResidual e := le_trans
              (le_of_lt (inv_N_prec_pow_pos k hk _)) (hacct.residual_floor e he)
            rw [hread i e he]
            exact mul_nonneg hr ((V (inp.reader i)).val_nonneg _)
          refine rowShortfall_le_of_forall (mul_nonneg ha_nn hev_nn) fun l hl => ?_
          rw [heffScore i l (hGd hl), heffScore i (acct.M_acct i) (hGd (hacct.matching i)),
            ← hev]
          exact hsh i l hl
      dsimp only [decideOutcome]
      split
      next h1 =>
        split
        next h2 =>
          split
          next h3 => exact ⟨hvalid h1.1 h1.2, fun i => by rw [← hev]; exact h2 i, h3⟩
          next h3 =>
            split
            next h4 =>
              refine ⟨hvalid h1.1 h1.2, fun i => by rw [← hev]; exact h2 i, ?_⟩
              have hc := h4.choose_spec
              have e1 : pa.effMean V inp h4.choose.1 =
                  (acct.E.map fun e => TK.wslotResidual e * e.stat * rv h4.choose.1 e.slot).sum /
                    (acct.E.map fun e => TK.wslotResidual e * rv h4.choose.1 e.slot).sum := by
                simp only [EnclosedAccount.effMean]; rw [hsi, hev]
              have e2 : pa.effMean V inp h4.choose.2 =
                  (acct.E.map fun e => TK.wslotResidual e * e.stat * rv h4.choose.2 e.slot).sum /
                    (acct.E.map fun e => TK.wslotResidual e * rv h4.choose.2 e.slot).sum := by
                simp only [EnclosedAccount.effMean]; rw [hsi, hev]
              rw [e1, e2]; exact hc
            next h4 => trivial
        next h2 =>
          split
          next h5 =>
            refine ⟨hvalid h1.1 h1.2, ?_, ?_⟩
            · obtain ⟨i, hi⟩ := h5.1; exact ⟨i, by rw [← hev]; exact hi⟩
            · obtain ⟨i, hi⟩ := h5.2; exact ⟨i, by rw [← hev]; exact hi⟩
          next h5 => trivial
      next h1 => trivial
  | discrepancy D i₁ i₂ =>
      have hsem := ctx.sem
      have hDsub : D.toSet ⊆ inp.W_slot.toSet := by
        have h1 := hsem.1
        rw [← ctx.slot] at h1
        exact h1.trans ctx.slot_sub
      have hsh : ∀ i, ∀ X ∈ [D, W], rv i X / rv i inp.W_slot = normShare V inp i X := by
        intro i X hX
        rw [ctx.read i X (List.mem_cons_of_mem _ (by simpa [heldPieces] using hX)),
          ctx.read i inp.W_slot List.mem_cons_self]
        rfl
      dsimp only [decideOutcome]
      split_ifs with h1 h2
      · have hc := h1.choose_spec
        rw [hsh _ D (by simp), hsh _ D (by simp)] at hc ⊢
        exact entrance_measured_sem (C_w := C_w) hinp D hDsub _ _ hc
      · have hc := h2.choose_spec
        rw [hsh _ W (by simp), hsh _ W (by simp)] at hc ⊢
        exact entrance_measured_sem (C_w := C_w) hinp W ctx.slot_sub _ _ hc
      · trivial

end Decide

/-! ## Part 7: The audit of one stopped layout -/

section Audit

variable {n K k : ℕ}

/-- Readers of title `l`: one incoming measure for each class among its open readers. -/
noncomputable def titleReaders (inp : EnclosedLevelInput n K k) (l : Fin k) : Finset (Fin n) :=
  (inp.G.readers l).image inp.reader

/-- One incoming measure for each class of the call. -/
noncomputable def classReaders (inp : EnclosedLevelInput n K k) : Finset (Fin n) :=
  Finset.univ.image inp.reader

/-- The G.3 audit of layout `a` with stopped record `steps`. It settles the layout's reserve in
`k` equal shares of the reference buyer, reads the child grants and the reserve shares of every
title in the title's incoming readers, reads the held pieces in every class reader, and decides
the call's outcome from these readings. -/
noncomputable def auditLayout (inp : EnclosedLevelInput n K k) (st : DensePrelimState n K k)
    (ext : DenseAuditExtData n K k) (a : Fin 2) (steps : List (ChildStep n K k)) :
    RWTree n (G3Result k) :=
  match steps.getLast? with
  | none => .pure (.handoff a .emptyRecord)
  | some last =>
      if hk : 1 ≤ k then
        (settleReserve k hk (inp.buyers inp.r_ref) (st.layout a).reserve).bind fun res =>
          (runFin k fun l => evalTable (titleReaders inp l) (listGrants steps l ++ res l)).bind
            fun tblT =>
              (evalTable (classReaders inp)
                  (inp.W_slot :: heldPieces last.input.W_slot last.out)).map fun tblA =>
                decideOutcome inp a steps.length last.input.W_slot
                  (fun l => (st.layout a).placed l ++ (listGrants steps l ++ res l))
                  (fun i l => inp.A_mod i l + ext.placedVal a i l +
                    ((listGrants steps l ++ res l).map fun S => tblT l S (inp.reader i)).sum)
                  (fun i S => tblA S (inp.reader i)) last.out
      else .pure (.handoff a .emptyRecord)

/-- Number of held pieces that the audit reads in every class reader. -/
def heldCount (steps : List (ChildStep n K k)) : ℕ :=
  match steps.getLast? with
  | none => 0
  | some last => (heldPieces last.input.W_slot last.out).length

/-- Query budget of `auditLayout`. -/
noncomputable def auditLayoutBudget (inp : EnclosedLevelInput n K k)
    (st : DensePrelimState n K k) (a : Fin 2) (steps : List (ChildStep n K k)) : ℕ :=
  (st.layout a).reserve.length * k +
    ((∑ l : Fin k, ((listGrants steps l).length + (st.layout a).reserve.length) *
        (titleReaders inp l).card) +
      (1 + heldCount steps) * (classReaders inp).card)

variable {C_w : ℝ} {V : Fin n → CakeValuation}

/-- Every step's slot lies in the first step's slot. -/
theorem chain_slots : ∀ (s : ChildStep n K k) (rest : List (ChildStep n K k)),
    FeedsChain (s :: rest) → (∀ t ∈ s :: rest, t.out.Sem C_w V t.input) →
    ∀ t ∈ s :: rest, t.input.W_slot.toSet ⊆ s.input.W_slot.toSet
  | s, [], _, _, t, ht => by rw [List.mem_singleton] at ht; subst ht; exact subset_rfl
  | s, s' :: rest, hch, hsem, t, ht => by
      obtain ⟨g, T, G', M', newA, hout, -, -, -, -, -, hW, -⟩ := feeds_cont hch.1
      have hs := hsem s List.mem_cons_self
      rw [hout] at hs
      have hT : s'.input.W_slot.toSet ⊆ s.input.W_slot.toSet := by
        rw [hW]
        exact (SetCover.ofSlotCover hs.1).rest_subset.trans' (by simp)
      rcases List.mem_cons.mp ht with rfl | ht'
      · exact subset_rfl
      · exact (chain_slots s' rest hch.2 (fun u hu => hsem u (List.mem_cons_of_mem s hu)) t
          ht').trans hT

/-- When the last step continued, so did the first. -/
lemma head_continued_of_last : ∀ (s : ChildStep n K k) (rest : List (ChildStep n K k)),
    FeedsChain (s :: rest) →
    ((s :: rest).getLast (List.cons_ne_nil _ _)).IsContinued → s.IsContinued
  | s, [], _, h => by simpa using h
  | s, s' :: rest, hch, _ => by
      obtain ⟨g, T, G', M', newA, hout, -⟩ := feeds_cont hch.1
      unfold ChildStep.IsContinued; rw [hout]; trivial

lemma isContinued_iff {s : ChildStep n K k} :
    s.IsContinued ↔ ∃ g T G' M' newA, s.out = .continued g T G' M' newA := by
  unfold ChildStep.IsContinued
  split
  · rename_i g T G' M' newA hout; exact ⟨fun _ => ⟨g, T, G', M', newA, hout⟩, fun _ => trivial⟩
  · rename_i hne
    refine ⟨False.elim, fun ⟨g, T, G', M', newA, h⟩ => hne g T G' M' newA h⟩

/-- What the readings of `auditLayout` establish: the decision is taken in a valid context,
on the layout's grants with the reserve shares `rs`. -/
def AuditTrace (C_w : ℝ) (V : Fin n → CakeValuation) (inp : EnclosedLevelInput n K k)
    (st : DensePrelimState n K k) (a : Fin 2) (steps : List (ChildStep n K k))
    (res : G3Result k) : Prop :=
  ∃ last ∈ steps.getLast?, ∃ (rs : Fin k → List CakeSlot) (sc : Fin k → Fin k → ℝ)
    (rv : Fin k → CakeSlot → ℝ),
    SetCover (TK.slotListSet (st.layout a).reserve) rs [] ∧
    DecideCtx C_w V inp steps.length last.input.W_slot
      (fun l => (st.layout a).placed l ++ (listGrants steps l ++ rs l)) sc rv last.input last.out ∧
    res = decideOutcome inp a steps.length last.input.W_slot
      (fun l => (st.layout a).placed l ++ (listGrants steps l ++ rs l)) sc rv last.out

/-- The audit of one layout reads correct values, within `auditLayoutBudget` queries. -/
theorem auditLayout_trace (hCw : 0 ≤ C_w) {inp : EnclosedLevelInput n K k} {j₀ : ℕ}
    (hinp : inp.Valid j₀ V) {st : DensePrelimState n K k} (hst : st.Valid j₀ V inp)
    {ext : DenseAuditExtData n K k} (hext : DenseAuditExtValid j₀ V inp st ext) (a : Fin 2)
    {steps : List (ChildStep n K k)}
    (hrec : LayoutRecord.Valid C_w j₀ V inp (st.layout a).child steps) :
    RWTree.Spec V (AuditTrace C_w V inp st a steps) (auditLayoutBudget inp st a steps)
      (auditLayout inp st ext a steps) := by
  classical
  obtain ⟨s, rest, hsteps, hs0⟩ := hrec.head
  subst hsteps
  have hk : 1 ≤ k := le_trans (by norm_num) hinp.two_le_k
  have hne : (s :: rest) ≠ [] := List.cons_ne_nil _ _
  set last := (s :: rest).getLast hne with hlast
  have hgl : (s :: rest).getLast? = some last := List.getLast?_eq_some_getLast hne
  have hFeeds : FeedsChain (s :: rest) := feedsChain_of_indexed _ hrec.chained
  have hsems : ∀ t ∈ s :: rest, t.out.Sem C_w V t.input := fun t ht => (hrec.valid t ht).2.2
  have hlastMem : last ∈ s :: rest := List.getLast_mem hne
  have hframe := chain_frame s rest hFeeds last hlastMem
  obtain ⟨hcj, hcfr⟩ := And.intro (hst.child_j a) (hst.child_frame a)
  -- The cover of the call's slot by the layout.
  have hcov0 : SetCover inp.W_slot.toSet (st.layout a).placed
      ([(st.layout a).child.W_slot] ++ (st.layout a).reserve) := by
    simpa using SetCover.ofSlotCover (hst.cover a)
  have hchain : SetCover (TK.slotListSet [(st.layout a).child.W_slot]) (listGrants (s :: rest))
      (outRest last.input.W_slot last.out) := by
    rw [TK.slotListSet_singleton, ← hs0]
    exact chain_cover s rest hFeeds hsems
  have hcov1 := (hcov0.refine hchain).perm List.perm_append_comm
  have hrespw : (st.layout a).reserve.Pairwise fun S T => Disjoint S.toSet T.toSet :=
    (List.pairwise_cons.mp (hst.cover a).rest_pw).2
  have hWa : (st.layout a).child.W_slot.toSet ⊆ inp.W_slot.toSet :=
    (SetCover.ofSlotCover (hst.cover a)).rest_subset.trans' (subset_slotListSet (by simp))
  rw [auditLayout, hgl]
  dsimp only
  simp only [hk, ↓reduceDIte]
  refine RWTree.Spec.bind (settleReserve_spec V k hk (inp.buyers inp.r_ref) _ hrespw)
    fun res ⟨hresCov, hresLen⟩ => ?_
  have hcov2 := hcov1.refine hresCov
  set pieces : Fin k → List CakeSlot := fun l => listGrants (s :: rest) l ++ res l
  set fg : Fin k → List CakeSlot := fun l => (st.layout a).placed l ++ pieces l with hfg
  have hcov : SetCover inp.W_slot.toSet fg (outRest last.input.W_slot last.out) := by
    have e : fg = fun l => ((st.layout a).placed l ++ listGrants (s :: rest) l) ++ res l := by
      funext l; simp [hfg, pieces, List.append_assoc]
    rw [e]; simpa using hcov2
  have hbudget :
      (∑ l : Fin k, (pieces l).length * (titleReaders inp l).card) +
          (inp.W_slot :: heldPieces last.input.W_slot last.out).length *
            (classReaders inp).card ≤
        (∑ l : Fin k, ((listGrants (s :: rest) l).length + (st.layout a).reserve.length) *
            (titleReaders inp l).card) +
          (1 + heldCount (s :: rest)) * (classReaders inp).card := by
    have e1 : ∀ l, (pieces l).length = (listGrants (s :: rest) l).length +
        (st.layout a).reserve.length := fun l => by
      simp only [pieces, List.length_append, hresLen l]
    have e2 : heldCount (s :: rest) = (heldPieces last.input.W_slot last.out).length := by
      unfold heldCount; rw [hgl]
    have hsum : (∑ l : Fin k, (pieces l).length * (titleReaders inp l).card) =
        ∑ l : Fin k, ((listGrants (s :: rest) l).length + (st.layout a).reserve.length) *
          (titleReaders inp l).card :=
      Finset.sum_congr rfl fun l _ => by rw [e1 l]
    rw [hsum, e2, List.length_cons, Nat.add_comm _ 1]
  refine RWTree.Spec.mono_budget ?_ hbudget
  refine RWTree.Spec.bind (spec_runFin k
    (fun l tbl => ∀ S ∈ pieces l, ∀ r ∈ titleReaders inp l, tbl S r = (V r).val S.toSet)
    (fun l => (pieces l).length * (titleReaders inp l).card) _
    (fun l => evalTable_spec V _ (pieces l))) fun tblT htblT => ?_
  refine RWTree.Spec.map (evalTable_spec V _ _) fun tblA htblA => ?_
  refine ⟨last, hgl, res, _, _, hresCov, ⟨?_, rfl, ?_, ?_, ?_, hcov, ?_, ?_, ?_, ?_⟩, rfl⟩
  · exact hsems last hlastMem
  · refine (chain_slots s rest hFeeds hsems last hlastMem).trans ?_
    rw [hs0]; exact hWa
  · rw [hframe.1, hs0, hcj]
  · have h1 := (chain_graphs s rest hFeeds hsems).1
    rw [hs0, hcfr.2.2.2] at h1
    exact h1
  · intro i l hil
    have hpw := hcov.grants_pw l
    have hval := val_slotListSet_append (V (inp.reader i)) hpw
    have hm : ((pieces l).map fun S => tblT l S (inp.reader i)).sum =
        ((pieces l).map fun S => (V (inp.reader i)).val S.toSet).sum :=
      congrArg List.sum (List.map_congr_left fun S hS => htblT l S hS (inp.reader i)
        (Finset.mem_image_of_mem _ ((inp.G.mem_readers).mpr hil)))
    have hp := hext.placedVal_eq a i l hil
    show inp.A_mod i l + ext.placedVal a i l + ((pieces l).map fun S => tblT l S (inp.reader i)).sum =
      inp.A_mod i l + (V (inp.reader i)).val (TK.slotListSet ((st.layout a).placed l ++ pieces l))
    rw [hval, hm, hp]
    unfold EnclosedLevelInput.mval
    ring
  · intro i S hS
    exact htblA S hS (inp.reader i) (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  · intro g T G' M' newA hout
    have hlc : last.IsContinued := isContinued_iff.mpr ⟨g, T, G', M', newA, hout⟩
    obtain ⟨g₀, T₀, G₀, M₀', A₀, hout₀⟩ :=
      isContinued_iff.mp (head_continued_of_last s rest hFeeds hlc)
    have hlt := continued_numEdges_lt hout₀ (hsems s List.mem_cons_self)
    have hret : last.retGraph = G' := by unfold ChildStep.retGraph; rw [hout]
    have hret₀ : s.retGraph = G₀ := by unfold ChildStep.retGraph; rw [hout₀]
    have hsub := (chain_graphs s rest hFeeds hsems).2
    rw [hret, hret₀] at hsub
    rw [hs0, hcfr.2.2.2] at hlt
    exact lt_of_le_of_lt (Finset.card_le_card hsub) hlt
  · intro g T G' M' newA hout hch
    have hlc : last.IsContinued := isContinued_iff.mpr ⟨g, T, G', M', newA, hout⟩
    have hret : last.retGraph = G' := by unfold ChildStep.retGraph; rw [hout]
    have hG'sub : G'.edges ⊆ inp.G.edges := by
      have h1 := (chain_graphs s rest hFeeds hsems).1
      have h2 := retGraph_sub (hsems last hlastMem)
      rw [hret] at h2
      rw [hs0, hcfr.2.2.2] at h1
      exact h2.trans h1
    have hj1 : 1 ≤ inp.j := hinp.j₀_pos.trans hinp.j₀_le
    rcases hch with hlen | hstop | hloss
    · obtain ⟨c, hc, hpc⟩ := chain_charge s rest hFeeds hsems hlc
      rw [hret, hs0, hcfr.2.1, hcfr.2.2.1, hcfr.2.2.2] at hpc
      rw [hs0, hcj] at hc
      refine ⟨c, le_trans (le_of_eq ?_) hc, hpc⟩
      rw [hlen, GlobalComplexity.trialW_succ C_w K hj1]
      push_cast
      field_simp
      norm_num
    · exact continued_charge_of_event hCw le_rfl hG'sub
        (PhaseLeafEvent.levelStop hj1 hinp.j_le hstop)
    · refine continued_charge_of_event hCw le_rfl hG'sub
        (PhaseLeafEvent.cumLossStop hj1 hinp.j_le ?_)
      rw [embedToPhase_numEdges, embedToPhase_numEdges]
      exact hloss

/-- Soundness of the audit of one layout: every verified outcome meets the call's postcondition,
within `auditLayoutBudget` queries. -/
theorem auditLayout_spec (hCw : 0 ≤ C_w) {inp : EnclosedLevelInput n K k} {j₀ : ℕ}
    (hinp : inp.Valid j₀ V) {st : DensePrelimState n K k} (hst : st.Valid j₀ V inp)
    {ext : DenseAuditExtData n K k} (hext : DenseAuditExtValid j₀ V inp st ext) (a : Fin 2)
    {steps : List (ChildStep n K k)}
    (hrec : LayoutRecord.Valid C_w j₀ V inp (st.layout a).child steps) :
    RWTree.Spec V (fun res => res.Valid C_w V inp) (auditLayoutBudget inp st a steps)
      (auditLayout inp st ext a steps) :=
  (auditLayout_trace hCw hinp hst hext a hrec).mono_post
    fun _ ⟨_, _, _, _, _, _, ctx, hres⟩ => hres ▸ decideOutcome_valid hinp a _ _ _ _ _ _ _ ctx

end Audit

/-! ## Part 8: Both layouts, the query bound, and the main specification -/

section Top

variable {n K k : ℕ}

/-- The G.3 audit of a dense level-`j` call: lift layout `0` if its readings verify an outcome,
else lift layout `1`, else hand off. -/
noncomputable def runDenseAuditG3 (inp : EnclosedLevelInput n K k) (st : DensePrelimState n K k)
    (ext : DenseAuditExtData n K k) (records : Fin 2 → List (ChildStep n K k)) :
    RWTree n (G3Result k) :=
  (auditLayout inp st ext 0 (records 0)).bind fun r₀ =>
    match r₀ with
    | .verified out => .pure (.verified out)
    | .handoff _ _ => auditLayout inp st ext 1 (records 1)

/-- Appendix H for a stopped layout: every child return hands each title at most `P` pieces, a
held chart has at most `P` pieces, and the layout's reserve has at most `P` slots. The children's
`EnclosedLevelOutcome.Sem` does not record these counts. -/
structure RecordPieceBound (P : ℕ) (L : DenseLayout n K k) (steps : List (ChildStep n K k)) :
    Prop where
  grants : ∀ s ∈ steps, ∀ l, (outGrants s.out l).length ≤ P
  held : ∀ s ∈ steps, ∀ acct kind, s.out = .earlyDivision acct kind → acct.E.length ≤ P
  reserve : L.reserve.length ≤ P

lemma listGrants_length_le {P : ℕ} : ∀ (steps : List (ChildStep n K k)),
    (∀ s ∈ steps, ∀ l, (outGrants s.out l).length ≤ P) →
    ∀ l, (listGrants steps l).length ≤ steps.length * P
  | [], _, _ => by simp
  | s :: rest, h, l => by
      rw [listGrants_cons, List.length_append, List.length_cons, Nat.succ_mul]
      have h1 := h s List.mem_cons_self l
      have h2 := listGrants_length_le rest (fun t ht => h t (List.mem_cons_of_mem s ht)) l
      omega

lemma heldPieces_length_le {P : ℕ} (W : CakeSlot) (o : EnclosedLevelOutcome k)
    (h : ∀ acct kind, o = .earlyDivision acct kind → acct.E.length ≤ P) :
    (heldPieces W o).length ≤ P + 2 := by
  cases o with
  | completed g M => simp [heldPieces]
  | continued g T G' M' newA => simp [heldPieces]
  | earlyDivision acct kind =>
      have := h acct kind rfl
      simp only [heldPieces, List.length_map]; omega
  | discrepancy D i₁ i₂ => simp [heldPieces]

lemma heldCount_le {P : ℕ} (steps : List (ChildStep n K k))
    (h : ∀ s ∈ steps, ∀ acct kind, s.out = .earlyDivision acct kind → acct.E.length ≤ P) :
    heldCount steps ≤ P + 2 := by
  unfold heldCount
  split
  · omega
  · rename_i last hlast
    exact heldPieces_length_le _ _ (h last (List.mem_of_getLast? hlast))

/-- A title's class readers: one if all its open readers share a class, else at most one per
active incidence at the title. -/
theorem sum_titleReaders_card_le (inp : EnclosedLevelInput n K k) :
    ∑ l : Fin k, (titleReaders inp l).card ≤ k + inp.activeEdges.card := by
  classical
  have hfib : inp.activeEdges.card =
      ∑ l : Fin k, (inp.activeEdges.filter fun e => e.2 = l).card :=
    Finset.card_eq_sum_card_fiberwise (fun _ _ => Finset.mem_univ _)
  have hl : ∀ l : Fin k, (titleReaders inp l).card ≤
      1 + (inp.activeEdges.filter fun e => e.2 = l).card := by
    intro l
    by_cases hpriv : inp.IsPrivateTitle l
    · have : (titleReaders inp l).card ≤ 1 := by
        refine Finset.card_le_one.mpr fun x hx y hy => ?_
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
        obtain ⟨i', hi', rfl⟩ := Finset.mem_image.mp hy
        have hc := hpriv i i' ((inp.G.mem_readers).mp hi) ((inp.G.mem_readers).mp hi')
        simp [EnclosedLevelInput.reader, hc]
      omega
    · have h1 : (titleReaders inp l).card ≤ (inp.G.readers l).card := Finset.card_image_le
      have h2 : (inp.G.readers l).card ≤ (inp.activeEdges.filter fun e => e.2 = l).card := by
        refine Finset.card_le_card_of_injOn (fun i => (i, l)) (fun i hi => ?_) ?_
        · have hil := (inp.G.mem_readers).mp (Finset.mem_coe.mp hi)
          refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨?_, rfl⟩)
          unfold EnclosedLevelInput.activeEdges
          exact Finset.mem_filter.mpr ⟨hil, hpriv⟩
        · intro x _ y _ hxy
          exact (Prod.mk.inj hxy).1
      omega
  calc ∑ l : Fin k, (titleReaders inp l).card
      ≤ ∑ l : Fin k, (1 + (inp.activeEdges.filter fun e => e.2 = l).card) :=
        Finset.sum_le_sum fun l _ => hl l
    _ = k + inp.activeEdges.card := by
        rw [Finset.sum_add_distrib, hfib]; simp

/-- The deepest dense levels still have `T_{j-1}^{4/5} = 128^{4(j-1)} ≤ K`. -/
theorem pow_four_le_K {K j : ℕ} (hK : 25600 ^ 50 ≤ K) (hj : j ≤ GlobalComplexity.levelsH K) :
    (128 : ℝ) ^ (4 * (j - 1)) ≤ (K : ℝ) := by
  have hK2 : 2 ≤ K := le_trans (by norm_num) hK
  have hK1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast le_trans (by norm_num) hK
  have h1 := GlobalComplexity.pow_levelsH_le hK2
  have h2 := mul_log_two_mul_le_rpow hK
  have hroot : 0 ≤ (K : ℝ) ^ ((1 : ℝ) / 25) := by positivity
  have h3 : (128 : ℝ) ^ (j - 1) ≤ (K : ℝ) ^ ((1 : ℝ) / 25) := by
    calc (128 : ℝ) ^ (j - 1) ≤ (128 : ℝ) ^ GlobalComplexity.levelsH K :=
          pow_le_pow_right₀ (by norm_num) (by omega)
      _ ≤ 128 * Real.log (2 * (K : ℝ)) := h1
      _ ≤ (1 / 2 : ℝ) * (K : ℝ) ^ ((1 : ℝ) / 25) := h2
      _ ≤ (K : ℝ) ^ ((1 : ℝ) / 25) := by linarith
  calc (128 : ℝ) ^ (4 * (j - 1)) = ((128 : ℝ) ^ (j - 1)) ^ 4 := by
        rw [← pow_mul, mul_comm]
    _ ≤ ((K : ℝ) ^ ((1 : ℝ) / 25)) ^ 4 := pow_le_pow_left₀ (by positivity) h3 4
    _ = (K : ℝ) ^ ((4 : ℝ) / 25) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
    _ ≤ (K : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hK1 (by norm_num)
    _ = (K : ℝ) := Real.rpow_one _

/-- Explicit constant of the G.3 audit, for children that hand out at most `P` pieces. -/
noncomputable def C_w_g3 (P : ℕ) : ℝ :=
  128 / 15 * (2 * (P : ℝ) + 3 + 602 * (128 ^ 3 + 1) * (P : ℝ))

lemma C_w_g3_pos (P : ℕ) : 0 < C_w_g3 P := by
  unfold C_w_g3; positivity

/-- Queries of the audit of one layout, in terms of the piece bound and the audience. -/
theorem auditLayoutBudget_le {C_w : ℝ} {j₀ : ℕ} {V : Fin n → CakeValuation}
    {inp : EnclosedLevelInput n K k} {st : DensePrelimState n K k} {P : ℕ} (a : Fin 2)
    {steps : List (ChildStep n K k)}
    (hrec : LayoutRecord.Valid C_w j₀ V inp (st.layout a).child steps)
    (hP : RecordPieceBound P (st.layout a) steps) :
    auditLayoutBudget inp st a steps ≤
      (2 * P + 3) * k + (128 ^ 3 + 1) * P * (k + inp.activeEdges.card) := by
  have hres := hP.reserve
  have hlen := hrec.length_le
  have hg : ∀ l, (listGrants steps l).length + (st.layout a).reserve.length ≤ (128 ^ 3 + 1) * P :=
    fun l => by
      have := listGrants_length_le steps hP.grants l
      have h2 : steps.length * P ≤ 128 ^ 3 * P := Nat.mul_le_mul_right P hlen
      nlinarith
  have hsum : (∑ l : Fin k, ((listGrants steps l).length + (st.layout a).reserve.length) *
      (titleReaders inp l).card) ≤ (128 ^ 3 + 1) * P * (k + inp.activeEdges.card) := by
    calc (∑ l : Fin k, ((listGrants steps l).length + (st.layout a).reserve.length) *
          (titleReaders inp l).card)
        ≤ ∑ l : Fin k, (128 ^ 3 + 1) * P * (titleReaders inp l).card :=
          Finset.sum_le_sum fun l _ => Nat.mul_le_mul_right _ (hg l)
      _ = (128 ^ 3 + 1) * P * ∑ l : Fin k, (titleReaders inp l).card := by
          rw [Finset.mul_sum]
      _ ≤ (128 ^ 3 + 1) * P * (k + inp.activeEdges.card) :=
          Nat.mul_le_mul_left _ (sum_titleReaders_card_le inp)
  have hcls : (classReaders inp).card ≤ k := by
    unfold classReaders
    exact Finset.card_image_le.trans (by simp)
  have hheld := heldCount_le steps hP.held
  unfold auditLayoutBudget
  have h1 : (st.layout a).reserve.length * k ≤ P * k := Nat.mul_le_mul_right k hres
  have h2 : (1 + heldCount steps) * (classReaders inp).card ≤ (P + 3) * k :=
    Nat.mul_le_mul (by omega) hcls
  nlinarith

/-- Two layouts fit in `15/64` of the level budget. -/
theorem two_layouts_le_budget {C_w : ℝ} {P : ℕ} (hCw : C_w_g3 P ≤ C_w) {j₀ : ℕ}
    {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} (hinp : inp.Valid j₀ V)
    (hdense : inp.j ≤ GlobalComplexity.levelsH K) {q : ℕ}
    (hq : q ≤ 2 * ((2 * P + 3) * k + (128 ^ 3 + 1) * P * (k + inp.activeEdges.card))) :
    (q : ℝ) ≤ (15 / 64 : ℝ) * levelWorkBudget C_w K inp.j := by
  set B : ℝ := (K : ℝ) ^ 2 / (128 : ℝ) ^ (4 * (inp.j - 1)) with hB
  have hpow_pos : (0 : ℝ) < (128 : ℝ) ^ (4 * (inp.j - 1)) := by positivity
  have hK25 : 25600 ^ 50 ≤ K :=
    le_trans (le_max_left _ _) hinp.K_cutoff
  have hpowK := pow_four_le_K hK25 hdense
  have hKpos : (0 : ℝ) < (K : ℝ) := lt_of_lt_of_le hpow_pos hpowK
  have hkK : (k : ℝ) ≤ (K : ℝ) := by exact_mod_cast hinp.k_le
  have hKB : (K : ℝ) ≤ B := by
    rw [hB, le_div_iff₀ hpow_pos, sq]
    exact mul_le_mul_of_nonneg_left hpowK hKpos.le
  have hA : GlobalComplexity.budgetA K (inp.j - 1) ≤ B := by
    unfold GlobalComplexity.budgetA GlobalComplexity.scaleT
    rw [hB]
    push_cast
    exact div_le_div_of_nonneg_left (by positivity) hpow_pos
      (pow_le_pow_right₀ (by norm_num) (by omega))
  have hact : (inp.activeEdges.card : ℝ) ≤ 601 * B := by
    have := hinp.audience
    unfold C_aud at this
    linarith
  have hPr : (0 : ℝ) ≤ (P : ℝ) := Nat.cast_nonneg P
  have hq' : (q : ℝ) ≤ 2 * ((2 * (P : ℝ) + 3) * (k : ℝ) +
      (128 ^ 3 + 1) * (P : ℝ) * ((k : ℝ) + (inp.activeEdges.card : ℝ))) := by
    exact_mod_cast hq
  have hbound : 2 * ((2 * (P : ℝ) + 3) * (k : ℝ) +
      (128 ^ 3 + 1) * (P : ℝ) * ((k : ℝ) + (inp.activeEdges.card : ℝ))) ≤
      2 * (2 * (P : ℝ) + 3 + 602 * (128 ^ 3 + 1) * (P : ℝ)) * B := by
    have hkB : (k : ℝ) ≤ B := hkK.trans hKB
    have e1 : (2 * (P : ℝ) + 3) * (k : ℝ) ≤ (2 * (P : ℝ) + 3) * B :=
      mul_le_mul_of_nonneg_left hkB (by positivity)
    have e2 : (k : ℝ) + (inp.activeEdges.card : ℝ) ≤ 602 * B := by linarith
    have e3 : (128 ^ 3 + 1) * (P : ℝ) * ((k : ℝ) + (inp.activeEdges.card : ℝ)) ≤
        (128 ^ 3 + 1) * (P : ℝ) * (602 * B) :=
      mul_le_mul_of_nonneg_left e2 (by positivity)
    nlinarith
  have hbudget : levelWorkBudget C_w K inp.j = C_w * B := by
    unfold levelWorkBudget; rw [hB]; ring
  have hB0 : 0 ≤ B := by positivity
  have hC : (15 / 64 : ℝ) * C_w_g3 P * B ≤ (15 / 64 : ℝ) * C_w * B := by
    have := mul_le_mul_of_nonneg_right hCw hB0
    nlinarith
  have hCeq : (15 / 64 : ℝ) * C_w_g3 P * B =
      2 * (2 * (P : ℝ) + 3 + 602 * (128 ^ 3 + 1) * (P : ℝ)) * B := by
    unfold C_w_g3; ring
  rw [hbudget]
  linarith

/-- **The G.3 audit of a dense level.** For children that hand out at most `P` pieces
(`RecordPieceBound`), every verified outcome meets the call's postcondition
`EnclosedLevelOutcome.Sem`, and the audit uses at most `15/64` of the level budget whenever
`C_w ≥ C_w_g3 P`. -/
theorem runDenseAuditG3_spec {n K k j₀ : ℕ} {C_w : ℝ} {P : ℕ} (hCw : C_w_g3 P ≤ C_w)
    (V : Fin n → CakeValuation) (inp : EnclosedLevelInput n K k) (hinp : inp.Valid j₀ V)
    (hdense : inp.j ≤ GlobalComplexity.levelsH K)
    (st : DensePrelimState n K k) (hst : st.Valid j₀ V inp)
    (ext : DenseAuditExtData n K k) (hext : DenseAuditExtValid j₀ V inp st ext)
    (records : Fin 2 → List (ChildStep n K k))
    (hrec : ∀ a : Fin 2, LayoutRecord.Valid C_w j₀ V inp (st.layout a).child (records a))
    (hP : ∀ a : Fin 2, RecordPieceBound P (st.layout a) (records a)) :
    SpecDep V
      (fun out q => (q : ℝ) ≤ (15 / 64 : ℝ) * levelWorkBudget C_w K inp.j ∧
        out.Valid C_w V inp)
      (runDenseAuditG3 inp st ext records) := by
  have hC0 : 0 ≤ C_w := (C_w_g3_pos P).le.trans hCw
  have hs : RWTree.Spec V (fun out => out.Valid C_w V inp)
      (auditLayoutBudget inp st 0 (records 0) + auditLayoutBudget inp st 1 (records 1))
      (runDenseAuditG3 inp st ext records) := by
    refine RWTree.Spec.bind (auditLayout_spec hC0 hinp hst hext 0 (hrec 0)) fun r₀ hr₀ => ?_
    cases r₀ with
    | verified out => exact .pure hr₀
    | handoff b reason => exact auditLayout_spec hC0 hinp hst hext 1 (hrec 1)
  refine (SpecDep.of_spec hs).mono fun out q ⟨hv, hq⟩ => ⟨?_, hv⟩
  refine two_layouts_le_budget hCw hinp hdense (le_trans hq ?_)
  have h0 := auditLayoutBudget_le 0 (hrec 0) (hP 0)
  have h1 := auditLayoutBudget_le 1 (hrec 1) (hP 1)
  omega

end Top

/-! ## Part 9: When the audit verifies an outcome

The audit hands off only in the regimes that Section F.5 sends to the anchor and the small-tail
exits. The lemmas below show two regimes in which it verifies the child's outcome.
* A discrepancy found by the first child on its working slot `W_a` is large enough for a
  measurement on the entrance account, because `W_a` is worth at least `F / 2` of the call's slot
  (`DenseAuditExtValid.slot_share`).
* When the readings agree with the child's model up to a constant per row, as they do under (b)
  without reader substitution, compression error, clipping or reserve value, every outcome of a
  first child that stopped is lifted.
-/

section Cover

variable {n K k : ℕ}

lemma gap_pow_aux {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1 / 1000) (m : ℕ) :
    2 * x ^ (m + 1000) ≤ x ^ 3 / 4 * x ^ m := by
  have h997 : x ^ 997 ≤ 1 / 1000 :=
    (pow_le_of_le_one hx0.le (hx1.trans (by norm_num)) (by norm_num)).trans hx1
  have e : x ^ (m + 1000) = x ^ m * x ^ 3 * x ^ 997 := by
    rw [show m + 1000 = m + 3 + 997 by omega, pow_add, pow_add]
  rw [e]
  have hy : 0 ≤ x ^ m * x ^ 3 := by positivity
  have := mul_le_mul_of_nonneg_left h997 hy
  nlinarith

/-- The two thresholds are far apart: a discrepancy of `W_a` lifts to the entrance account. -/
lemma discrepancy_lifts_threshold (k : ℕ) (hk : 1 ≤ k) :
    entranceGapThreshold k ≤ F_slot k / 4 * (N_prec k)⁻¹ ^ c_disc := by
  have hN : (1000 : ℝ) ≤ N_prec k := by
    unfold N_prec
    have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have hx0 : 0 < (N_prec k)⁻¹ := inv_pos.mpr (lt_of_lt_of_le (by norm_num) hN)
  have hx1 : (N_prec k)⁻¹ ≤ 1 / 1000 := by
    rw [one_div]; exact inv_anti₀ (by norm_num) hN
  have h := gap_pow_aux hx0 hx1 c_disc
  have hc : TK.c_gap_trial = c_disc + 1000 := by unfold TK.c_gap_trial c_disc; norm_num
  have e1 : entranceGapThreshold k = 2 * (N_prec k)⁻¹ ^ (c_disc + 1000) := by
    unfold entranceGapThreshold; rw [hc]
  have e2 : F_slot k = (N_prec k)⁻¹ ^ 3 := by unfold F_slot; rfl
  rw [e1, e2]
  exact h

/-- A discrepancy of the first child lifts to a measured division on the entrance account. -/
theorem decide_discrepancy_verified {C_w : ℝ} {V : Fin n → CakeValuation}
    {inp : EnclosedLevelInput n K k} {j₀ : ℕ} (hinp : inp.Valid j₀ V) (a : Fin 2) (len : ℕ)
    (W : CakeSlot) (fg : Fin k → List CakeSlot) (sc : Fin k → Fin k → ℝ)
    (rv : Fin k → CakeSlot → ℝ) (lastIn : EnclosedLevelInput n K k) (D : CakeSlot)
    (i₁ i₂ : Fin k) (ctx : DecideCtx C_w V inp len W fg sc rv lastIn (.discrepancy D i₁ i₂))
    (r₁ r₂ : Fin k) (hr₁ : inp.reader r₁ = lastIn.reader i₁)
    (hr₂ : inp.reader r₂ = lastIn.reader i₂)
    (hshare : F_slot k / 2 * inp.mval V r₁ inp.W_slot.toSet ≤ inp.mval V r₁ W.toSet) :
    ∃ o, decideOutcome inp a len W fg sc rv (.discrepancy D i₁ i₂) = .verified o := by
  classical
  have hk : 1 ≤ k := le_trans (by norm_num) hinp.two_le_k
  obtain ⟨hDW, hgap⟩ := ctx.sem
  rw [← ctx.slot] at hDW hgap
  have hm : ∀ (r i : Fin k), inp.reader r = lastIn.reader i →
      ∀ X : Set ℝ, lastIn.mval V i X = inp.mval V r X := by
    intro r i h X; simp [EnclosedLevelInput.mval, h]
  rw [hm r₁ i₁ hr₁, hm r₁ i₁ hr₁, hm r₂ i₂ hr₂, hm r₂ i₂ hr₂] at hgap
  -- The shares of `W` and the normalized values of `D` in the two rows.
  set w₁ := inp.mval V r₁ inp.W_slot.toSet
  set w₂ := inp.mval V r₂ inp.W_slot.toSet
  set a₁ := inp.mval V r₁ W.toSet
  set a₂ := inp.mval V r₂ W.toSet
  set d₁ := inp.mval V r₁ D.toSet
  set d₂ := inp.mval V r₂ D.toSet
  have hw₁ : 0 < w₁ := hinp.mval_pos r₁
  have hw₂ : 0 < w₂ := hinp.mval_pos r₂
  have hd₁ : 0 ≤ d₁ := (V _).val_nonneg _
  have hd₂ : 0 ≤ d₂ := (V _).val_nonneg _
  have hda₁ : d₁ ≤ a₁ := (V _).val_mono hDW
  have hda₂ : d₂ ≤ a₂ := (V _).val_mono hDW
  have hF : 0 < F_slot k := by unfold F_slot; exact inv_N_prec_pow_pos k hk 3
  have ha₁ : 0 < a₁ := lt_of_lt_of_le (by positivity) hshare
  have hx₂ : 0 ≤ d₂ / a₂ ∧ d₂ / a₂ ≤ 1 := by
    rcases (eq_or_lt_of_le ((V _).val_nonneg W.toSet : (0 : ℝ) ≤ a₂)) with h0 | hpos
    · have : d₂ / a₂ = 0 := by rw [show a₂ = 0 from h0.symm, div_zero]
      rw [this]; norm_num
    · exact ⟨div_nonneg hd₂ hpos.le, (div_le_one hpos).mpr hda₂⟩
  have hfac : ∀ (d a w : ℝ), 0 ≤ d → d ≤ a → 0 < w → d / w = a / w * (d / a) := by
    intro d a w hd hda hw
    rcases eq_or_lt_of_le (hd.trans hda) with h0 | hpos
    · rw [← h0] at hda ⊢; have : d = 0 := le_antisymm hda hd; simp [this]
    · field_simp
  set s₁ := a₁ / w₁
  set s₂ := a₂ / w₂
  set x₁ := d₁ / a₁
  set x₂ := d₂ / a₂
  have hs₁ : F_slot k / 2 ≤ s₁ := by rw [le_div_iff₀ hw₁]; exact hshare
  set g := |x₁ - x₂|
  have hg : (N_prec k)⁻¹ ^ c_disc ≤ g := hgap
  have hthr := discrepancy_lifts_threshold k hk
  have hkey : entranceGapThreshold k ≤ |d₁ / w₁ - d₂ / w₂| ∨
      entranceGapThreshold k ≤ |a₁ / w₁ - a₂ / w₂| := by
    have hlow : entranceGapThreshold k ≤ s₁ * g / 2 := by
      have h1 : F_slot k / 4 * (N_prec k)⁻¹ ^ c_disc ≤ s₁ / 2 * g := by
        have hc0 : 0 ≤ (N_prec k)⁻¹ ^ c_disc := (inv_N_prec_pow_pos k hk _).le
        calc F_slot k / 4 * (N_prec k)⁻¹ ^ c_disc = F_slot k / 2 / 2 * (N_prec k)⁻¹ ^ c_disc := by
              ring
          _ ≤ s₁ / 2 * g := mul_le_mul (by linarith) hg hc0 (by positivity)
      linarith
    rw [hfac d₁ a₁ w₁ hd₁ hda₁ hw₁, hfac d₂ a₂ w₂ hd₂ hda₂ hw₂]
    by_cases hsd : s₁ * g / 2 ≤ |s₁ - s₂|
    · exact Or.inr (hlow.trans hsd)
    · left
      push Not at hsd
      have e : s₁ * x₁ - s₂ * x₂ = s₁ * (x₁ - x₂) + x₂ * (s₁ - s₂) := by ring
      have h1 : |x₂ * (s₁ - s₂)| ≤ |s₁ - s₂| := by
        rw [abs_mul, abs_of_nonneg hx₂.1]
        exact mul_le_of_le_one_left (abs_nonneg _) hx₂.2
      have h2 : |s₁ * (x₁ - x₂)| = s₁ * g := by
        rw [abs_mul, abs_of_nonneg (le_trans (by positivity) hs₁)]
      have h3 : s₁ * g - |s₁ - s₂| ≤ |s₁ * x₁ - s₂ * x₂| := by
        rw [e]
        have := abs_sub_abs_le_abs_sub (s₁ * (x₁ - x₂)) (-(x₂ * (s₁ - s₂)))
        rw [sub_neg_eq_add, abs_neg] at this
        linarith
      linarith
  have hsh : ∀ i, ∀ X ∈ [D, W], rv i X / rv i inp.W_slot = normShare V inp i X := by
    intro i X hX
    rw [ctx.read i X (List.mem_cons_of_mem _ (by simpa [heldPieces] using hX)),
      ctx.read i inp.W_slot List.mem_cons_self]
    rfl
  dsimp only [decideOutcome]
  split
  · exact ⟨_, rfl⟩
  · rename_i hno₁
    split
    · exact ⟨_, rfl⟩
    · rename_i hno₂
      exfalso
      rcases hkey with h | h
      · refine hno₁ ⟨(r₁, r₂), ?_⟩
        rw [hsh r₁ D (by simp), hsh r₂ D (by simp)]
        exact h
      · refine hno₂ ⟨(r₁, r₂), ?_⟩
        rw [hsh r₁ W (by simp), hsh r₂ W (by simp)]
        exact h

/-- The readings agree with the child's model up to a constant per row: the readers coincide,
and each score reading is the child's score of its grants `g` plus a per-row constant. -/
structure ExactTransfer (V : Fin n → CakeValuation) (inp : EnclosedLevelInput n K k)
    (sc : Fin k → Fin k → ℝ) (lastIn : EnclosedLevelInput n K k)
    (g : Fin k → List CakeSlot) : Prop where
  reader : ∀ i, lastIn.reader i = inp.reader i
  score : ∃ cap : Fin k → ℝ, ∀ i l, (i, l) ∈ inp.G.edges →
    sc i l = cap i + lastIn.score V g i l

/-- Tolerances of consecutive levels. -/
lemma level_tolerances {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {j₀ : ℕ}
    (hinp : inp.Valid j₀ V) :
    u_cont_tol TK.T_trial K k (inp.j + 1) ≤ u_cont_tol TK.T_trial K k inp.j ∧
      u_cont_tol TK.T_trial K k inp.j ≤ a_tol TK.A_trial k inp.j / (k : ℝ) ∧
      a_tol TK.A_trial k (inp.j + 1) ≤ a_tol TK.A_trial k inp.j ∧
      gamma_margin K inp.j ≤ gamma_margin K (inp.j + 1) := by
  have hP := TK.precision_valid_large (K := K) (k := k) (j := inp.j) hinp.K_cutoff
    (by have := hinp.K_lt; omega) hinp.k_le (hinp.j₀_pos.trans hinp.j₀_le) hinp.j_le
  have hk : 1 ≤ k := le_trans (by norm_num) hinp.two_le_k
  have heps : 0 ≤ eps_g_tol TK.T_trial k := by
    unfold eps_g_tol tau_0_tol N_prec; positivity
  have ha0 : 0 ≤ a_tol TK.A_trial k inp.j := by unfold a_tol N_prec; positivity
  refine ⟨?_, ?_, ?_, ?_⟩
  · have := hP.depth.u_cont_step
    change u_cont_tol _ K k (inp.j + 1) + eps_g_tol TK.T_trial k = _ at this
    linarith
  · exact (hP.depth.u_cont_lt_tau_0.trans hP.depth.tau_0_lt_a_div_k).le
  · rw [hP.depth.a_tol_succ]; linarith
  · unfold gamma_margin
    have hd : (0 : ℝ) < ((H_levels K + 2 : ℕ) : ℝ) := by positivity
    have : (inp.j : ℝ) / ((H_levels K + 2 : ℕ) : ℝ) ≤ ((inp.j + 1 : ℕ) : ℝ) /
        ((H_levels K + 2 : ℕ) : ℝ) := div_le_div_of_nonneg_right (by push_cast; linarith) hd.le
    linarith

/-- A completion that the readings transfer exactly is verified. -/
theorem decide_completed_verified {C_w : ℝ} {V : Fin n → CakeValuation}
    {inp : EnclosedLevelInput n K k} (a : Fin 2) (len : ℕ)
    (W : CakeSlot) (fg : Fin k → List CakeSlot) (sc : Fin k → Fin k → ℝ)
    (rv : Fin k → CakeSlot → ℝ) (lastIn : EnclosedLevelInput n K k) (g : Fin k → List CakeSlot)
    (M : Fin k ≃ Fin k) (ctx : DecideCtx C_w V inp len W fg sc rv lastIn (.completed g M))
    (hex : ExactTransfer V inp sc lastIn g) (hG : lastIn.G = inp.G) :
    ∃ o, decideOutcome inp a len W fg sc rv (.completed g M) = .verified o := by
  classical
  obtain ⟨cap, hcap⟩ := hex.score
  have hsem := ctx.sem
  have hall : ∀ i l, (i, l) ∈ inp.G.edges → sc i l ≤ sc i (M i) := by
    intro i l hil
    have hM : (i, M i) ∈ inp.G.edges := hG ▸ hsem.2.1 i
    rw [hcap i l hil, hcap i (M i) hM]
    have := hsem.2.2 i l (hG ▸ hil)
    linarith
  dsimp only [decideOutcome]
  rw [ite_eq_left_of_eq_true _ _ (eq_true hall)]
  exact ⟨_, rfl⟩

/-- A continuation that the readings transfer exactly is verified, as a continuation when the
layout's stop pays for one, and as a graph division otherwise. -/
theorem decide_continued_verified {C_w : ℝ} {V : Fin n → CakeValuation}
    {inp : EnclosedLevelInput n K k} {j₀ : ℕ} (hinp : inp.Valid j₀ V) (a : Fin 2) (len : ℕ)
    (W : CakeSlot) (fg : Fin k → List CakeSlot) (sc : Fin k → Fin k → ℝ)
    (rv : Fin k → CakeSlot → ℝ) (lastIn : EnclosedLevelInput n K k) (g : Fin k → List CakeSlot)
    (T : CakeSlot) (G' : BipOpenGraph (Fin k) (Fin k)) (M' : Fin k ≃ Fin k)
    (newA : Fin k → Fin k → ℝ)
    (ctx : DecideCtx C_w V inp len W fg sc rv lastIn (.continued g T G' M' newA))
    (hex : ExactTransfer V inp sc lastIn g) (hG : lastIn.G = inp.G)
    (hstop : ChargeAvail inp len G' ∨ ¬ G'.IsElementary) :
    ∃ o, decideOutcome inp a len W fg sc rv (.continued g T G' M' newA) = .verified o := by
  classical
  obtain ⟨cap, hcap⟩ := hex.score
  obtain ⟨-, hposT, hsub, -, hM', hnewA, hshort, hlead, -⟩ := ctx.sem
  obtain ⟨hu, hua, -, hγ⟩ := level_tolerances hinp
  rw [ctx.level] at hshort hlead
  have hm : ∀ i X, lastIn.mval V i X = inp.mval V i X := fun i X => by
    simp [EnclosedLevelInput.mval, hex.reader i]
  have hrv : ∀ i, rv i T = lastIn.mval V i T.toSet := fun i => by
    rw [hm, ctx.read i T (by simp [heldPieces])]
  have hpos : ∀ i, 0 < rv i T := fun i => by rw [hrv]; exact hposT i
  have hG'G : G'.edges ⊆ inp.G.edges := hG ▸ hsub
  have hdiff : ∀ i l, (i, l) ∈ G'.edges →
      sc i l - sc i (M' i) ≤ u_cont_tol TK.T_trial K k (inp.j + 1) * rv i T := by
    intro i l hil
    rw [hcap i l (hG'G hil), hcap i (M' i) (hG'G (hM' i)), hrv]
    have h1 := BipOpenGraph.sub_le_rowShortfall newA M' hil
    rw [hnewA i l hil, hnewA i (M' i) (hM' i)] at h1
    linarith [hshort i]
  have hshortc : ∀ c : ℝ, u_cont_tol TK.T_trial K k (inp.j + 1) ≤ c →
      ∀ i l, (i, l) ∈ G'.edges → sc i l - sc i (M' i) ≤ c * rv i T := by
    intro c hc i l hil
    exact (hdiff i l hil).trans (mul_le_mul_of_nonneg_right hc (hpos i).le)
  have hleads : ∀ i b, (i, b) ∈ inp.G.edges → (i, b) ∉ G'.edges →
      gamma_margin K inp.j * rv i T ≤ sc i (M' i) - sc i b := by
    intro i b hb hb'
    rw [hcap i (M' i) (hG'G (hM' i)), hcap i b hb, hrv]
    have := hlead i b (hG ▸ hb) hb'
    have h2 : gamma_margin K inp.j * lastIn.mval V i T.toSet ≤
        gamma_margin K (inp.j + 1) * lastIn.mval V i T.toSet :=
      mul_le_mul_of_nonneg_right hγ (hposT i).le
    linarith
  dsimp only [decideOutcome]
  by_cases hch : ChargeAvail inp len G'
  · rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨hch, hpos, hshortc _ hu, hleads⟩)]
    exact ⟨_, rfl⟩
  · have hne : ¬ G'.IsElementary := hstop.resolve_left hch
    rw [ite_eq_right_of_eq_false _ _ (eq_false fun h => hch h.1),
      ite_eq_left_of_eq_true _ _ (eq_true ⟨hshortc _ (hu.trans hua), hleads⟩),
      ite_eq_left_of_eq_true _ _ (eq_true ⟨hne, hpos⟩)]
    exact ⟨_, rfl⟩

/-- An unspent account that the readings transfer exactly is verified as an account of the call,
of the same kind or as a graph division. -/
theorem decide_division_verified {C_w : ℝ} {V : Fin n → CakeValuation}
    {inp : EnclosedLevelInput n K k} {j₀ : ℕ} (hinp : inp.Valid j₀ V) (a : Fin 2) (len : ℕ)
    (W : CakeSlot) (fg : Fin k → List CakeSlot) (sc : Fin k → Fin k → ℝ)
    (rv : Fin k → CakeSlot → ℝ) (lastIn : EnclosedLevelInput n K k) (acct : EnclosedAccount k)
    (kind : EnclosedDivKind k)
    (ctx : DecideCtx C_w V inp len W fg sc rv lastIn (.earlyDivision acct kind))
    (hex : ExactTransfer V inp sc lastIn acct.grants) (hG : lastIn.G = inp.G) :
    ∃ o, decideOutcome inp a len W fg sc rv (.earlyDivision acct kind) = .verified o := by
  classical
  obtain ⟨cap, hcap⟩ := hex.score
  obtain ⟨hacct, hkind⟩ := ctx.sem
  obtain ⟨-, -, ha, hγ⟩ := level_tolerances hinp
  have hk : 1 ≤ k := le_trans (by norm_num) hinp.two_le_k
  have hm : ∀ i X, lastIn.mval V i X = inp.mval V i X := fun i X => by
    simp [EnclosedLevelInput.mval, hex.reader i]
  have hread : ∀ i, ∀ e ∈ acct.E, rv i e.slot = lastIn.mval V i e.slot.toSet := fun i e he => by
    rw [hm, ctx.read i e.slot (List.mem_cons_of_mem _ (by
      simp only [heldPieces]; exact List.mem_map_of_mem he))]
  have hGd : acct.G_div.edges ⊆ inp.G.edges := hG ▸ hacct.G_div_sub
  have hev : ∀ i, (acct.E.map fun e => TK.wslotResidual e * rv i e.slot).sum =
      acct.effVal V lastIn i := by
    intro i
    simp only [EnclosedAccount.effVal, TK.wslotEffVal]
    congr 1
    exact List.map_congr_left fun e he => by rw [hread i e he]; rfl
  have hrf : ∀ i l, (acct.E.map fun e => e.refund l * rv i e.slot).sum =
      TK.wslotRefundVal (V (lastIn.reader i)) acct.E l := by
    intro i l
    simp only [TK.wslotRefundVal]
    congr 1
    exact List.map_congr_left fun e he => by rw [hread i e he]; rfl
  have hsv : ∀ i, (acct.E.map fun e => rv i e.slot).sum =
      lastIn.mval V i (TK.wslotSet acct.E) := by
    intro i
    simp only [TK.wslotSet, EnclosedLevelInput.mval]
    rw [val_slotListSet_of_pw _ hacct.cover.rest_pw, List.map_map]
    congr 1
    exact List.map_congr_left fun e he => hread i e he
  have hsi : ∀ i, (acct.E.map fun e => TK.wslotResidual e * e.stat * rv i e.slot).sum =
      TK.wslotStatInt (V (lastIn.reader i)) acct.E := by
    intro i
    simp only [TK.wslotStatInt]
    congr 1
    exact List.map_congr_left fun e he => by rw [hread i e he]; rfl
  have hev_nn : ∀ i, 0 ≤ acct.effVal V lastIn i := by
    intro i
    simp only [EnclosedAccount.effVal, TK.wslotEffVal]
    refine List.sum_nonneg fun x hx => ?_
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
    exact mul_nonneg ((inv_N_prec_pow_pos k hk _).le.trans (hacct.residual_floor e he))
      ((V _).val_nonneg _)
  have hshort : ∀ i l, (i, l) ∈ acct.G_div.edges →
      (sc i l + (acct.E.map fun e => e.refund l * rv i e.slot).sum) -
        (sc i (acct.M_acct i) +
          (acct.E.map fun e => e.refund (acct.M_acct i) * rv i e.slot).sum) ≤
        a_tol TK.A_trial k inp.j / (k : ℝ) *
          (acct.E.map fun e => TK.wslotResidual e * rv i e.slot).sum := by
    intro i l hil
    rw [hcap i l (hGd hil), hcap i (acct.M_acct i) (hGd (hacct.matching i)), hrf, hrf, hev]
    have h1 := BipOpenGraph.sub_le_rowShortfall (acct.effScore V lastIn) acct.M_acct hil
    have h2 := hacct.shortfall i
    rw [ctx.level] at h2
    have h3 : a_tol TK.A_trial k (inp.j + 1) / (k : ℝ) * acct.effVal V lastIn i ≤
        a_tol TK.A_trial k inp.j / (k : ℝ) * acct.effVal V lastIn i :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right ha (by positivity)) (hev_nn i)
    simp only [EnclosedAccount.effScore, EnclosedLevelInput.score] at h1 ⊢
    linarith
  have hguard : ∀ i b, (i, b) ∈ inp.G.edges → (i, b) ∉ acct.G_div.edges →
      ∃ w, (i, w) ∈ acct.G_div.edges ∧
        gamma_margin K inp.j * (acct.E.map fun e => rv i e.slot).sum ≤ sc i w - sc i b := by
    intro i b hb hb'
    obtain ⟨w, hw, hlead⟩ := hacct.guarded i b (hG ▸ hb) hb'
    refine ⟨w, hw, ?_⟩
    rw [hcap i w (hGd hw), hcap i b hb, hsv]
    rw [ctx.level] at hlead
    have hs0 : 0 ≤ lastIn.mval V i (TK.wslotSet acct.E) := (V _).val_nonneg _
    have := mul_le_mul_of_nonneg_right hγ hs0
    linarith
  dsimp only [decideOutcome]
  rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨hshort, hguard⟩)]
  cases kind with
  | graph =>
      obtain ⟨hpos, hne⟩ := hkind
      rw [ite_eq_left_of_eq_true _ _ (eq_true fun i => by rw [hev]; exact hpos i),
        ite_eq_left_of_eq_true _ _ (eq_true hne)]
      exact ⟨_, rfl⟩
  | null =>
      obtain ⟨⟨i₀, hi₀⟩, ⟨i₁, hi₁⟩⟩ := hkind
      have hnp : ¬ ∀ i, 0 < (acct.E.map fun e => TK.wslotResidual e * rv i e.slot).sum := by
        intro h; have := h i₀; rw [hev, hi₀] at this; exact lt_irrefl _ this
      rw [ite_eq_right_of_eq_false _ _ (eq_false hnp),
        ite_eq_left_of_eq_true _ _ (eq_true ⟨⟨i₀, by rw [hev]; exact hi₀⟩, ⟨i₁, by rw [hev]; exact hi₁⟩⟩)]
      exact ⟨_, rfl⟩
  | measured i₁ i₂ =>
      obtain ⟨hpos, hgap⟩ := hkind
      rw [ite_eq_left_of_eq_true _ _ (eq_true fun i => by rw [hev]; exact hpos i)]
      by_cases hel : acct.G_div.IsElementary
      · rw [ite_eq_right_of_eq_false _ _ (eq_false (not_not.mpr hel))]
        have hex₂ : ∃ p : Fin k × Fin k, (N_prec k)⁻¹ ^ TK.c_gap_trial ≤
            |(acct.E.map fun e => TK.wslotResidual e * e.stat * rv p.1 e.slot).sum /
                (acct.E.map fun e => TK.wslotResidual e * rv p.1 e.slot).sum -
              (acct.E.map fun e => TK.wslotResidual e * e.stat * rv p.2 e.slot).sum /
                (acct.E.map fun e => TK.wslotResidual e * rv p.2 e.slot).sum| := by
          refine ⟨(i₁, i₂), ?_⟩
          dsimp only
          rw [hsi, hsi, hev, hev]
          exact hgap
        rw [dite_eq_left_of_eq_true (eq_true hex₂)]
        exact ⟨_, rfl⟩
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hel)]
        exact ⟨_, rfl⟩

end Cover

/-! ## Part 10: Coverage of the audit of one layout -/

section CoverTree

variable {n K k : ℕ} {C_w : ℝ} {V : Fin n → CakeValuation}

/-- A layout in which the call's readers see exactly what the child's model sees: no reader is
substituted, no old score was compressed, no entry was clipped, and the reserve is worth nothing
to the call's readers (as for equal stock, Section F.2). -/
structure ExactLayout (V : Fin n → CakeValuation) (inp : EnclosedLevelInput n K k)
    (st : DensePrelimState n K k) (ext : DenseAuditExtData n K k) (a : Fin 2) : Prop where
  same_reader : ∀ i, (st.layout a).child.reader i = inp.reader i
  no_bErr : ∀ i, st.bErr i = 0
  unclipped : ∀ i l, (i, l) ∈ inp.G.edges →
    listVal (V (inp.reader i)) (ext.debits a i l) <
      4 * inp.mval V i (st.layout a).child.W_slot.toSet
  reserve_null : ∀ i, inp.mval V i (TK.slotListSet (st.layout a).reserve) = 0

/-- The child's reader of row `i` is the call's reader of the class representative that the
child uses for `i`. -/
lemma reader_child_rep {j₀ : ℕ} {inp : EnclosedLevelInput n K k} {st : DensePrelimState n K k}
    (hst : st.Valid j₀ V inp) (a : Fin 2) (i : Fin k) :
    inp.reader ((st.layout a).child.clsRep ((st.layout a).child.cls i)) =
      (st.layout a).child.reader i := by
  unfold EnclosedLevelInput.reader
  rw [hst.child_reps a, (hst.child_frame a).1]

lemma first_step {j₀ : ℕ} {inp : EnclosedLevelInput n K k} {st : DensePrelimState n K k}
    {a : Fin 2} {s : ChildStep n K k}
    (hrec : LayoutRecord.Valid C_w j₀ V inp (st.layout a).child [s]) :
    s.input = (st.layout a).child := by
  obtain ⟨s', rest, h, hs'⟩ := hrec.head
  rw [List.cons.injEq] at h
  rw [h.1]; exact hs'

/-- **Coverage for a discrepancy.** If the layout's first child already found a discrepancy on
`W_a`, the audit verifies a measured division on the entrance account. -/
theorem auditLayout_verifies_discrepancy (hCw : 0 ≤ C_w) {inp : EnclosedLevelInput n K k}
    {j₀ : ℕ} (hinp : inp.Valid j₀ V) {st : DensePrelimState n K k} (hst : st.Valid j₀ V inp)
    {ext : DenseAuditExtData n K k} (hext : DenseAuditExtValid j₀ V inp st ext) (a : Fin 2)
    {s : ChildStep n K k} (hrec : LayoutRecord.Valid C_w j₀ V inp (st.layout a).child [s])
    {D : CakeSlot} {i₁ i₂ : Fin k} (hout : s.out = .discrepancy D i₁ i₂) :
    RWTree.Spec V (fun res => ∃ o, res = .verified o) (auditLayoutBudget inp st a [s])
      (auditLayout inp st ext a [s]) := by
  have hs0 := first_step hrec
  refine (auditLayout_trace hCw hinp hst hext a hrec).mono_post
    fun res ⟨last, hlast, rs, sc, rv, _, ctx, hres⟩ => ?_
  have hl : last = s := by simpa using hlast.symm
  subst hl
  rw [hres]
  rw [hout] at ctx ⊢
  set c := (st.layout a).child
  have hr : ∀ i, inp.reader (c.clsRep (c.cls i)) = last.input.reader i := fun i => by
    rw [hs0]; exact reader_child_rep hst a i
  refine decide_discrepancy_verified hinp a _ _ _ _ _ _ D i₁ i₂ ctx _ _ (hr i₁) (hr i₂) ?_
  rw [hs0]
  exact hext.slot_share a _

/-- Under an exact layout, the readings of a first step transfer the child's scores up to the
common cap of each row. -/
lemma exact_transfer_of_layout {j₀ : ℕ} {inp : EnclosedLevelInput n K k}
    {st : DensePrelimState n K k} {ext : DenseAuditExtData n K k}
    (hext : DenseAuditExtValid j₀ V inp st ext) {a : Fin 2} (hex : ExactLayout V inp st ext a)
    {s : ChildStep n K k} (hs0 : s.input = (st.layout a).child)
    {rs : Fin k → List CakeSlot} (hrs : SetCover (TK.slotListSet (st.layout a).reserve) rs [])
    {sc : Fin k → Fin k → ℝ} {fg : Fin k → List CakeSlot}
    (hfg : fg = fun l => (st.layout a).placed l ++ (listGrants [s] l ++ rs l))
    (hcov : ∀ l, (fg l).Pairwise fun S T => Disjoint S.toSet T.toSet)
    (hsc : ∀ i l, (i, l) ∈ inp.G.edges → sc i l = inp.score V fg i l) :
    ExactTransfer V inp sc s.input (outGrants s.out) := by
  refine ⟨fun i => by rw [hs0]; exact hex.same_reader i, ⟨ext.commonCap a, fun i l hil => ?_⟩⟩
  have hlg : listGrants [s] l = outGrants s.out l := by simp
  have hpw : ((st.layout a).placed l ++ (outGrants s.out l ++ rs l)).Pairwise
      fun S T => Disjoint S.toSet T.toSet := by
    have h := hcov l
    rw [hfg] at h
    dsimp only at h
    rw [hlg] at h
    exact h
  have hval := val_slotListSet_append (V (inp.reader i)) hpw
  have hpw2 := (List.pairwise_append.mp hpw).2.1
  have hgpw := (List.pairwise_append.mp hpw2).1
  -- The reserve shares are worth nothing.
  have hzero : ∀ S ∈ rs l, (V (inp.reader i)).val S.toSet = 0 := by
    intro S hS
    refine le_antisymm ?_ ((V _).val_nonneg _)
    have hsub : S.toSet ⊆ TK.slotListSet (st.layout a).reserve :=
      (subset_slotListSet hS).trans (hrs.grant_subset l)
    calc (V (inp.reader i)).val S.toSet
        ≤ (V (inp.reader i)).val (TK.slotListSet (st.layout a).reserve) := (V _).val_mono hsub
      _ = 0 := hex.reserve_null i
  have hsum : ((outGrants s.out l ++ rs l).map fun S => (V (inp.reader i)).val S.toSet).sum =
      (V (inp.reader i)).val (TK.slotListSet (outGrants s.out l)) := by
    rw [List.map_append, List.sum_append, val_slotListSet_of_pw _ hgpw]
    have : ((rs l).map fun S => (V (inp.reader i)).val S.toSet).sum = 0 :=
      List.sum_eq_zero fun x hx => by
        obtain ⟨S, hS, rfl⟩ := List.mem_map.mp hx
        exact hzero S hS
    rw [this, add_zero]
  -- The call's adjusted score is the common cap plus the child's entry.
  have hle := hext.parent_table_le a i l hil
  have hge := hext.parent_table_ge a i l hil (hex.unclipped i l hil)
  rw [hex.no_bErr i, sub_zero] at hge
  have hct := hext.child_table a i l hil
  rw [hex.same_reader i] at hct
  have hpl := hext.placedVal_eq a i l hil
  rw [hsc i l hil, hfg]
  simp only [EnclosedLevelInput.score, EnclosedLevelInput.mval] at hval ⊢
  rw [hlg, hval, hsum, hs0, hct]
  unfold EnclosedLevelInput.mval at hpl
  rw [hex.same_reader i]
  linarith

/-- **Coverage in the exact regime.** In an exact layout whose first child already stopped, the
audit verifies an outcome of the call, whatever the child returned. -/
theorem auditLayout_verifies_exact (hCw : 0 ≤ C_w) {inp : EnclosedLevelInput n K k}
    {j₀ : ℕ} (hinp : inp.Valid j₀ V) {st : DensePrelimState n K k} (hst : st.Valid j₀ V inp)
    {ext : DenseAuditExtData n K k} (hext : DenseAuditExtValid j₀ V inp st ext) (a : Fin 2)
    (hex : ExactLayout V inp st ext a)
    {s : ChildStep n K k} (hrec : LayoutRecord.Valid C_w j₀ V inp (st.layout a).child [s]) :
    RWTree.Spec V (fun res => ∃ o, res = .verified o) (auditLayoutBudget inp st a [s])
      (auditLayout inp st ext a [s]) := by
  have hs0 := first_step hrec
  have hstopped := hrec.stopped
  refine (auditLayout_trace hCw hinp hst hext a hrec).mono_post
    fun res ⟨last, hlast, rs, sc, rv, hrs, ctx, hres⟩ => ?_
  have hl : last = s := by simpa using hlast.symm
  subst hl
  rw [hres]
  have hG : last.input.G = inp.G := by rw [hs0]; exact (hst.child_frame a).2.2.2
  have htr := exact_transfer_of_layout hext hex hs0 hrs rfl ctx.cover.grants_pw ctx.score
  cases hout : last.out with
  | completed g M =>
      rw [hout] at ctx htr
      exact decide_completed_verified a _ _ _ _ _ _ g M ctx htr hG
  | continued g T G' M' newA =>
      rw [hout] at ctx htr
      have hstop : ChargeAvail inp [last].length G' ∨ ¬ G'.IsElementary := by
        have hret : last.retGraph = G' := by unfold ChildStep.retGraph; rw [hout]
        rcases hstopped with hlen | ⟨t, ht, hrea⟩
        · simp at hlen
        · have htl : t = last := by simpa using ht.symm
          subst htl
          rw [hret] at hrea
          rcases hrea with hnc | hne | hls | hcl
          · exact absurd (isContinued_iff.mpr ⟨g, T, G', M', newA, hout⟩) hnc
          · exact Or.inr hne
          · exact Or.inl (Or.inr (Or.inl hls))
          · exact Or.inl (Or.inr (Or.inr hcl))
      exact decide_continued_verified hinp a _ _ _ _ _ _ g T G' M' newA ctx htr hG hstop
  | earlyDivision acct kind =>
      rw [hout] at ctx htr
      exact decide_division_verified hinp a _ _ _ _ _ _ acct kind ctx htr hG
  | discrepancy D i₁ i₂ =>
      rw [hout] at ctx
      set c := (st.layout a).child
      have hr : ∀ i, inp.reader (c.clsRep (c.cls i)) = last.input.reader i := fun i => by
        rw [hs0]; exact reader_child_rep hst a i
      refine decide_discrepancy_verified hinp a _ _ _ _ _ _ D i₁ i₂ ctx _ _ (hr i₁) (hr i₂) ?_
      rw [hs0]
      exact hext.slot_share a _

end CoverTree

/-! ## Part 11: Coverage for a list of continuations

Section F.1 explains why the final matching still witnesses an early deletion: a comparison
retired with lead `γ σ_i(T)` on the then-tail `T` loses at most `σ_i(T) - σ_i(E)` to all later
grants. We follow this argument along a list of continuations in the child's model, and conclude
that in an exact layout the audit verifies a list of any length.
-/

section ChainCover

variable {n K k : ℕ} {C_w : ℝ} {V : Fin n → CakeValuation}

/-- The child's final score of title `l` in row `i` after all grants of `steps`, on the table `A`
of the first step. -/
noncomputable def chainScore (V : Fin n → CakeValuation) (rd : Fin k → Fin n)
    (A : Fin k → Fin k → ℝ) (steps : List (ChildStep n K k)) (i l : Fin k) : ℝ :=
  A i l + listVal (V (rd i)) (listGrants steps l)

lemma listVal_append (v : CakeValuation) (L₁ L₂ : List CakeSlot) :
    listVal v (L₁ ++ L₂) = listVal v L₁ + listVal v L₂ := by
  simp [listVal]

lemma listVal_nonneg (v : CakeValuation) (L : List CakeSlot) : 0 ≤ listVal v L :=
  List.sum_nonneg fun x hx => by
    obtain ⟨S, -, rfl⟩ := List.mem_map.mp hx
    exact v.val_nonneg _

/-- A step's score of its grants is its table plus the value of the grants. -/
lemma score_eq_listVal {inp : EnclosedLevelInput n K k} {g : Fin k → List CakeSlot}
    (hpw : ∀ l, (g l).Pairwise fun S T => Disjoint S.toSet T.toSet) (i l : Fin k) :
    inp.score V g i l = inp.A_mod i l + listVal (V (inp.reader i)) (g l) := by
  simp only [EnclosedLevelInput.score, EnclosedLevelInput.mval, listVal]
  rw [val_slotListSet_of_pw _ (hpw l)]

/-- The grants that follow a step, together with the final tail, fit inside the step's tail. -/
lemma later_grants_le {s : ChildStep n K k} {rest : List (ChildStep n K k)}
    (hch : FeedsChain (s :: rest)) (hsem : ∀ t ∈ s :: rest, t.out.Sem C_w V t.input)
    {g : Fin k → List CakeSlot} {T : CakeSlot} {G' : BipOpenGraph (Fin k) (Fin k)}
    {M' : Fin k ≃ Fin k} {newA : Fin k → Fin k → ℝ}
    (hlast : ((s :: rest).getLast (List.cons_ne_nil _ _)).out = .continued g T G' M' newA)
    (v : CakeValuation) (b : Fin k) :
    listVal v (listGrants (s :: rest) b) + v.val T.toSet ≤ v.val s.input.W_slot.toSet := by
  have hc := chain_cover s rest hch hsem
  rw [hlast] at hc
  have hc' : SetCover s.input.W_slot.toSet (listGrants (s :: rest)) [T] := by
    simpa [outRest] using hc
  have hsub : TK.slotListSet (listGrants (s :: rest) b) ∪ T.toSet ⊆ s.input.W_slot.toSet :=
    Set.union_subset (hc'.grant_subset b) (by simpa using hc'.rest_subset)
  have hdisj : Disjoint (TK.slotListSet (listGrants (s :: rest) b)) T.toSet := by
    simpa using hc'.grants_rest_disj b
  have hval := v.val_union_disjoint hdisj T.measurableSet
  rw [listVal, ← val_slotListSet_of_pw v (hc'.grants_pw b), ← hval]
  exact v.val_mono hsub

/-- **Witnesses along a list of continuations.** In the child's model, with readers `rd`, every
comparison of the first step's graph that the list closed trails the final matching by
`(γ - u) σ_i(T)`, and the final graph has row shortfall `u σ_i(T)`, where `γ` and `u` are the
margin and the continuation tolerance of the child's level. -/
theorem chain_continuation_scores (rd : Fin k → Fin n) {γ u : ℝ} (hγ : 1 ≤ γ) (hu : 0 ≤ u) :
    ∀ (s : ChildStep n K k) (rest : List (ChildStep n K k)),
    FeedsChain (s :: rest) → (∀ t ∈ s :: rest, t.out.Sem C_w V t.input) →
    (∀ t ∈ s :: rest, ∀ i, t.input.reader i = rd i) →
    (∀ t ∈ s :: rest, gamma_margin K t.input.j = γ ∧ u_cont_tol TK.T_trial K k t.input.j = u) →
    ∀ g T G' M' newA,
      ((s :: rest).getLast (List.cons_ne_nil _ _)).out = .continued g T G' M' newA →
      (∀ i l, (i, l) ∈ G'.edges →
        chainScore V rd s.input.A_mod (s :: rest) i l -
            chainScore V rd s.input.A_mod (s :: rest) i (M' i) ≤
          u * (V (rd i)).val T.toSet) ∧
      (∀ i b, (i, b) ∈ s.input.G.edges → (i, b) ∉ G'.edges →
        (γ - u) * (V (rd i)).val T.toSet ≤
          chainScore V rd s.input.A_mod (s :: rest) i (M' i) -
            chainScore V rd s.input.A_mod (s :: rest) i b)
  | s, [], _, hsem, hrd, hlev, g, T, G', M', newA, hlast => by
      simp only [List.getLast_singleton] at hlast
      have hs := hsem s (List.mem_singleton_self s)
      rw [hlast] at hs
      obtain ⟨hcov, -, -, -, hM', hnewA, hshort, hlead, -⟩ := hs
      have hpw := (SetCover.ofSlotCover hcov).grants_pw
      obtain ⟨hγs, hus⟩ := hlev s (List.mem_singleton_self s)
      have hF : ∀ i l, chainScore V rd s.input.A_mod [s] i l = s.input.score V g i l := by
        intro i l
        rw [score_eq_listVal hpw, hrd s (List.mem_singleton_self s)]
        simp [chainScore, hlast, outGrants]
      have hT : ∀ i, s.input.mval V i T.toSet = (V (rd i)).val T.toSet := fun i => by
        simp [EnclosedLevelInput.mval, hrd s (List.mem_singleton_self s)]
      refine ⟨fun i l hil => ?_, fun i b hb hb' => ?_⟩
      · rw [hF, hF, ← hnewA i l hil, ← hnewA i (M' i) (hM' i), ← hT, ← hus]
        exact (BipOpenGraph.sub_le_rowShortfall newA M' hil).trans (hshort i)
      · rw [hF, hF, ← hT]
        have h1 := hlead i b hb hb'
        rw [hγs] at h1
        have h2 : 0 ≤ u * s.input.mval V i T.toSet :=
          mul_nonneg hu ((V _).val_nonneg _)
        nlinarith
  | s, s' :: rest, hch, hsem, hrd, hlev, g, T, G', M', newA, hlast => by
      obtain ⟨g₀, T₀, G₀, M₀, A₀, hout, hj, -, -, -, -, hW, hG, -, hA⟩ := feeds_cont hch.1
      rw [List.getLast_cons (List.cons_ne_nil _ _)] at hlast
      have hsem' : ∀ t ∈ s' :: rest, t.out.Sem C_w V t.input :=
        fun t ht => hsem t (List.mem_cons_of_mem s ht)
      obtain ⟨ihS, ihL⟩ := chain_continuation_scores rd hγ hu s' rest hch.2 hsem'
        (fun t ht => hrd t (List.mem_cons_of_mem s ht))
        (fun t ht => hlev t (List.mem_cons_of_mem s ht)) g T G' M' newA hlast
      have hs := hsem s List.mem_cons_self
      rw [hout] at hs
      obtain ⟨hcov₀, -, -, -, hM₀, hnewA₀, -, hlead₀, -⟩ := hs
      have hpw₀ := (SetCover.ofSlotCover hcov₀).grants_pw
      obtain ⟨hγs, -⟩ := hlev s List.mem_cons_self
      have hrds := hrd s List.mem_cons_self
      -- On the next step's graph the two final scores agree.
      have hagree : ∀ i l, (i, l) ∈ G₀.edges →
          chainScore V rd s.input.A_mod (s :: s' :: rest) i l =
            chainScore V rd s'.input.A_mod (s' :: rest) i l := by
        intro i l hil
        simp only [chainScore]
        rw [hA, hnewA₀ i l hil, score_eq_listVal hpw₀, hrds, listGrants_cons, hout,
          listVal_append]
        simp only [outGrants]
        ring
      -- The final graph lies in the next step's graph.
      have hG'G₀ : G'.edges ⊆ G₀.edges := by
        have h1 := (chain_graphs s' rest hch.2 hsem').2
        have h2 := retGraph_sub (hsem s' (by simp))
        have hret : ((s' :: rest).getLast (List.cons_ne_nil _ _)).retGraph = G' := by
          unfold ChildStep.retGraph; rw [hlast]
        rw [hret] at h1
        rw [← hG]
        exact h1.trans h2
      have hM'G₀ : ∀ i, (i, M' i) ∈ G₀.edges := by
        intro i
        have hl := hsem _ (List.mem_cons_of_mem s (List.getLast_mem (List.cons_ne_nil s' rest)))
        rw [hlast] at hl
        exact hG'G₀ (hl.2.2.2.2.1 i)
      refine ⟨fun i l hil => ?_, fun i b hb hb' => ?_⟩
      · rw [hagree i l (hG'G₀ hil), hagree i (M' i) (hM'G₀ i)]
        exact ihS i l hil
      · by_cases hb₀ : (i, b) ∈ G₀.edges
        · rw [hagree i b hb₀, hagree i (M' i) (hM'G₀ i)]
          exact ihL i b (hG ▸ hb₀) hb'
        · -- `b` was closed by the first step, with witness `w = M₀ i`.
          set w := M₀ i
          have hw : (i, w) ∈ G₀.edges := hM₀ i
          set F := chainScore V rd s.input.A_mod (s :: s' :: rest)
          set μ := V (rd i)
          have hlead := hlead₀ i b hb hb₀
          rw [hγs] at hlead
          have hFx : ∀ x, F i x = s.input.score V g₀ i x +
              listVal μ (listGrants (s' :: rest) x) := by
            intro x
            simp only [F, chainScore, μ]
            rw [score_eq_listVal hpw₀, hrds, listGrants_cons, hout, listVal_append]
            simp only [outGrants]
            ring
          have hT₀ : s.input.mval V i T₀.toSet = μ.val T₀.toSet := by
            simp [EnclosedLevelInput.mval, hrds, μ]
          have hlater := later_grants_le hch.2 hsem' hlast μ b
          rw [hW] at hlater
          have hTT : μ.val T.toSet ≤ μ.val T₀.toSet := by
            have := listVal_nonneg μ (listGrants (s' :: rest) b); linarith
          have hTnn : 0 ≤ μ.val T.toSet := μ.val_nonneg _
          have hwb : γ * μ.val T.toSet ≤ F i w - F i b := by
            rw [hFx w, hFx b]
            rw [hT₀] at hlead
            have hwn := listVal_nonneg μ (listGrants (s' :: rest) w)
            have h1 : (γ - 1) * μ.val T.toSet ≤ (γ - 1) * μ.val T₀.toSet :=
              mul_le_mul_of_nonneg_left hTT (by linarith)
            linarith
          by_cases hwG' : (i, w) ∈ G'.edges
          · have h1 := ihS i w hwG'
            rw [← hagree i w hw, ← hagree i (M' i) (hM'G₀ i)] at h1
            have : (γ - u) * μ.val T.toSet = γ * μ.val T.toSet - u * μ.val T.toSet := by ring
            simp only [μ] at *
            linarith
          · have h1 := ihL i w (hG ▸ hw) hwG'
            rw [← hagree i w hw, ← hagree i (M' i) (hM'G₀ i)] at h1
            have hγT : 0 ≤ γ * μ.val T.toSet := mul_nonneg (by linarith) hTnn
            simp only [μ] at *
            linarith

end ChainCover

section ChainCoverTree

variable {n K k : ℕ} {C_w : ℝ} {V : Fin n → CakeValuation}

/-- In an exact layout, the score readings are the child's final scores plus the common cap. -/
lemma exact_scores {j₀ : ℕ} {inp : EnclosedLevelInput n K k} {st : DensePrelimState n K k}
    {ext : DenseAuditExtData n K k} (hext : DenseAuditExtValid j₀ V inp st ext) {a : Fin 2}
    (hex : ExactLayout V inp st ext a) {steps : List (ChildStep n K k)}
    {rs : Fin k → List CakeSlot} (hrs : SetCover (TK.slotListSet (st.layout a).reserve) rs [])
    {sc : Fin k → Fin k → ℝ} {fg : Fin k → List CakeSlot}
    (hfg : fg = fun l => (st.layout a).placed l ++ (listGrants steps l ++ rs l))
    (hcov : ∀ l, (fg l).Pairwise fun S T => Disjoint S.toSet T.toSet)
    (hsc : ∀ i l, (i, l) ∈ inp.G.edges → sc i l = inp.score V fg i l) :
    ∀ i l, (i, l) ∈ inp.G.edges →
      sc i l = ext.commonCap a i +
        chainScore V inp.reader (st.layout a).child.A_mod steps i l := by
  intro i l hil
  have hpw : ((st.layout a).placed l ++ (listGrants steps l ++ rs l)).Pairwise
      fun S T => Disjoint S.toSet T.toSet := by
    have h := hcov l
    rw [hfg] at h
    exact h
  have hval := val_slotListSet_append (V (inp.reader i)) hpw
  have hzero : listVal (V (inp.reader i)) (rs l) = 0 := by
    refine List.sum_eq_zero fun x hx => ?_
    obtain ⟨S, hS, rfl⟩ := List.mem_map.mp hx
    refine le_antisymm ?_ ((V _).val_nonneg _)
    have hsub : S.toSet ⊆ TK.slotListSet (st.layout a).reserve :=
      (subset_slotListSet hS).trans (hrs.grant_subset l)
    calc (V (inp.reader i)).val S.toSet
        ≤ (V (inp.reader i)).val (TK.slotListSet (st.layout a).reserve) := (V _).val_mono hsub
      _ = 0 := hex.reserve_null i
  have hle := hext.parent_table_le a i l hil
  have hge := hext.parent_table_ge a i l hil (hex.unclipped i l hil)
  rw [hex.no_bErr i, sub_zero] at hge
  have hct := hext.child_table a i l hil
  rw [hex.same_reader i] at hct
  have hpl := hext.placedVal_eq a i l hil
  unfold EnclosedLevelInput.mval at hpl
  rw [hsc i l hil, hfg]
  simp only [EnclosedLevelInput.score, EnclosedLevelInput.mval, chainScore]
  rw [hval]
  have e : ((listGrants steps l ++ rs l).map fun S => (V (inp.reader i)).val S.toSet).sum =
      listVal (V (inp.reader i)) (listGrants steps l) + listVal (V (inp.reader i)) (rs l) :=
    listVal_append _ _ _
  rw [e, hzero, hct]
  linarith

/-- A continuation whose readings meet the child's level tolerances is verified. -/
theorem decide_continued_verified_of {inp : EnclosedLevelInput n K k} {j₀ : ℕ}
    (hinp : inp.Valid j₀ V) (hdense : inp.j ≤ GlobalComplexity.levelsH K) (a : Fin 2)
    (len : ℕ) (W : CakeSlot) (fg : Fin k → List CakeSlot) (sc : Fin k → Fin k → ℝ)
    (rv : Fin k → CakeSlot → ℝ) (g : Fin k → List CakeSlot)
    (T : CakeSlot) (G' : BipOpenGraph (Fin k) (Fin k)) (M' : Fin k ≃ Fin k)
    (newA : Fin k → Fin k → ℝ)
    (hpos : ∀ i, 0 < rv i T)
    (hS : ∀ i l, (i, l) ∈ G'.edges →
      sc i l - sc i (M' i) ≤ u_cont_tol TK.T_trial K k (inp.j + 1) * rv i T)
    (hL : ∀ i b, (i, b) ∈ inp.G.edges → (i, b) ∉ G'.edges →
      (gamma_margin K (inp.j + 1) - u_cont_tol TK.T_trial K k (inp.j + 1)) * rv i T ≤
        sc i (M' i) - sc i b)
    (hstop : ChargeAvail inp len G' ∨ ¬ G'.IsElementary) :
    ∃ o, decideOutcome inp a len W fg sc rv (.continued g T G' M' newA) = .verified o := by
  classical
  obtain ⟨hu, hua, -, -⟩ := level_tolerances hinp
  have hP := TK.precision_valid_large (K := K) (k := k) (j := inp.j) hinp.K_cutoff
    (by have := hinp.K_lt; omega) hinp.k_le (hinp.j₀_pos.trans hinp.j₀_le) hinp.j_le
  have hP' := TK.precision_valid_large (K := K) (k := k) (j := inp.j + 1) hinp.K_cutoff
    (by have := hinp.K_lt; omega) hinp.k_le (by omega) (by
      have : GlobalComplexity.levelsH K = H_levels K := rfl
      omega)
  have heps : 0 ≤ eps_g_tol TK.T_trial k := by
    unfold eps_g_tol tau_0_tol N_prec; positivity
  have hua' : u_cont_tol TK.T_trial K k (inp.j + 1) ≤ a_tol TK.A_trial k (inp.j + 1) / (k : ℝ) :=
    (hP'.depth.u_cont_lt_tau_0.trans hP'.depth.tau_0_lt_a_div_k).le
  have hγstep := hP.depth.gamma_step
  change gamma_margin K inp.j ≤ gamma_margin K (inp.j + 1) - a_tol TK.A_trial k (inp.j + 1) /
    (k : ℝ) - eps_g_tol TK.T_trial k at hγstep
  have hγ : gamma_margin K inp.j ≤
      gamma_margin K (inp.j + 1) - u_cont_tol TK.T_trial K k (inp.j + 1) := by linarith
  have hshortc : ∀ c : ℝ, u_cont_tol TK.T_trial K k (inp.j + 1) ≤ c →
      ∀ i l, (i, l) ∈ G'.edges → sc i l - sc i (M' i) ≤ c * rv i T := by
    intro c hc i l hil
    exact (hS i l hil).trans (mul_le_mul_of_nonneg_right hc (hpos i).le)
  have hleads : ∀ i b, (i, b) ∈ inp.G.edges → (i, b) ∉ G'.edges →
      gamma_margin K inp.j * rv i T ≤ sc i (M' i) - sc i b := fun i b hb hb' =>
    (mul_le_mul_of_nonneg_right hγ (hpos i).le).trans (hL i b hb hb')
  dsimp only [decideOutcome]
  by_cases hch : ChargeAvail inp len G'
  · rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨hch, hpos, hshortc _ hu, hleads⟩)]
    exact ⟨_, rfl⟩
  · have hne : ¬ G'.IsElementary := hstop.resolve_left hch
    rw [ite_eq_right_of_eq_false _ _ (eq_false fun h => hch h.1),
      ite_eq_left_of_eq_true _ _ (eq_true ⟨hshortc _ (hu.trans hua), hleads⟩),
      ite_eq_left_of_eq_true _ _ (eq_true ⟨hne, hpos⟩)]
    exact ⟨_, rfl⟩

/-- **Coverage for a list of continuations (Appendix G.3).** In an exact layout whose list of
children ended in a continuation, of any length, the audit verifies a continuation of the call,
or a graph division when the final graph is not elementary and the stop pays for no
continuation. -/
theorem auditLayout_verifies_exact_continuation (hCw : 0 ≤ C_w)
    {inp : EnclosedLevelInput n K k} {j₀ : ℕ} (hinp : inp.Valid j₀ V)
    (hdense : inp.j ≤ GlobalComplexity.levelsH K) {st : DensePrelimState n K k}
    (hst : st.Valid j₀ V inp) {ext : DenseAuditExtData n K k}
    (hext : DenseAuditExtValid j₀ V inp st ext) (a : Fin 2) (hex : ExactLayout V inp st ext a)
    {steps : List (ChildStep n K k)}
    (hrec : LayoutRecord.Valid C_w j₀ V inp (st.layout a).child steps)
    (hcont : ∀ last ∈ steps.getLast?, last.IsContinued) :
    RWTree.Spec V (fun res => ∃ o, res = .verified o) (auditLayoutBudget inp st a steps)
      (auditLayout inp st ext a steps) := by
  obtain ⟨s, rest, hsteps, hs0⟩ := hrec.head
  have hstopped := hrec.stopped
  subst hsteps
  have hFeeds : FeedsChain (s :: rest) := feedsChain_of_indexed _ hrec.chained
  have hsems : ∀ t ∈ s :: rest, t.out.Sem C_w V t.input := fun t ht => (hrec.valid t ht).2.2
  refine (auditLayout_trace hCw hinp hst hext a hrec).mono_post
    fun res ⟨last, hlast, rs, sc, rv, hrs, ctx, hres⟩ => ?_
  have hgl : (s :: rest).getLast? = some ((s :: rest).getLast (List.cons_ne_nil _ _)) :=
    List.getLast?_eq_some_getLast (List.cons_ne_nil _ _)
  have hl : last = (s :: rest).getLast (List.cons_ne_nil _ _) := by
    rw [hgl] at hlast; exact (Option.some_inj.mp hlast).symm
  have hlastMem : last ∈ s :: rest := by rw [hl]; exact List.getLast_mem _
  obtain ⟨g, T, G', M', newA, hout⟩ := isContinued_iff.mp (hcont last hlast)
  rw [hres, hout]
  rw [hout] at ctx
  -- The child's readers are the call's readers, and every child is at level `j + 1`.
  have hframe := chain_frame s rest hFeeds
  have hrd : ∀ t ∈ s :: rest, ∀ i, t.input.reader i = inp.reader i := fun t ht i => by
    rw [(hframe t ht).2.2.2.2 i, hs0]; exact hex.same_reader i
  have hlev : ∀ t ∈ s :: rest, gamma_margin K t.input.j = gamma_margin K (inp.j + 1) ∧
      u_cont_tol TK.T_trial K k t.input.j = u_cont_tol TK.T_trial K k (inp.j + 1) :=
    fun t ht => by rw [(hframe t ht).1, hs0, hst.child_j a]; exact ⟨rfl, rfl⟩
  have hγ1 : 1 ≤ gamma_margin K (inp.j + 1) := by
    unfold gamma_margin; have : (0 : ℝ) ≤ _ := div_nonneg (Nat.cast_nonneg (inp.j + 1))
      (Nat.cast_nonneg (H_levels K + 2)); linarith
  have hu0 : 0 ≤ u_cont_tol TK.T_trial K k (inp.j + 1) := by
    unfold u_cont_tol eps_g_tol tau_0_tol N_prec; positivity
  have hlast' : ((s :: rest).getLast (List.cons_ne_nil _ _)).out = .continued g T G' M' newA := by
    rw [← hl]; exact hout
  obtain ⟨hS, hL⟩ := chain_continuation_scores inp.reader hγ1 hu0 s rest hFeeds hsems hrd hlev
    g T G' M' newA hlast'
  rw [hs0] at hS hL
  have hGc : (st.layout a).child.G = inp.G := (hst.child_frame a).2.2.2
  rw [hGc] at hL
  have hsc := exact_scores hext hex hrs rfl ctx.cover.grants_pw ctx.score
  have hsemL := hsems last hlastMem
  rw [hout] at hsemL
  obtain ⟨-, hposT, hsub, -⟩ := hsemL
  have hG'sub : G'.edges ⊆ inp.G.edges := hsub.trans ctx.graph_sub
  have hrv : ∀ i, rv i T = (V (inp.reader i)).val T.toSet := fun i => by
    rw [ctx.read i T (by simp [heldPieces])]; rfl
  have hstop : ChargeAvail inp (s :: rest).length G' ∨ ¬ G'.IsElementary := by
    have hret : last.retGraph = G' := by unfold ChildStep.retGraph; rw [hout]
    rcases hstopped with hlen | ⟨t, ht, hrea⟩
    · exact Or.inl (Or.inl hlen)
    · have htl : t = last := by rw [hgl] at ht; rw [hl]; exact (Option.some_inj.mp ht).symm
      subst htl
      rw [hret] at hrea
      rcases hrea with hnc | hne | hls | hcl
      · exact absurd (isContinued_iff.mpr ⟨g, T, G', M', newA, hout⟩) hnc
      · exact Or.inr hne
      · exact Or.inl (Or.inr (Or.inl hls))
      · exact Or.inl (Or.inr (Or.inr hcl))
  refine decide_continued_verified_of hinp hdense a _ _ _ _ _ g T G' M' newA
    (fun i => ?_) (fun i l hil => ?_) (fun i b hb hb' => ?_) hstop
  · rw [hrv]
    have := hposT i
    simpa [EnclosedLevelInput.mval, hrd last hlastMem i] using this
  · rw [hsc i l (hG'sub hil), hsc i (M' i) (hG'sub (ctx.sem.2.2.2.2.1 i)), hrv]
    have := hS i l hil
    linarith
  · rw [hsc i (M' i) (hG'sub (ctx.sem.2.2.2.2.1 i)), hsc i b hb, hrv]
    have := hL i b hb hb'
    linarith

end ChainCoverTree

end LeanCubic.UpperBound.OracleDenseAuditG3
