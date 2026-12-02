import Cake.Cubic.MarketChart
import Cake.Cubic.MarketPreparation
import Cake.Cubic.MarketSelection

/-! A bounded deterministic Robertson–Webb dialogue for one market
epoch. The program uses recorded prices, chooses a tight owner, makes the
ordinary halving cut, records the children, and recomputes the numerical
clearing. -/

namespace Cake.Cubic.Market
open Cake.NearCubic Cake.NearCubic.Physical
open scoped BigOperators

noncomputable section

variable {k : ℕ} [NeZero k] {a : ℝ}

private theorem table_ext_raw {I P : Type*} [Fintype P] {M N : Table I P}
    (h : M.raw = N.raw) : M = N := by
  cases M
  cases N
  cases h
  rfl

private theorem transport_scale {I P : Type*} [Fintype I] [Nonempty I] [Fintype P]
    {M N : Table I P} (h : M = N) (E : M.Clearing a) :
    (h ▸ E : N.Clearing a).scale = E.scale := by
  subst N
  rfl

theorem checked_imp {ι X : Type*} {v : ι → Valuation} {p q : X → Prop} {n : ℕ}
    {d : Dialogue ι X} (proof : Dialogue.Checked v p n d) (implies : ∀ x, p x → q x) :
    Dialogue.Checked v q n d := by
  induction proof with
  | ret hp => exact .ret (implies _ hp)
  | ask _ ih => exact .ask ih

theorem checked_and {ι X : Type*} {v : ι → Valuation} {p q : X → Prop} {n : ℕ}
    {d : Dialogue ι X} (left : Dialogue.Checked v p n d) (right : Dialogue.Checked v q n d) :
    Dialogue.Checked v (fun x => p x ∧ q x) n d := by
  induction left with
  | ret hp =>
    cases right with
    | ret hq => exact .ret ⟨hp, hq⟩
  | ask _ ih =>
    cases right with
    | ask hq => exact .ask (fun r hr => ih r hr (hq r hr))

structure RecordedMarket (k : ℕ) [NeZero k] (a : ℝ) where
  Cell : Type
  finiteCells : Fintype Cell
  decidableCells : DecidableEq Cell
  chart : @ChartTable k Cell finiteCells
  clearing : chart.numeric.Clearing a

attribute [instance] RecordedMarket.finiteCells RecordedMarket.decidableCells

namespace RecordedMarket

def ofChart {P : Type} [Fintype P] [DecidableEq P] (M : ChartTable k P) (ha : 0 < a) :
    RecordedMarket k a :=
  ⟨P, inferInstance, inferInstance, M, M.numeric.selectedClearing ha.le⟩

def price (s : RecordedMarket k a) : s.Cell → ℝ := s.chart.numeric.price s.clearing.scale

def energy (s : RecordedMarket k a) : ℝ := s.chart.numeric.potential a s.clearing.scale

def Capped (s : RecordedMarket k a) : Prop := ∀ p, s.price p ≤ 4 * a

def Basic (s : RecordedMarket k a) : Prop :=
  positiveShared (fun p => charge a (s.price p)) s.clearing.fraction ≤ k - 1

theorem ofChart_basic {P : Type} [Fintype P] [DecidableEq P] (M : ChartTable k P) (ha : 0 < a) :
    (ofChart M ha).Basic := by
  change positiveShared (fun p => charge a (M.numeric.price (M.numeric.selectedClearing ha.le).scale p))
    (M.numeric.selectedClearing ha.le).fraction ≤ k - 1
  simpa only [Fintype.card_fin] using M.numeric.selectedClearing_shared ha.le

def sound (s : RecordedMarket k a) (v : Fin k → Valuation) : Prop :=
  ∀ p, Sound v (s.chart.cells p)

def content {A : Type} [AddCommMonoid A] (s : RecordedMarket k a) (w : Content A) : A :=
  ∑ p, w.cells (s.chart.cells p)

def oversized (s : RecordedMarket k a) : Option s.Cell :=
  (Finset.univ : Finset s.Cell).toList.find? (fun p => decide (4 * a < s.price p))

theorem oversized_spec {s : RecordedMarket k a} {p : s.Cell} (h : s.oversized = some p) :
    4 * a < s.price p := by
  have hp := List.find?_some h
  exact of_decide_eq_true hp

theorem capped_of_oversized_none {s : RecordedMarket k a} (h : s.oversized = none) : s.Capped := by
  intro p
  have hp := List.find?_eq_none.mp h p (by simp)
  exact le_of_not_gt (fun hbad => by simp [hbad] at hp)

def tightOwner (s : RecordedMarket k a) (p : s.Cell) : Fin k :=
  ((Finset.univ : Finset (Fin k)).toList.find?
    (fun i => decide (s.clearing.scale i * s.chart.numeric.raw i p = s.price p))).getD 0

theorem tightOwner_spec (s : RecordedMarket k a) (p : s.Cell) :
    s.clearing.scale (s.tightOwner p) * s.chart.numeric.raw (s.tightOwner p) p = s.price p := by
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' (s := (Finset.univ : Finset (Fin k)))
    Finset.univ_nonempty (fun i => s.clearing.scale i * s.chart.numeric.raw i p)
  have hi' : s.clearing.scale i * s.chart.numeric.raw i p = s.price p := hi.symm
  unfold tightOwner
  generalize h : (Finset.univ : Finset (Fin k)).toList.find?
    (fun i => decide (s.clearing.scale i * s.chart.numeric.raw i p = s.price p)) = found
  cases found with
  | none =>
    have hbad := List.find?_eq_none.mp h i (by simp)
    exact False.elim (by simp [hi'] at hbad)
  | some j =>
    change s.clearing.scale j * s.chart.numeric.raw j p = s.price p
    have htest := @List.find?_some (Fin k)
      (fun i => decide (s.clearing.scale i * s.chart.numeric.raw i p = s.price p))
      j (Finset.univ : Finset (Fin k)).toList h
    exact of_decide_eq_true htest

def queryHalve (s : RecordedMarket k a) (ha : 0 < a) (p : s.Cell) (owner : Fin k) :
    Dialogue (Fin k) (Option (RecordedMarket k a)) := by
  classical
  exact (s.chart.halves p owner).bind fun out =>
    if ledger : s.chart.HalvingLedger p owner out then
      .ret (some (ofChart (s.chart.refineWithLedger ledger) ha))
    else .ret none

theorem queryHalve_checked (s : RecordedMarket k a) (ha : 0 < a) (p : s.Cell) (owner : Fin k)
    (v : Fin k → Valuation) (ledger : s.sound v) :
    Dialogue.Checked v
      (fun result => ∃ (out : List (Physical.Cell k) × List (Physical.Cell k))
        (actual : spec v owner (total owner (s.chart.cells p) / 2) (s.chart.cells p) out),
        result = some (ofChart (s.chart.refine actual) ha)) (k + 1) (s.queryHalve ha p owner) := by
  unfold queryHalve
  simpa only [Nat.add_zero] using (s.chart.halves_checked v p owner (ledger p)).bind _ (n := 0)
      (fun out actual => by
        rw [dif_pos (s.chart.halvingLedger_of_spec actual)]
        exact .ret ⟨out, actual, rfl⟩)

theorem refine_table_eq (s : RecordedMarket k a) (ha : 0 < a)
    {p : s.Cell} {owner : Fin k} {v : Fin k → Valuation} {out}
    (actual : spec v owner (total owner (s.chart.cells p) / 2) (s.chart.cells p) out) :
    (ofChart (s.chart.refine actual) ha).chart.numeric =
      s.chart.numeric.split p (s.chart.leftRaw out) (s.chart.leftRaw_nonneg actual)
        (s.chart.leftRaw_le actual) := by
  apply table_ext_raw
  funext i q
  exact s.chart.refine_numeric actual i q

theorem refine_energy_gain (s : RecordedMarket k a) (ha : 0 < a) (hbudget : a ≤ budget (Fin k))
    (p : s.Cell) (owner : Fin k) (htight : s.clearing.scale owner * s.chart.numeric.raw owner p = s.price p)
    (hprice : 4 * a < s.price p) {v : Fin k → Valuation} {out}
    (actual : spec v owner (total owner (s.chart.cells p) / 2) (s.chart.cells p) out) :
    s.energy + a / 16 ≤ (ofChart (s.chart.refine actual) ha).energy := by
  let next := ofChart (s.chart.refine actual) ha
  let child := s.chart.numeric.split p (s.chart.leftRaw out) (s.chart.leftRaw_nonneg actual)
    (s.chart.leftRaw_le actual)
  have heq : next.chart.numeric = child := s.refine_table_eq ha actual
  let EC : child.Clearing a := heq ▸ next.clearing
  have hscale : EC.scale = next.clearing.scale := transport_scale heq next.clearing
  have hgain := s.chart.numeric.split_clearing_gain p (s.chart.leftRaw out)
    (s.chart.leftRaw_nonneg actual) (s.chart.leftRaw_le actual) ha hbudget s.clearing EC owner
    htight (s.chart.leftRaw_owner actual) hprice
  calc
    s.energy + a / 16 ≤ child.potential a EC.scale := by
      unfold energy
      linarith only [hgain]
    _ = next.energy := by
      unfold energy
      rw [hscale, ← heq]
      rfl

/-- At most `fuel` ordinary halving steps. The checked theorem below
excludes the failure branch on every legal query transcript. -/
def runEpoch (ha : 0 < a) : ℕ → RecordedMarket k a → Dialogue (Fin k) (RecordedMarket k a)
  | 0, s => .ret s
  | fuel + 1, s =>
    match s.oversized with
    | none => .ret s
    | some p => (s.queryHalve ha p (s.tightOwner p)).bind fun
      | none => .ret s
      | some t => runEpoch ha fuel t

def KeepsFixedPrices (s t : RecordedMarket k a) (fuel : ℕ) : Prop :=
  ∀ (scale : Fin k → ℝ) (cap : ℝ), (∀ i, 0 ≤ scale i) → 0 ≤ cap →
  (∀ p, s.chart.numeric.price scale p ≤ cap) →
  (∀ p, t.chart.numeric.price scale p ≤ cap) ∧
    (∑ p, t.chart.numeric.price scale p) ≤
      (∑ p, s.chart.numeric.price scale p) + (fuel : ℝ) * cap

theorem keepsFixedPrices_refl (s : RecordedMarket k a) (fuel : ℕ) : KeepsFixedPrices s s fuel := by
  intro scale cap _ hcap hc
  exact ⟨hc, le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg fuel) hcap)⟩

structure EpochPost (v : Fin k → Valuation) (s : RecordedMarket k a) (fuel : ℕ)
    (result : RecordedMarket k a) : Prop where
  sound : result.sound v
  conserve : ∀ (A : Type) [AddCommMonoid A] (w : Content A), result.content w = s.content w
  fixedPrices : KeepsFixedPrices s result fuel
  cellCount : Fintype.card result.Cell ≤ Fintype.card s.Cell + fuel
  energy_mono : s.energy ≤ result.energy
  capped_or_exhausted :
    result.Capped ∨ s.energy + (fuel : ℝ) * (a / 16) ≤ result.energy

/-- Every legal transcript is sound, conserves the bank, and either
reaches the cap or has paid the full fuel's worth of potential gain. -/
theorem runEpoch_checked (ha : 0 < a) (hbudget : a ≤ budget (Fin k))
    (v : Fin k → Valuation) (fuel : ℕ) (s : RecordedMarket k a) (ledger : s.sound v) :
    Dialogue.Checked v (EpochPost v s fuel) (fuel * (k + 1)) (runEpoch ha fuel s) := by
  induction fuel generalizing s with
  | zero =>
    exact .ret ⟨ledger, fun _ _ _ => rfl, keepsFixedPrices_refl s 0, by simp, le_rfl, Or.inr (by simp)⟩
  | succ fuel ih =>
    rw [runEpoch]
    cases hcut : s.oversized with
    | none =>
      exact .ret ⟨ledger, fun _ _ _ => rfl, keepsFixedPrices_refl s _, Nat.le_add_right _ _,
        le_rfl, Or.inl (capped_of_oversized_none hcut)⟩
    | some p =>
      let h := s.tightOwner p
      have howner : s.clearing.scale h * s.chart.numeric.raw h p = s.price p := tightOwner_spec s p
      have hqp := s.queryHalve_checked ha p h v ledger
      rw [Nat.succ_mul, Nat.add_comm (fuel * (k + 1)) (k + 1)]
      change Dialogue.Checked v (EpochPost v s (fuel + 1)) ((k + 1) + fuel * (k + 1))
        ((s.queryHalve ha p h).bind fun
          | none => Dialogue.ret s
          | some t => runEpoch ha fuel t)
      apply hqp.bind
      rintro result ⟨out, actual, rfl⟩
      let t := ofChart (s.chart.refine actual) ha
      have tSound : t.sound v := s.chart.refine_sound actual ledger
      have tConserve (A : Type) [AddCommMonoid A] (w : Content A) : t.content w = s.content w :=
        s.chart.refine_content actual w
      have tGain := s.refine_energy_gain ha hbudget p h howner (oversized_spec hcut) actual
      change s.energy + a / 16 ≤ t.energy at tGain
      have tMono : s.energy ≤ t.energy := by linarith only [tGain, ha]
      have tTable := s.refine_table_eq ha actual
      have tCount : Fintype.card t.Cell = Fintype.card s.Cell + 1 :=
        Fintype.card_option
      have continuation := ih t tSound
      have verified := continuation.bind Dialogue.ret (n := 0) (p' := EpochPost v s (fuel + 1)) (by
        intro z q
        apply Dialogue.Checked.ret
        refine ⟨q.sound, fun A _ w => (q.conserve A w).trans (tConserve A w), ?_, ?_,
          tMono.trans q.energy_mono, ?_⟩
        · intro scale cap hscale hcap hbefore
          have hs := s.chart.numeric.split_fixed_scale_cap p (s.chart.leftRaw out)
            (s.chart.leftRaw_nonneg actual) (s.chart.leftRaw_le actual) scale hscale hbefore
          have ht : t.chart.numeric =
              s.chart.numeric.split p (s.chart.leftRaw out) (s.chart.leftRaw_nonneg actual)
                (s.chart.leftRaw_le actual) := tTable
          rw [← ht] at hs
          have hz := q.fixedPrices scale cap hscale hcap hs.1
          refine ⟨hz.1, ?_⟩
          calc
            (∑ p, z.chart.numeric.price scale p) ≤ (∑ p, t.chart.numeric.price scale p) +
                (fuel : ℝ) * cap := hz.2
            _ ≤ ((∑ p, s.chart.numeric.price scale p) + cap) + (fuel : ℝ) * cap :=
              add_le_add_left hs.2 _
            _ = _ := by push_cast; ring
        · have hz := q.cellCount
          omega
        · rcases q.capped_or_exhausted with capped | gain
          · exact Or.inl capped
          · apply Or.inr
            push_cast
            linarith only [tGain, gain])
      have hbind (d : Dialogue (Fin k) (RecordedMarket k a)) : d.bind Dialogue.ret = d := by
        induction d with
        | ret => rfl
        | ask _ _ ih => simp [Dialogue.bind, funext ih]
      simpa only [Nat.add_zero, hbind] using verified

theorem runEpoch_basic_checked (ha : 0 < a) (v : Fin k → Valuation) (fuel : ℕ)
    (s : RecordedMarket k a) (ledger : s.sound v) (basic : s.Basic) :
    Dialogue.Checked v Basic (fuel * (k + 1)) (runEpoch ha fuel s) := by
  induction fuel generalizing s with
  | zero => exact .ret basic
  | succ fuel ih =>
    rw [runEpoch]
    cases s.oversized with
    | none => exact .ret basic
    | some p =>
      let h := s.tightOwner p
      rw [Nat.succ_mul, Nat.add_comm (fuel * (k + 1)) (k + 1)]
      change Dialogue.Checked v Basic ((k + 1) + fuel * (k + 1))
        ((s.queryHalve ha p h).bind fun
          | none => Dialogue.ret s
          | some t => runEpoch ha fuel t)
      apply (s.queryHalve_checked ha p h v ledger).bind
      rintro result ⟨out, actual, rfl⟩
      exact ih _ (s.chart.refine_sound actual ledger) (ofChart_basic _ ha)

structure CappedPost {b : ℝ} (v : Fin k → Valuation) (s : RecordedMarket k b) (fuel : ℕ)
    (result : RecordedMarket k a) : Prop where
  capped : result.Capped
  sound : result.sound v
  conserve : ∀ (A : Type) [AddCommMonoid A] (w : Content A), result.content w = s.content w
  cellCount : Fintype.card result.Cell ≤ Fintype.card s.Cell + fuel

/-- A large enough finite fuel gives a genuinely capped, priced-chart
result, charging at most `fuel * (k+1)` ordinary queries. -/
theorem firstEpoch_checked_full (ha : 0 < a) (hbudget : a ≤ budget (Fin k))
    (v : Fin k → Valuation) (fuel : ℕ) (s : RecordedMarket k a) (ledger : s.sound v)
    (enough : 16 * (2 + Real.log (k : ℝ)) / a < (fuel : ℝ)) :
    Dialogue.Checked v (CappedPost v s fuel) (fuel * (k + 1)) (runEpoch ha fuel s) := by
  apply checked_imp (runEpoch_checked ha hbudget v fuel s ledger)
  intro t h
  refine ⟨?_, h.sound, h.conserve, h.cellCount⟩
  rcases h.capped_or_exhausted with capped | gain
  · exact capped
  · have h0 := s.clearing.potential_nonneg ha
    have htop := t.clearing.potential_upper_bound t.chart.numeric ha
    rw [Fintype.card_fin] at htop
    have henough := (div_lt_iff₀ ha).mp enough
    unfold energy at gain
    linarith only [h0, htop, henough, gain]

theorem firstEpoch_checked (ha : 0 < a) (hbudget : a ≤ budget (Fin k))
    (v : Fin k → Valuation) (fuel : ℕ) (s : RecordedMarket k a) (ledger : s.sound v)
    (enough : 16 * (2 + Real.log (k : ℝ)) / a < (fuel : ℝ)) :
    Dialogue.Checked v
      (fun t => t.Capped ∧ t.sound v ∧ ∀ (A : Type) [AddCommMonoid A]
         (w : Content A), t.content w = s.content w)
      (fuel * (k + 1)) (runEpoch ha fuel s) :=
  checked_imp (firstEpoch_checked_full ha hbudget v fuel s ledger enough)
    (fun _ h => ⟨h.capped, h.sound, h.conserve⟩)

end RecordedMarket
end
end Cake.Cubic.Market
