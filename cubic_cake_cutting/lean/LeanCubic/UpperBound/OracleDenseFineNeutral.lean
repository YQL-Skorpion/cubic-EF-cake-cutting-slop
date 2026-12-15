import LeanCubic.UpperBound.OracleDenseFinePrelim

/-!
# The neutral-site packets of a dense level (Section F.4)

At a dense level, fine stock whose pairs have neutral backs pays for its thresholds with pieces of
the reserve. We want the two bits of a threshold comparison to be two actual holdings at the
front, namely the face `P_s` alone or the other face `Q_s` together with a packet `I_s ⊆ C_0` that
every reader values at `y_s c_i` up to `κ c_i`. This module chooses the sites of the pairs, cuts
and tests the packets, and proves what the audit and the calibrated exit of Section F.5 need of
them. The regime covers an enclosed call (`j₀ < j`), where the private depot is a neutral back of
every pair, and a root entrance where at least a quarter of the pairs have a neutral back.

## The protocol

`runDenseFineNeutral` is the preliminary stage of `OracleDenseFinePrelim` with a new site rule,
followed by the packet stage.

1. *The sites* (Parts 3 to 5). Every class has read both faces of every pair before the bases are
   cut. We orient pair `s` by its witness, so that the score
   `z_s(i) = (v_i(P_s) - v_i(Q_s)) / c_i` is `0` for the reference buyer and at least `q` for the
   witness (`zR_ref`, `q_le_zR_wit`). A title is a neutral back of `s` if every open reader values
   the two faces within `e_back c_i`, with `e_back = x^9` (Section G.4). We choose a threshold
   `y_s ∈ [q/8, q/4]` at distance at least `α = q / (30 (k+1))` from every score
   (`exists_threshold_window`), and the fronts of Lemma C.1 for the threshold bits. `P_s` sits at
   its front and `Q_s` at its back (`neutralSites`, `site_P`, `site_Q`).
2. *The stage* (Part 4). `runFineNeutralPrelim` is `runDenseFinePrelim` with this rule. Its
   guarantees hold for every rule, and every ready hand-off records the sites that the rule chose
   from its own readings (`runFineNeutralPrelim_spec`, `FineSiteFact`).
3. *The packets* (Parts 6 to 8). In the neutral regime the reference buyer cuts the packets
   `I_s` of value `y_s c_ref` from `C_0`, followed by the remainder, and every row reads every
   packet (`runPackets`). If a row misvalues a packet by more than `κ c_i`, any demand above the
   anchor's room is a free discrepancy with the reference buyer (`pkPick_sem`). If every demand
   fits, the stage keeps the whole reserve and records the failed test (`PkFail.Valid`).
   Otherwise the packets pass (`Packets.Valid`).

## What the module proves

* `runDenseFineNeutral_spec`: for `C_w ≥ C_w_fine_prelim` the stage asks at most
  `(31/64) levelWorkBudget C_w K j` queries. Every verified outcome satisfies `AuditPost`, and a
  ready hand-off is valid, records its sites, and carries passed packets or a failed packet test
  in the neutral regime (`NeutralOutcome.Valid`).
* *The placement* (Part 5). Every reader of a back has bit `0`, since its score is at most
  `e_back < q/8 ≤ y_s` (`backR_bit`). We hand Lemma C.1 a fallback title other than the back, so
  every front differs from its back (`frontR_ne_backR`). In an enclosed call the depot is the back
  of every pair, so the neutral regime holds for fine stock whose calibration passed and whose
  reserves are positive (`enclosed_backR`, `enclosed_regime`). A front is public whenever some
  title splits its pair (`frontR_public`, Part 12).
* *Posting* (Parts 9 and 10). The front posts the larger of `v_i(P_s)` and `v_i(Q_s) + v_i(I_s)`,
  and the back the smaller face value. The matched holder takes `P_s` exactly when her bit is `1`
  (`pk_choice`) and realizes her posted value exactly (`pk_realized`). Every rival receives at most
  her posted value (`pk_rival_le`), and a rival with the other bit loses at least
  `(α - κ) c_i` (`pk_rival_loss`). The physical back exceeds its posted minimum by at most
  `e_back c_i` (`pk_back_excess`). The front debit `k q c_i - ∑_{s at l} v_i(I_s)` is
  nonnegative (`pkDebit_nonneg`), and the remainder keeps at least `c_i / 2` (`rem_ge_half`).
* *The failed test and the exits* (Part 11). A failed packet has demand above `κ b_i`
  (`pkFail_dem_gt`), so an exit that assumes it below `2 t_F b_i` is never reached
  (`pkFail_not_small`). The exits that Section F.5 runs on a small held tail are callbacks
  (`NeutralExits`), and we want each of them to return outcomes with `AuditPost` within
  `(5/64)` of the budget (`NeutralExits.Valid`). The fixed calibrated exit of
  `OracleDenseFinePrelim` meets this (`fixedExits_valid`), and `exitOf_spec` dispatches every
  outcome of the stage to its exit.

## Choices that differ from the prompt

* *The constants.* We take `α = q / (30 (k+1))` and `κ = α / 10` as in Section F.4, and
  `e_back = x^9 = N^{-747}` from the table of Section G.4.
* *The fronts.* `chooseFronts` falls back to an arbitrary title when no title splits a pair, so its
  front need not have readers with both bits and may equal the back. We use
  `chooseFrontsWithFallback` with a fallback other than the back, which separates every front from
  its back, and we prove publicity only for fronts that split (`frontR_public`).
* *The depot as back.* `appESites` treats a private depot as a common back, but at a root entrance
  a private depot may belong to a class other than the reference buyer's. We test neutrality
  directly, and the depot is the back of a pair whenever it is a neutral back of that pair.
* *The faces.* `P_s` sits at the front and `Q_s` at the back, as in the paper. The holder of the
  front takes the larger of `P_s` and `Q_s ⊔ I_s`, so the debit on the working slot covers only
  the packets, at most `k q c_i` per row.
* *The packets are cut after the stage.* They come from the reserve `C_0`, which no layout spends,
  so the bases of the stage are unchanged.
* *`SmallECallbacks`* does not exist in the project. `NeutralExits` with `NeutralExits.Valid` is the
  interface we export instead.

## What the module does not build

* *The exit with packets.* Installing `P_s` or `Q_s ⊔ I_s` at each front, posting the packet
  maxima and front debits into the children's tables and debit marks on `W_a`, and proving that
  the exit pays (`Placement.Pays`) are not done. Parts 9 and 10 prove the arithmetic this exit
  needs. The fixed exits are sound but do not use the packets.
* *The funded failed packet.* When a failed packet's demand fits the anchor, Section F.4 separates
  the row from the reference buyer by the indicator of `I_s` on the saved account. Like the funded
  calibration demand of `OracleDenseFinePrelim`, this needs facts of Section F.5 that no module
  provides yet.
* *Charging.* The deletions at public fronts are not turned into leaf events here.
-/


namespace LeanCubic.UpperBound.OracleDenseFineNeutral

open LeanCubic.UpperBound
open LeanCubic.UpperBound.TrialToolkit
open LeanCubic.UpperBound.OracleDenseTypes
open LeanCubic.UpperBound.OracleDensePrelimV2
open LeanCubic.UpperBound.OracleDenseFinePrelim
open Set MeasureTheory
open scoped BigOperators

/-! ## Part 1: The thresholds of a neutral placement

We want a threshold `y_s ∈ [q/8, q/4]` that every score misses by at least
`α = q / (30 (k + 1))`, so that a wrong bit costs a definite amount. The `k` scores block at most
`k` of the `k + 1` equally spaced candidates `q/8 + j q/(8k)`, because two candidates are farther
apart than `2α` (`exists_threshold_window`). -/

section Window

variable {k : ℕ}

/-- The separation `α = q / (30 (k + 1))` of the thresholds from the scores (Section F.4). -/
noncomputable def αN (q : ℝ) (k : ℕ) : ℝ := q / (30 * ((k : ℝ) + 1))

/-- The packet tolerance `κ = α / 10` (Section F.4). -/
noncomputable def κN (q : ℝ) (k : ℕ) : ℝ := αN q k / 10

lemma αN_nonneg {q : ℝ} (hq : 0 ≤ q) : 0 ≤ αN q k := by unfold αN; positivity

lemma αN_pos {q : ℝ} (hq : 0 < q) : 0 < αN q k := by unfold αN; positivity

lemma κN_lt_αN {q : ℝ} (hq : 0 < q) : κN q k < αN q k := by
  unfold κN; have := αN_pos (k := k) hq; linarith

lemma κN_pos {q : ℝ} (hq : 0 < q) : 0 < κN q k := by
  unfold κN; have := αN_pos (k := k) hq; linarith

/-- `α ≤ q / 30`. -/
lemma αN_le {q : ℝ} (hq : 0 ≤ q) : αN q k ≤ q / 30 := by
  unfold αN
  have hk : (1 : ℝ) ≤ (k : ℝ) + 1 := by have := (Nat.cast_nonneg k : (0 : ℝ) ≤ k); linarith
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  nlinarith

/-- The candidate thresholds `q/8 + j q/(8k)`, `j = 0, …, k`. -/
noncomputable def candY (q : ℝ) (k : ℕ) (j : Fin (k + 1)) : ℝ := q / 8 + (j : ℝ) * (q / (8 * k))

lemma candY_mem (hk : 1 ≤ k) {q : ℝ} (hq : 0 ≤ q) (j : Fin (k + 1)) :
    q / 8 ≤ candY q k j ∧ candY q k j ≤ q / 4 := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hj : (j : ℝ) ≤ k := by exact_mod_cast Nat.le_of_lt_succ j.isLt
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg _
  unfold candY
  have hstep : 0 ≤ q / (8 * k) := by positivity
  refine ⟨by nlinarith, ?_⟩
  have : (j : ℝ) * (q / (8 * k)) ≤ k * (q / (8 * k)) := mul_le_mul_of_nonneg_right hj hstep
  have e : (k : ℝ) * (q / (8 * k)) = q / 8 := by field_simp
  linarith

/-- Two different candidates are at least `2α` apart. -/
lemma candY_sep (hk : 1 ≤ k) {q : ℝ} (hq : 0 ≤ q) {j₁ j₂ : Fin (k + 1)} (hne : j₁ ≠ j₂) :
    2 * αN q k ≤ |candY q k j₁ - candY q k j₂| := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hd : 1 ≤ |(j₁ : ℝ) - (j₂ : ℝ)| := by
    have hv : (j₁ : ℕ) ≠ (j₂ : ℕ) := fun h => hne (Fin.ext h)
    rcases Nat.lt_or_gt_of_ne hv with h | h
    · have : (j₁ : ℝ) + 1 ≤ (j₂ : ℝ) := by exact_mod_cast h
      rw [abs_sub_comm, abs_of_nonneg (by linarith)]; linarith
    · have : (j₂ : ℝ) + 1 ≤ (j₁ : ℝ) := by exact_mod_cast h
      rw [abs_of_nonneg (by linarith)]; linarith
  have e : candY q k j₁ - candY q k j₂ = ((j₁ : ℝ) - (j₂ : ℝ)) * (q / (8 * k)) := by
    unfold candY; ring
  rw [e, abs_mul, abs_of_nonneg (by positivity : 0 ≤ q / (8 * k))]
  have hstep : 2 * αN q k ≤ q / (8 * k) := by
    unfold αN
    rw [show 2 * (q / (30 * ((k : ℝ) + 1))) = (2 * q) / (30 * ((k : ℝ) + 1)) by ring,
      div_le_div_iff₀ (by positivity) (by positivity)]
    have : (0 : ℝ) ≤ q * k := by positivity
    nlinarith
  have hs0 : 0 ≤ q / (8 * k) := by positivity
  nlinarith

/-- **A threshold in `[q/8, q/4]` that misses every score by `α`** (Section F.4). -/
theorem exists_threshold_window (hk : 1 ≤ k) {q : ℝ} (hq : 0 ≤ q) (z : Fin k → ℝ) :
    ∃ y, q / 8 ≤ y ∧ y ≤ q / 4 ∧ ∀ i, αN q k ≤ |z i - y| := by
  classical
  let blk : Finset (Fin (k + 1)) :=
    Finset.univ.biUnion fun i => Finset.univ.filter fun j => |z i - candY q k j| < αN q k
  have hone : ∀ i, (Finset.univ.filter fun j : Fin (k + 1) =>
      |z i - candY q k j| < αN q k).card ≤ 1 := by
    intro i
    refine Finset.card_le_one.mpr fun j₁ h₁ j₂ h₂ => ?_
    by_contra hne
    have h1 := (Finset.mem_filter.mp h₁).2
    have h2 := (Finset.mem_filter.mp h₂).2
    have h3 := candY_sep hk hq hne
    have h4 : |candY q k j₁ - candY q k j₂| ≤ |z i - candY q k j₁| + |z i - candY q k j₂| := by
      have := abs_sub_le (candY q k j₁) (z i) (candY q k j₂)
      rw [abs_sub_comm (candY q k j₁) (z i)] at this
      exact this
    linarith
  have hcard : blk.card ≤ k := by
    calc blk.card ≤ ∑ i : Fin k, (Finset.univ.filter fun j : Fin (k + 1) =>
          |z i - candY q k j| < αN q k).card := Finset.card_biUnion_le
      _ ≤ ∑ _i : Fin k, 1 := Finset.sum_le_sum fun i _ => hone i
      _ = k := by simp
  have hex : ∃ j, j ∉ blk := by
    by_contra hall
    push Not at hall
    have : (Finset.univ : Finset (Fin (k + 1))) ⊆ blk := fun j _ => hall j
    have := Finset.card_le_card this
    rw [Finset.card_univ, Fintype.card_fin] at this
    omega
  obtain ⟨j, hj⟩ := hex
  refine ⟨candY q k j, (candY_mem hk hq j).1, (candY_mem hk hq j).2, fun i => ?_⟩
  by_contra hlt
  push Not at hlt
  exact hj (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, hlt⟩⟩)

/-- The threshold lemma in a form that always has a witness. -/
lemma exists_threshold_window' (q : ℝ) (z : Fin k → ℝ) :
    ∃ y, 1 ≤ k → 0 ≤ q → q / 8 ≤ y ∧ y ≤ q / 4 ∧ ∀ i, αN q k ≤ |z i - y| := by
  by_cases h : 1 ≤ k ∧ 0 ≤ q
  · obtain ⟨y, hy⟩ := exists_threshold_window h.1 h.2 z
    exact ⟨y, fun _ _ => hy⟩
  · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩

/-- **The threshold of pair `s`** for the scores `z s`. -/
noncomputable def yN {m : ℕ} (q : ℝ) (z : Fin m → Fin k → ℝ) (s : Fin m) : ℝ :=
  Classical.choose (exists_threshold_window' q (z s))

lemma yN_spec {m : ℕ} (hk : 1 ≤ k) {q : ℝ} (hq : 0 ≤ q) (z : Fin m → Fin k → ℝ) (s : Fin m) :
    q / 8 ≤ yN q z s ∧ yN q z s ≤ q / 4 ∧ ∀ i, αN q k ≤ |z s i - yN q z s| :=
  Classical.choose_spec (exists_threshold_window' q (z s)) hk hq

end Window

/-! ## Part 2: Oriented pairs and their scores

Each fine pair is a left and a right face of reference value `F`. We orient it by its witnessing
row: `P_s` is the face that the witness values more, and `Q_s` the other one. The score of row `i`
is `z_s(i) = (v_i(P_s) - v_i(Q_s)) / c_i`, in units of the row's reserve `c_i = v_i(C_0)`. The
reference row has score `0`, and the witness has score at least `q`. -/

section Oriented

variable {k m : ℕ}

/-- `P_s` is the left face when the witness reads the left face at least as high. -/
noncomputable def oriL (fg : Fin k → Fin m → ℝ × ℝ) (w : Fin m → Fin k) (s : Fin m) : Bool :=
  decide ((fg (w s) s).2 ≤ (fg (w s) s).1)

/-- Row `i`'s oriented difference `v_i(P_s) - v_i(Q_s)`. -/
noncomputable def dO (fg : Fin k → Fin m → ℝ × ℝ) (w : Fin m → Fin k) (s : Fin m) (i : Fin k) :
    ℝ :=
  if oriL fg w s then (fg i s).1 - (fg i s).2 else (fg i s).2 - (fg i s).1

/-- Row `i`'s score `z_s(i) = (v_i(P_s) - v_i(Q_s)) / c_i`. -/
noncomputable def zO (fg : Fin k → Fin m → ℝ × ℝ) (w : Fin m → Fin k) (c : Fin k → ℝ)
    (s : Fin m) (i : Fin k) : ℝ :=
  dO fg w s i / c i

lemma abs_dO (fg : Fin k → Fin m → ℝ × ℝ) (w : Fin m → Fin k) (s : Fin m) (i : Fin k) :
    |dO fg w s i| = |(fg i s).1 - (fg i s).2| := by
  unfold dO
  split_ifs
  · rfl
  · rw [abs_sub_comm]

/-- The witness's oriented difference is the absolute difference of its readings. -/
lemma dO_wit (fg : Fin k → Fin m → ℝ × ℝ) (w : Fin m → Fin k) (s : Fin m) :
    dO fg w s (w s) = |(fg (w s) s).1 - (fg (w s) s).2| := by
  unfold dO oriL
  by_cases h : (fg (w s) s).2 ≤ (fg (w s) s).1
  · simp only [h, decide_true, ite_true]
    rw [abs_of_nonneg (by linarith)]
  · simp only [h, decide_false, Bool.false_eq_true, ite_false]
    rw [abs_of_neg (by linarith)]
    ring

/-- A row that reads both faces alike has score `0`. -/
lemma zO_eq_zero (fg : Fin k → Fin m → ℝ × ℝ) (w : Fin m → Fin k) (c : Fin k → ℝ) {s : Fin m}
    {i : Fin k} (h : (fg i s).1 = (fg i s).2) : zO fg w c s i = 0 := by
  unfold zO dO
  rw [h]
  split_ifs <;> simp

/-- **The witness has score at least `q`.** -/
lemma q_le_zO_wit (fg : Fin k → Fin m → ℝ × ℝ) (w : Fin m → Fin k) (c : Fin k → ℝ) (s : Fin m)
    {q : ℝ} (hc : 0 < c (w s)) (h : q * c (w s) ≤ |(fg (w s) s).1 - (fg (w s) s).2|) :
    q ≤ zO fg w c s (w s) := by
  unfold zO
  rw [dO_wit, le_div_iff₀ hc]
  exact h

/-- **A neutral reader has a small score**: if `|v_i(P_s) - v_i(Q_s)| ≤ e c_i`, then
`|z_s(i)| ≤ e` (also when `c_i = 0`, for `e ≥ 0`). -/
lemma abs_zO_le (fg : Fin k → Fin m → ℝ × ℝ) (w : Fin m → Fin k) (c : Fin k → ℝ) {s : Fin m}
    {i : Fin k} {e : ℝ} (he : 0 ≤ e) (hc : 0 ≤ c i) (h : |dO fg w s i| ≤ e * c i) :
    |zO fg w c s i| ≤ e := by
  unfold zO
  rcases hc.eq_or_lt with h0 | hpos
  · rw [← h0, div_zero, abs_zero]; exact he
  · rw [abs_div, abs_of_pos hpos, div_le_iff₀ hpos]; exact h

/-- Scores depend only on the readings. -/
lemma zO_congr (fg : Fin k → Fin m → ℝ × ℝ) (w : Fin m → Fin k) (c : Fin k → ℝ) {s : Fin m}
    {i i' : Fin k} (hfg : fg i s = fg i' s) (hc : c i = c i') : zO fg w c s i = zO fg w c s i' := by
  unfold zO dO
  rw [hfg, hc]

end Oriented

/-! ## Part 3: The sites of the neutral regime

The stage reads both faces of every pair in every incoming class before it cuts the bases. From
these readings we choose the sites of the pairs (`neutralSites`).

* A title `l` is a **neutral back** of pair `s` if every open reader `i` of `l` values the two faces
  within `e_back c_i` of each other, `e_back = x^9 = N^{-747}` (Sections E.2 and G.4).
* The back of a neutral pair is the incoming depot when the depot is a neutral back, and otherwise
  some neutral back (`backN`).
* The thresholds `y_s ∈ [q/8, q/4]` miss every score by `α` (`yS`), and the fronts are those of
  Lemma C.1 for the threshold bits of the neutral pairs (`frontN`). We hand Lemma C.1 a fallback
  title different from the back, so that every front differs from its back (`frontN_ne_backN`).
* `P_s` sits at its front and `Q_s` at its back. A pair without a neutral back stays at the depot.

We use these sites in the **neutral regime** (`NeutralRegime`): fine stock whose calibration did
not fail, every reserve positive, and at least a quarter of the pairs with a neutral back.
Otherwise we keep the sites of Appendix E (`appESitesG`, a copy of `appESites` for any stock
parameters). -/

section Sites

open OracleDenseC2Prelim

variable {n K k : ℕ}

/-- The neutral-back tolerance `e_back = x^9 = N^{-747}` (Section G.4). -/
noncomputable def eBack (k : ℕ) : ℝ := yp k 747

variable (inp : EnclosedLevelInput n K k) {P : StockParams (Fin k) (Fin k)}

/-- Row `i`'s reserve `c_i = b_i σ_i(W)`, from the stage's readings. -/
noncomputable def cRow (S : PreparedStock P) (sv : Fin k → ℝ) (i : Fin k) : ℝ := S.bVal i * sv i

/-- The oriented differences `v_i(P_s) - v_i(Q_s)` of the stock's pairs. -/
noncomputable def dN (S : PreparedStock P) (fg : Fin k → Fin S.numForeground → ℝ × ℝ) :
    Fin S.numForeground → Fin k → ℝ :=
  dO fg S.fgWitness

/-- The scores `z_s(i)` of the stock's pairs. -/
noncomputable def zN (S : PreparedStock P) (sv : Fin k → ℝ)
    (fg : Fin k → Fin S.numForeground → ℝ × ℝ) : Fin S.numForeground → Fin k → ℝ :=
  zO fg S.fgWitness (cRow S sv)

/-- The thresholds `y_s ∈ [q/8, q/4]` of the stock's pairs. -/
noncomputable def yS (S : PreparedStock P) (sv : Fin k → ℝ)
    (fg : Fin k → Fin S.numForeground → ℝ × ℝ) : Fin S.numForeground → ℝ :=
  yN (qS k) (zN S sv fg)

/-- Title `l` is a neutral back of pair `s`. -/
def NBat (S : PreparedStock P) (sv : Fin k → ℝ) (fg : Fin k → Fin S.numForeground → ℝ × ℝ)
    (s : Fin S.numForeground) (l : Fin k) : Prop :=
  inp.G.IsNeutralBack (dN S fg) (cRow S sv) (eBack k) s l

open Classical in
/-- **The back of pair `s`**: the incoming depot if it is a neutral back, otherwise some neutral
back, and the stock's depot if there is none. -/
noncomputable def backN (S : PreparedStock P) (sv : Fin k → ℝ)
    (fg : Fin k → Fin S.numForeground → ℝ × ℝ) (s : Fin S.numForeground) : Fin k :=
  if NBat inp S sv fg s inp.depot then inp.depot
  else if h : ∃ l, NBat inp S sv fg s l then h.choose else depot₀ inp

open Classical in
/-- The pairs with a neutral back. -/
noncomputable def nbSet (S : PreparedStock P) (sv : Fin k → ℝ)
    (fg : Fin k → Fin S.numForeground → ℝ × ℝ) : Finset (Fin S.numForeground) :=
  Finset.univ.filter fun s => ∃ l, NBat inp S sv fg s l

open Classical in
/-- The bits handed to Lemma C.1: the threshold bits of the neutral pairs, and a constant bit for
the other pairs, which therefore never split a title. -/
noncomputable def fBits (S : PreparedStock P) (sv : Fin k → ℝ)
    (fg : Fin k → Fin S.numForeground → ℝ × ℝ) : Fin S.numForeground → Fin k → Bool :=
  fun s i => if s ∈ nbSet inp S sv fg then LastScale.thresholdBits (zN S sv fg) (yS S sv fg) s i
    else false

/-- A title different from `t` (when `2 ≤ k`). -/
def otherT (hk : 1 ≤ k) (t : Fin k) : Fin k :=
  if t.val = 0 then ⟨1 % k, Nat.mod_lt _ (by omega)⟩ else ⟨0, by omega⟩

lemma otherT_ne (hk : 2 ≤ k) (t : Fin k) : otherT (by omega) t ≠ t := by
  unfold otherT
  split_ifs with h
  · intro he
    have := congrArg Fin.val he
    simp only at this
    rw [Nat.mod_eq_of_lt (by omega)] at this
    omega
  · intro he
    have := congrArg Fin.val he
    simp only at this
    omega

/-- **The fronts** of Lemma C.1 for the bits `fBits`, with a fallback different from the back. -/
noncomputable def frontN (hk : 1 ≤ k) (S : PreparedStock P) (sv : Fin k → ℝ)
    (fg : Fin k → Fin S.numForeground → ℝ × ℝ) : Fin S.numForeground → Fin k :=
  chooseFrontsWithFallback inp.G (fBits inp S sv fg) fun s => otherT hk (backN inp S sv fg s)

/-- The arm of `P_s`: the left arm `0` when the left face is `P_s`. -/
noncomputable def pArm (S : PreparedStock P) (fg : Fin k → Fin S.numForeground → ℝ × ℝ)
    (s : Fin S.numForeground) : Fin 2 :=
  if oriL fg S.fgWitness s then 0 else 1

open Classical in
/-- **The neutral sites**: `P_s` at its front and `Q_s` at its back for a pair with a neutral
back, and both arms at the depot otherwise. -/
noncomputable def nSites (hk : 1 ≤ k) (S : PreparedStock P) (sv : Fin k → ℝ)
    (fg : Fin k → Fin S.numForeground → ℝ × ℝ) : Fin S.numForeground → Fin 2 → Fin k :=
  fun s b => if s ∈ nbSet inp S sv fg then
      (if b = pArm S fg s then frontN inp hk S sv fg s else backN inp S sv fg s)
    else depot₀ inp

/-- **The neutral regime**: fine stock whose calibration did not fail, every reserve positive,
and at least a quarter of the pairs with a neutral back. -/
def NeutralRegime (S : PreparedStock P) (sv : Fin k → ℝ)
    (fg : Fin k → Fin S.numForeground → ℝ × ℝ)
    (zc : (Fin k → ℝ) × Option (CalibrationPrefixResult (Fin k))) : Prop :=
  S.kind = .fine ∧ ¬ CalFailed S zc ∧ (∀ i, 0 < S.bVal i) ∧
    S.numForeground ≤ 4 * (nbSet inp S sv fg).card

open Classical in
/-- The sites of Appendix E (`OracleDensePrelimV2.appESites`), for any stock parameters. -/
noncomputable def appESitesG (hk : 1 ≤ k) (S : PreparedStock P) (sv : Fin k → ℝ)
    (fg : Fin k → Fin S.numForeground → ℝ × ℝ)
    (zc : (Fin k → ℝ) × Option (CalibrationPrefixResult (Fin k))) :
    Fin S.numForeground → Fin 2 → Fin k :=
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  if S.kind = .equal ∨ CalFailed S zc then fun _ _ => depot₀ inp
  else if hg : ∃ g, RangeOK (zPre S sv fg) g then
    if inp.IsPrivateTitle inp.depot then
      fun s b => if b = 0 then
          chooseFronts inp.G (LastScale.thresholdBits (zPre S sv fg)
            (OracleDensePlacements.exists_threshold (z := zPre S sv fg) (g := hg.choose)
              hg.choose_spec.1 hg.choose_spec.2).choose) s
        else inp.depot
    else if h2 : ∃ s₁ s₂ : Fin S.numForeground → Fin k,
        C2SitesOK inp.G (zPre S sv fg) hg.choose s₁ s₂ then
      fun s b => if b = 0 then h2.choose s else h2.choose_spec.choose s
    else fun _ _ => depot₀ inp
  else fun _ _ => depot₀ inp

/-- Outside the neutral regime the rule keeps the sites of Appendix E. -/
lemma appESites_eq_G (hk : 1 ≤ k) (S : PreparedStock (stockP inp hk)) (sv : Fin k → ℝ)
    (fg : Fin k → Fin S.numForeground → ℝ × ℝ)
    (zc : (Fin k → ℝ) × Option (CalibrationPrefixResult (Fin k))) :
    appESites inp hk S sv fg zc = appESitesG inp hk S sv fg zc := rfl

open Classical in
/-- The rule for any stock parameters: the neutral sites in the neutral regime, and the sites of
Appendix E otherwise. -/
noncomputable def nsCore (hk : 1 ≤ k) (S : PreparedStock P) (sv : Fin k → ℝ)
    (fg : Fin k → Fin S.numForeground → ℝ × ℝ)
    (zc : (Fin k → ℝ) × Option (CalibrationPrefixResult (Fin k))) :
    Fin S.numForeground → Fin 2 → Fin k :=
  if NeutralRegime inp S sv fg zc then nSites inp hk S sv fg else appESitesG inp hk S sv fg zc

end Sites

/-- **The site rule of the neutral regime** (Appendix E and Section F.4). -/
noncomputable def neutralSites {n K k : ℕ} : SiteRule n K k :=
  fun inp hk S sv fg zc => nsCore inp hk S sv fg zc

/-! ## Part 4: The preliminary stage with the neutral sites

`runFineNeutralPrelim` is `OracleDenseFinePrelim.runDenseFinePrelim` with the rule `neutralSites`.
Its guarantees hold for every site rule, so the proof of `runDenseFinePrelim_spec` carries over.
We also want to know where the arms are, so we prove that every ready hand-off records the sites
that the rule chose from its own readings (`FineSiteFact`). -/

section Prelim

open OracleDenseC2Prelim OracleDensePrelim OracleDensePrelimFull OracleDenseStockPrelim
open LeanCubic.UpperBound.OracleDenseNarrowPay (Leaves)

variable {n K k : ℕ}

/-- The sites of a ready hand-off of version 2 are those of the rule, on its own readings. -/
def SiteFact (inp : EnclosedLevelInput n K k) : V2Outcome n K k → Prop
  | .ready r => ∀ hk : 1 ≤ k,
      r.lay.site = nsCore inp hk r.lay.S r.full.sv r.fgRead (r.zHost, r.cal)
  | .done _ => True

/-- The sites of a ready hand-off of the stage are those of the rule, on its own readings. -/
def FineSiteFact (inp : EnclosedLevelInput n K k) : FinePrelimOutcome n K k → Prop
  | .ready r => ∀ hk : 1 ≤ k,
      r.v2.lay.site = nsCore inp hk r.v2.lay.S r.v2.full.sv r.v2.fgRead (r.v2.zHost, r.v2.cal)
  | .done _ => True

variable (inp : EnclosedLevelInput n K k)

lemma leaves_afterTestsV2_site (hk : 1 ≤ k) (sv : Fin k → ℝ) (S : PreparedStock (stockP inp hk))
    (fg : Fin k → Fin S.numForeground → ℝ × ℝ)
    (zc : (Fin k → ℝ) × Option (CalibrationPrefixResult (Fin k)))
    (sg : Fin 2 → Fin k → CakeSlot) (base : Fin k → CakeSlot) (depT : List (CakeSlot × ℝ))
    (vWs : Fin 2 → ℝ) :
    Leaves (SiteFact inp)
      (afterTestsV2 inp hk sv S fg zc (neutralSites inp hk S sv fg zc) sg base depT vWs) := by
  classical
  unfold afterTestsV2
  split_ifs
  · exact .pure trivial
  · exact (Leaves.triv _).bind fun _ _ => (Leaves.triv _).map fun _ _ => fun _ => rfl

lemma leaves_layoutStageV2_site (hk : 1 ≤ k) (sv : Fin k → ℝ) (S : PreparedStock (stockP inp hk))
    (fg : Fin k → Fin S.numForeground → ℝ × ℝ)
    (zc : (Fin k → ℝ) × Option (CalibrationPrefixResult (Fin k))) :
    Leaves (SiteFact inp) (layoutStageV2 inp hk sv S fg zc (neutralSites inp hk S sv fg zc)) := by
  unfold layoutStageV2
  refine (Leaves.triv _).bind fun _ _ => (Leaves.triv _).bind fun _ _ =>
    (Leaves.triv _).bind fun _ _ => (Leaves.triv _).bind fun _ _ =>
    (Leaves.triv _).bind fun res _ => ?_
  cases res with
  | some τ => exact .pure trivial
  | none => exact (Leaves.triv _).bind fun _ _ => leaves_afterTestsV2_site inp hk sv S fg zc _ _ _ _

/-- **Every ready leaf of the stock stage records the rule's sites.** -/
lemma leaves_stockStageV2_site (hk : 1 ≤ k) (sv : Fin k → ℝ) :
    Leaves (SiteFact inp) (stockStageV2 inp neutralSites hk sv) := by
  classical
  unfold stockStageV2
  refine (Leaves.triv _).bind fun out _ => ?_
  cases out with
  | inl Wd => exact .pure trivial
  | inr S =>
      show Leaves (SiteFact inp) (reserveStageV2 inp neutralSites hk sv S)
      unfold reserveStageV2
      split_ifs
      · exact .pure trivial
      · exact (Leaves.triv _).bind fun _ _ => (Leaves.triv _).bind fun _ _ =>
          leaves_layoutStageV2_site inp hk sv S _ _

lemma finePost_site {o : V2Outcome n K k} (h : SiteFact inp o) :
    FineSiteFact inp (finePost inp o) := by
  classical
  cases o with
  | done out => trivial
  | ready r =>
      unfold finePost
      dsimp only
      split_ifs
      · trivial
      · trivial
      · exact h

open Classical in
/-- **The preliminary stage of a dense call with the neutral sites**: `runDenseFinePrelim` with
the rule `neutralSites`. -/
noncomputable def runFineNeutralPrelim : RWTree n (FinePrelimOutcome n K k) :=
  if hk : 1 ≤ k then
    (readW inp).bind fun sv =>
      if FitV2 inp sv then (stockStageV2 inp neutralSites hk sv).map (finePost inp)
      else (payTreeF inp sv).map .done
  else .pure (.done (.completed (fun _ => []) (Equiv.refl _)))

variable {V : Fin n → CakeValuation} {j₀ : ℕ}

/-- **The specification of the stage**, as `runDenseFinePrelim_spec`, and every ready hand-off
records the sites of the rule. -/
theorem runFineNeutralPrelim_spec {C_w : ℝ} (hCw : C_w_fine_prelim ≤ C_w)
    (hinp : inp.Valid j₀ V) (hdense : inp.j ≤ GlobalComplexity.levelsH K)
    {β : Type*} [DecidableEq β] (blk : Fin k → β)
    (hB : (Finset.univ.image blk).card ≤ OracleDenseH1Recut.Bmax K)
    (hc : OracleDenseBlockPrelim.ContigBlk (blk ∘ (stockOrder k).symm)) :
    SpecDep V
      (fun out q => (q : ℝ) ≤ (30 / 64 : ℝ) * levelWorkBudget C_w K inp.j ∧
        out.Valid C_w j₀ V inp blk ∧ FineSiteFact inp out)
      (runFineNeutralPrelim inp) := by
  classical
  have hk2 := hinp.two_le_k
  have hk1 : 1 ≤ k := by omega
  have hCw' : C_w_prelim_v2 ≤ C_w := C_w_v2_le_fine.trans hCw
  have hCw2 : C_w_c2 ≤ C_w := C_w_c2_le_v2.trans hCw'
  suffices hs : SpecDep V (fun out q => q ≤ v2Budget inp ∧ out.Valid C_w j₀ V inp blk ∧
      FineSiteFact inp out) (runFineNeutralPrelim inp) by
    exact hs.mono fun out q ⟨hq, hv, hsite⟩ => ⟨v2Budget_le hCw' hinp hdense hq, hv, hsite⟩
  unfold runFineNeutralPrelim
  rw [dite_eq_left hk1]
  refine (readW_spec V inp).bind fun sv q₁ ⟨hsv, hq₁⟩ => ?_
  split_ifs with hfit
  · refine (specDep_and_leaves
      (stockStageV2_spec_frag hCw2 hinp hdense neutralSites hB hc hsv hk1 hfit)
      (leaves_stockStageV2_site inp hk1 sv)).map
      fun out q ⟨⟨⟨hq, hv⟩, hf⟩, hsite⟩ => ⟨?_, ?_, finePost_site inp hsite⟩
    · unfold v2Budget layStageBudgetV2 at *
      have : 4000 * k * mS inp = 4000 * (k * mS inp) := by ring
      omega
    · cases out with
      | ready r => exact finePost_valid hinp blk hv hf
      | done out =>
          obtain ⟨hsem, -⟩ := hv
          obtain ⟨hfrag, hE⟩ := hf hsem
          exact ⟨hsem, hfrag, fun acct kind h =>
            (hE acct kind h).trans (le_trans (by norm_num)
              (OracleDenseF1Complete.hundred_le_divSlotCap K inp.j))⟩
  · refine (payTreeF_spec hinp hdense hsv hfit hB hc).map fun out q ⟨hq, hpost⟩ =>
      ⟨?_, hpost, trivial⟩
    unfold v2Budget; omega

end Prelim

/-! ## Part 5: The neutral placement of a ready hand-off

Here `r` is a valid ready hand-off of `runFineNeutralPrelim` in the neutral regime. We collect what
the packets of Section F.4 need: the scores in incoming measures (`zR_eq`), the reference score
`0` and the witness score `q` (`zR_ref`, `q_le_zR_wit`), the thresholds (`yR_spec`), the sites of
the arms (`site_P`, `site_Q`), the neutral backs (`backR_neutral`), whose readers all have bit
`0` (`backR_bit`), and the fronts, which differ from their backs (`frontR_ne_backR`). In an
enclosed call the private depot is a neutral back of every pair (`enclosed_backR`), so the
neutral regime holds as soon as the stock is fine, its calibration did not fail and every reserve
is positive (`enclosed_regime`). A front whose readers differ on their bit is public
(`mixed_public`). -/

section Ready

open OracleDenseC2Prelim

variable {n K k : ℕ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {j₀ : ℕ}

/-- The scores of a ready hand-off. -/
noncomputable def zR (r : FinePrelimReady n K k) : Fin r.v2.lay.S.numForeground → Fin k → ℝ :=
  zN r.v2.lay.S r.v2.full.sv r.v2.fgRead

/-- The thresholds of a ready hand-off. -/
noncomputable def yR (r : FinePrelimReady n K k) : Fin r.v2.lay.S.numForeground → ℝ :=
  yS r.v2.lay.S r.v2.full.sv r.v2.fgRead

variable (inp) in
/-- The backs of a ready hand-off. -/
noncomputable def backR (r : FinePrelimReady n K k) : Fin r.v2.lay.S.numForeground → Fin k :=
  backN inp r.v2.lay.S r.v2.full.sv r.v2.fgRead

variable (inp) in
/-- The fronts of a ready hand-off. -/
noncomputable def frontR (hk : 1 ≤ k) (r : FinePrelimReady n K k) :
    Fin r.v2.lay.S.numForeground → Fin k :=
  frontN inp hk r.v2.lay.S r.v2.full.sv r.v2.fgRead

variable (inp) in
/-- The pairs of a ready hand-off with a neutral back. -/
noncomputable def nbR (r : FinePrelimReady n K k) : Finset (Fin r.v2.lay.S.numForeground) :=
  nbSet inp r.v2.lay.S r.v2.full.sv r.v2.fgRead

variable (inp) in
/-- The neutral regime of a ready hand-off. -/
def RegimeR (r : FinePrelimReady n K k) : Prop :=
  NeutralRegime inp r.v2.lay.S r.v2.full.sv r.v2.fgRead (r.v2.zHost, r.v2.cal)

/-- The face `P_s`. -/
noncomputable def faceP (r : FinePrelimReady n K k) (s : Fin r.v2.lay.S.numForeground) : CakeSlot :=
  if oriL r.v2.fgRead r.v2.lay.S.fgWitness s then r.v2.lay.S.fgLeft s else r.v2.lay.S.fgRight s

/-- The face `Q_s`. -/
noncomputable def faceQ (r : FinePrelimReady n K k) (s : Fin r.v2.lay.S.numForeground) : CakeSlot :=
  if oriL r.v2.fgRead r.v2.lay.S.fgWitness s then r.v2.lay.S.fgRight s else r.v2.lay.S.fgLeft s

variable {r : FinePrelimReady n K k}

/-- The arm `pArm s` is `P_s`, and the other arm is `Q_s`. -/
lemma atom_pArm (s : Fin r.v2.lay.S.numForeground) :
    atom r.v2.lay.S (.arm s (pArm r.v2.lay.S r.v2.fgRead s)) = faceP r s := by
  unfold pArm faceP atom
  split_ifs <;> simp_all

lemma atom_qArm (s : Fin r.v2.lay.S.numForeground) {b : Fin 2}
    (hb : b ≠ pArm r.v2.lay.S r.v2.fgRead s) : atom r.v2.lay.S (.arm s b) = faceQ r s := by
  unfold pArm at hb
  unfold faceQ atom
  fin_cases b <;> split_ifs at hb ⊢ <;> simp_all

/-- `c_i = v_i(C_0)`. -/
lemma cRow_eq (hinp : inp.Valid j₀ V) (hr : r.Valid j₀ V inp) (i : Fin k) :
    cRow r.v2.lay.S r.v2.full.sv i = inp.mval V i r.v2.lay.S.C0.toSet := by
  unfold cRow
  rw [bVal_eq_r hinp hr.v2, hr.v2.sv_eq]
  have := hinp.mval_pos i
  field_simp

lemma cRow_nonneg (hinp : inp.Valid j₀ V) (hr : r.Valid j₀ V inp) (i : Fin k) :
    0 ≤ cRow r.v2.lay.S r.v2.full.sv i := by
  rw [cRow_eq hinp hr]; exact CakeValuation.val_nonneg _ _

/-- The oriented difference is `v_i(P_s) - v_i(Q_s)` in row `i`'s incoming measure. -/
lemma dN_eq (hr : r.Valid j₀ V inp) (s : Fin r.v2.lay.S.numForeground) (i : Fin k) :
    dN r.v2.lay.S r.v2.fgRead s i =
      inp.mval V i (faceP r s).toSet - inp.mval V i (faceQ r s).toSet := by
  unfold dN dO faceP faceQ
  rw [hr.v2.fgRead_eq]
  split_ifs <;> rfl

/-- **The scores in incoming measures**: `z_s(i) = (v_i(P_s) - v_i(Q_s)) / v_i(C_0)`. -/
lemma zR_eq (hinp : inp.Valid j₀ V) (hr : r.Valid j₀ V inp) (s : Fin r.v2.lay.S.numForeground)
    (i : Fin k) :
    zR r s i = (inp.mval V i (faceP r s).toSet - inp.mval V i (faceQ r s).toSet) /
      inp.mval V i r.v2.lay.S.C0.toSet := by
  unfold zR zN zO
  rw [← cRow_eq hinp hr, ← dN_eq hr]
  rfl

/-- Rows with one reader have one score. -/
lemma zR_congr (hinp : inp.Valid j₀ V) (hr : r.Valid j₀ V inp) (s : Fin r.v2.lay.S.numForeground)
    {i i' : Fin k} (h : inp.reader i = inp.reader i') : zR r s i = zR r s i' := by
  rw [zR_eq hinp hr, zR_eq hinp hr]
  simp only [EnclosedLevelInput.mval, h]

/-- The reference buyer values the two faces alike. -/
lemma fg_ref (hinp : inp.Valid j₀ V) (hr : r.Valid j₀ V inp) (s : Fin r.v2.lay.S.numForeground) :
    (r.v2.fgRead inp.r_ref s).1 = (r.v2.fgRead inp.r_ref s).2 := by
  rw [hr.v2.fgRead_eq]
  obtain ⟨hL, hR⟩ := hr.v2.stock_valid.hFgRef s
  rw [hr.v2.P_frame.2.1, c2Bank_normVal hr.v2.sv_eq (sv_pos hinp hr.v2.sv_eq)] at hL hR
  have hW := hinp.mval_pos inp.r_ref
  have e : inp.mval V inp.r_ref (r.v2.lay.S.fgLeft s).toSet =
      inp.mval V inp.r_ref (r.v2.lay.S.fgRight s).toSet := by
    have h1 := (div_eq_iff hW.ne').mp hL
    have h2 := (div_eq_iff hW.ne').mp hR
    rw [h1, h2]
  exact e

/-- **The reference score is `0`.** -/
lemma zR_ref (hinp : inp.Valid j₀ V) (hr : r.Valid j₀ V inp) (s : Fin r.v2.lay.S.numForeground) :
    zR r s inp.r_ref = 0 :=
  zO_eq_zero _ _ _ (fg_ref hinp hr s)

/-- **The witness has score at least `q`.** -/
lemma q_le_zR_wit (hinp : inp.Valid j₀ V) (hr : r.Valid j₀ V inp)
    (hfine : r.v2.lay.S.kind = .fine) (hb : ∀ i, 0 < r.v2.lay.S.bVal i)
    (s : Fin r.v2.lay.S.numForeground) :
    qS k ≤ zR r s (r.v2.lay.S.fgWitness s) := by
  set w := r.v2.lay.S.fgWitness s
  have hc : 0 < cRow r.v2.lay.S r.v2.full.sv w :=
    mul_pos (hb w) (sv_pos hinp hr.v2.sv_eq w)
  refine q_le_zO_wit _ _ _ s hc ?_
  obtain ⟨-, hfg⟩ := hr.v2.stock_valid.hFine hfine
  obtain ⟨hq, -, -⟩ := hfg s
  rw [hr.v2.P_prec.1, c2Bank_normVal hr.v2.sv_eq (sv_pos hinp hr.v2.sv_eq),
    c2Bank_normVal hr.v2.sv_eq (sv_pos hinp hr.v2.sv_eq), ← sub_div, abs_div,
    abs_of_pos (hinp.mval_pos w), le_div_iff₀ (hinp.mval_pos w)] at hq
  rw [hr.v2.fgRead_eq]
  unfold cRow
  rw [hr.v2.sv_eq w]
  linarith

/-- **The thresholds**: `y_s ∈ [q/8, q/4]`, at distance at least `α` from every score. -/
lemma yR_spec (hk : 1 ≤ k) (s : Fin r.v2.lay.S.numForeground) :
    qS k / 8 ≤ yR r s ∧ yR r s ≤ qS k / 4 ∧ ∀ i, αN (qS k) k ≤ |zR r s i - yR r s| :=
  yN_spec hk (yp_pos hk 498).le _ s

lemma eBack_lt (hk : 1 ≤ k) : eBack k < qS k / 8 := by
  unfold eBack qS
  have h := c_yp_le hk (show 498 < 747 by norm_num) (show (16 : ℝ) ≤ 1000 by norm_num)
  have := yp_pos hk 747
  linarith

lemma eBack_nonneg (hk : 1 ≤ k) : 0 ≤ eBack k := (yp_pos hk 747).le

/-- **The sites of the arms** in the neutral regime: `P_s` at its front and `Q_s` at its back. -/
lemma site_P (hk : 1 ≤ k) (hsite : FineSiteFact inp (.ready r)) (hreg : RegimeR inp r)
    {s : Fin r.v2.lay.S.numForeground} (hs : s ∈ nbR inp r) :
    r.v2.lay.site s (pArm r.v2.lay.S r.v2.fgRead s) = frontR inp hk r s := by
  classical
  rw [hsite hk]
  have hreg' : NeutralRegime inp r.v2.lay.S r.v2.full.sv r.v2.fgRead (r.v2.zHost, r.v2.cal) := hreg
  unfold nsCore
  rw [ite_eq_left hreg']
  unfold nSites
  simp only [show s ∈ nbSet inp r.v2.lay.S r.v2.full.sv r.v2.fgRead from hs, ite_true]
  rfl

lemma site_Q (hk : 1 ≤ k) (hsite : FineSiteFact inp (.ready r)) (hreg : RegimeR inp r)
    {s : Fin r.v2.lay.S.numForeground} (hs : s ∈ nbR inp r) {b : Fin 2}
    (hb : b ≠ pArm r.v2.lay.S r.v2.fgRead s) :
    r.v2.lay.site s b = backR inp r s := by
  classical
  rw [hsite hk]
  have hreg' : NeutralRegime inp r.v2.lay.S r.v2.full.sv r.v2.fgRead (r.v2.zHost, r.v2.cal) := hreg
  unfold nsCore
  rw [ite_eq_left hreg']
  unfold nSites
  simp only [show s ∈ nbSet inp r.v2.lay.S r.v2.full.sv r.v2.fgRead from hs, ite_true, hb]
  rfl

/-- A pair without a neutral back stays at the depot. -/
lemma site_park (hk : 1 ≤ k) (hsite : FineSiteFact inp (.ready r)) (hreg : RegimeR inp r)
    {s : Fin r.v2.lay.S.numForeground} (hs : s ∉ nbR inp r) (b : Fin 2) :
    r.v2.lay.site s b = depot₀ inp := by
  classical
  rw [hsite hk]
  have hreg' : NeutralRegime inp r.v2.lay.S r.v2.full.sv r.v2.fgRead (r.v2.zHost, r.v2.cal) := hreg
  unfold nsCore
  rw [ite_eq_left hreg']
  unfold nSites
  simp only [show s ∉ nbSet inp r.v2.lay.S r.v2.full.sv r.v2.fgRead from hs, ite_false]

/-- **The back of a neutral pair is a neutral back.** -/
lemma backR_neutral {s : Fin r.v2.lay.S.numForeground} (hs : s ∈ nbR inp r) :
    NBat inp r.v2.lay.S r.v2.full.sv r.v2.fgRead s (backR inp r s) := by
  classical
  unfold backR backN
  split_ifs with h1 h2
  · exact h1
  · exact h2.choose_spec
  · exact absurd (Finset.mem_filter.mp hs).2 h2

/-- **The readers of a back have score at most `e_back`.** -/
lemma backR_abs_le (hinp : inp.Valid j₀ V) (hr : r.Valid j₀ V inp)
    {s : Fin r.v2.lay.S.numForeground} (hs : s ∈ nbR inp r) {i : Fin k}
    (hi : i ∈ inp.G.readers (backR inp r s)) : |zR r s i| ≤ eBack k := by
  have hk : 1 ≤ k := by have := hinp.two_le_k; omega
  exact abs_zO_le _ _ _ (eBack_nonneg hk) (cRow_nonneg hinp hr i) (backR_neutral hs i hi)

/-- **Every reader of a back has bit `0`**, since its score is at most `e_back < q/8 ≤ y_s`. -/
lemma backR_bit (hinp : inp.Valid j₀ V) (hr : r.Valid j₀ V inp)
    {s : Fin r.v2.lay.S.numForeground} (hs : s ∈ nbR inp r) {i : Fin k}
    (hi : i ∈ inp.G.readers (backR inp r s)) :
    fBits inp r.v2.lay.S r.v2.full.sv r.v2.fgRead s i = false := by
  classical
  have hk : 1 ≤ k := by have := hinp.two_le_k; omega
  have h1 := backR_abs_le hinp hr hs hi
  have h2 := (yR_spec (r := r) hk s).1
  have h3 := eBack_lt hk
  have hs' : s ∈ nbSet inp r.v2.lay.S r.v2.full.sv r.v2.fgRead := hs
  unfold fBits
  rw [ite_eq_left hs']
  unfold LastScale.thresholdBits
  have : ¬ yR r s < zR r s i := by
    have := (abs_le.mp h1).2
    linarith
  exact decide_eq_false this

/-- **Every front differs from its back.** The readers of the back all have bit `0`, and Lemma C.1
falls back to a title other than the back. -/
lemma frontR_ne_backR (hinp : inp.Valid j₀ V) (hr : r.Valid j₀ V inp) (hk : 1 ≤ k)
    (s : Fin r.v2.lay.S.numForeground) : frontR inp hk r s ≠ backR inp r s := by
  classical
  have hk2 := hinp.two_le_k
  refine chooseFrontsWithFallback_ne_mate inp.G _ _ (backR inp r) s
    (otherT_ne hk2 (backN inp r.v2.lay.S r.v2.full.sv r.v2.fgRead s)) fun u₁ h₁ u₂ h₂ => ?_
  by_cases hs : s ∈ nbR inp r
  · rw [backR_bit hinp hr hs h₁, backR_bit hinp hr hs h₂]
  · have hs' : s ∉ nbSet inp r.v2.lay.S r.v2.full.sv r.v2.fgRead := hs
    unfold fBits
    rw [ite_eq_right hs', ite_eq_right hs']

/-- **A front whose readers differ on their bit is public**: the bits are constant on the
incoming classes. -/
lemma mixed_public (hinp : inp.Valid j₀ V) (hr : r.Valid j₀ V inp) {s : Fin r.v2.lay.S.numForeground}
    {l : Fin k} {i₁ i₂ : Fin k} (h₁ : i₁ ∈ inp.G.readers l) (h₂ : i₂ ∈ inp.G.readers l)
    (hne : fBits inp r.v2.lay.S r.v2.full.sv r.v2.fgRead s i₁ ≠
      fBits inp r.v2.lay.S r.v2.full.sv r.v2.fgRead s i₂) :
    ¬ inp.IsPrivateTitle l := by
  classical
  intro hpriv
  have hc := hpriv i₁ i₂ (BipOpenGraph.mem_readers.mp h₁) (BipOpenGraph.mem_readers.mp h₂)
  have hrd : inp.reader i₁ = inp.reader i₂ := by
    simp only [EnclosedLevelInput.reader, hc]
  apply hne
  unfold fBits LastScale.thresholdBits
  have hz : zR r s i₁ = zR r s i₂ := zR_congr hinp hr s hrd
  unfold zR at hz
  rw [hz]

/-- **In an enclosed call the private depot is a neutral back of every pair**: its readers read
the reference measure, which values the two faces alike. -/
lemma enclosed_NBat (hinp : inp.Valid j₀ V) (hr : r.Valid j₀ V inp) (hencl : j₀ < inp.j)
    (s : Fin r.v2.lay.S.numForeground) :
    NBat inp r.v2.lay.S r.v2.full.sv r.v2.fgRead s inp.depot := by
  have hk : 1 ≤ k := by have := hinp.two_le_k; omega
  intro a ha
  have hcls := (hinp.depot_private hencl).1 a (BipOpenGraph.mem_readers.mp ha)
  have hrd : inp.reader a = inp.reader inp.r_ref := by
    simp only [EnclosedLevelInput.reader, hcls]
  have hfg : r.v2.fgRead a s = r.v2.fgRead inp.r_ref s := by
    rw [hr.v2.fgRead_eq, hr.v2.fgRead_eq]
    simp only [EnclosedLevelInput.mval, hrd]
  have h0 : dN r.v2.lay.S r.v2.fgRead s a = 0 := by
    unfold dN dO
    rw [hfg, fg_ref hinp hr s]
    split_ifs <;> simp
  show |dN r.v2.lay.S r.v2.fgRead s a| ≤ eBack k * cRow r.v2.lay.S r.v2.full.sv a
  rw [h0, abs_zero]
  exact mul_nonneg (eBack_nonneg hk) (cRow_nonneg hinp hr a)

/-- **In an enclosed call every pair is neutral, with the depot as its back.** -/
lemma enclosed_backR (hinp : inp.Valid j₀ V) (hr : r.Valid j₀ V inp) (hencl : j₀ < inp.j)
    (s : Fin r.v2.lay.S.numForeground) : s ∈ nbR inp r ∧ backR inp r s = inp.depot := by
  classical
  have h := enclosed_NBat hinp hr hencl s
  refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, inp.depot, h⟩, ?_⟩
  unfold backR backN
  rw [ite_eq_left h]

/-- **The neutral regime of an enclosed call**: fine stock whose calibration did not fail and
whose reserves are all positive. -/
lemma enclosed_regime (hinp : inp.Valid j₀ V) (hr : r.Valid j₀ V inp) (hencl : j₀ < inp.j)
    (hfine : r.v2.lay.S.kind = .fine) (hcal : ¬ CalFailed r.v2.lay.S (r.v2.zHost, r.v2.cal))
    (hb : ∀ i, 0 < r.v2.lay.S.bVal i) : RegimeR inp r := by
  classical
  refine ⟨hfine, hcal, hb, ?_⟩
  have : nbSet inp r.v2.lay.S r.v2.full.sv r.v2.fgRead = Finset.univ :=
    Finset.eq_univ_of_forall fun s => (enclosed_backR hinp hr hencl s).1
  rw [this, Finset.card_univ, Fintype.card_fin]
  omega

/-- A passed calibration did not fail. -/
lemma not_calFailed_of_passed {res : CalibrationPrefixResult (Fin k)} (hres : r.v2.cal = some res)
    (hpass : res.passed = true) : ¬ CalFailed r.v2.lay.S (r.v2.zHost, r.v2.cal) := by
  rintro ⟨-, res', hmem, hfail⟩
  have : res' = res := by
    have hm : res' ∈ r.v2.cal := hmem
    rw [hres] at hm
    exact (Option.mem_some_iff.mp hm).symm
  rw [this, hpass] at hfail
  exact Bool.noConfusion hfail

end Ready

/-! ## Part 6: Cutting and testing the packets

In the neutral regime, the reference buyer cuts the reserve `C_0` into successive packets
`I_s` worth `y_s c_ref` to her, followed by the remainder (`cutPackets`), and every row reads every
packet (`readPackets`). We want every row to value packet `I_s` within `κ c_i` of `y_s c_i`,
since then a packet pays for exactly the threshold that its pair stands for. If row `i` misses
this for packet `I_s` (`PkBad`), its **packet demand** `|σ_i(I_s) - y_s b_i|` (in units of the
working slot) exceeds `κ b_i`. After a failed test, any demand above the anchor's room
`F / (200 k K_tax)` is a free discrepancy between its row and the reference buyer, since the
reference buyer values every packet at exactly `y_s b_ref` (`pkPick_sem`). Otherwise the stage
keeps the whole reserve and records the packets, with every demand within the anchor's room, for
the calibrated exit (Section F.4). -/

section PacketTree

open OracleDenseC2Prelim OracleDensePrelim

variable {n K k : ℕ}

/-- The reference values of the cut: packet `s` gets `y_s c_ref`, the remainder the rest. -/
noncomputable def pkTarget {m : ℕ} (y : Fin m → ℝ) (cref : ℝ) : Fin (m + 1) → ℝ :=
  Fin.lastCases ((1 - ∑ s, y s) * cref) fun s => y s * cref

/-- The packets and the remainder as one family. -/
def pkSlots {m : ℕ} (I : Fin m → CakeSlot) (rem : CakeSlot) : Fin (m + 1) → CakeSlot :=
  Fin.lastCases rem I

lemma pkSlots_eta {m : ℕ} (pcs : Fin (m + 1) → CakeSlot) :
    pkSlots (fun s => pcs s.castSucc) (pcs (Fin.last m)) = pcs := by
  funext t
  induction t using Fin.lastCases with
  | last => simp [pkSlots]
  | cast s => simp [pkSlots]

variable (inp : EnclosedLevelInput n K k)

/-- **The reference buyer cuts the packets** from the reserve, then the remainder. -/
noncomputable def cutPackets {m : ℕ} (C0 : CakeSlot) (y : Fin m → ℝ) (cref : ℝ) :
    RWTree n (Fin (m + 1) → CakeSlot) :=
  TK.cutConsecutiveSubslots (refBuyer inp) (m + 1) (Nat.succ_le_succ (Nat.zero_le m)) C0
    (pkTarget y cref)

/-- **Every row reads every packet.** -/
noncomputable def readPackets {m : ℕ} (I : Fin m → CakeSlot) : RWTree n (Fin k → Fin m → ℝ) :=
  runFin k fun i => runFin m fun s => .eval (inp.reader i) (I s).leftEnd (I s).rightEnd .pure

theorem readPackets_spec (V : Fin n → CakeValuation) {m : ℕ} (I : Fin m → CakeSlot) :
    RWTree.Spec V (fun vals => ∀ i s, vals i s = inp.mval V i (I s).toSet) (k * m)
      (readPackets inp I) := by
  have hrow : ∀ i : Fin k, RWTree.Spec V (fun vs => ∀ s, vs s = inp.mval V i (I s).toSet) m
      (runFin m fun s => .eval (inp.reader i) (I s).leftEnd (I s).rightEnd .pure) := by
    intro i
    have h := spec_runFin (V := V) m (fun s v => v = inp.mval V i (I s).toSet) (fun _ => 1)
      (fun s => .eval (inp.reader i) (I s).leftEnd (I s).rightEnd .pure)
      (fun s => .eval (I s).hLeft (I s).hLe (I s).hRight (.pure (mval_slot_eq V inp i (I s)).symm))
    simpa using h
  have h := spec_runFin (V := V) k _ (fun _ => m) _ hrow
  simpa [readPackets, mul_comm] using h

/-- Row `i` misvalues packet `I_s`: `|v_i(I_s) - y_s c_i| > κ c_i`. -/
def PkBad {m : ℕ} (c : Fin k → ℝ) (y : Fin m → ℝ) (vals : Fin k → Fin m → ℝ)
    (x : Fin k × Fin m) : Prop :=
  κN (qS k) k * c x.1 < |vals x.1 x.2 - y x.2 * c x.1|

/-- **The packet demand** of row `i` on a packet read at `vI` with threshold `y`, in units of the
working slot: `|σ_i(I) - y b_i|`. -/
noncomputable def pkDem (b sv : Fin k → ℝ) (y vI : ℝ) (i : Fin k) : ℝ := |vI / sv i - y * b i|

/-- The demand misses the anchor's room `F / (200 k K_tax)`. -/
def PkBig (b sv : Fin k → ℝ) (y vI : ℝ) (i : Fin k) : Prop :=
  OracleDenseAuditF5.Fm k / (200 * k) < OracleDenseF1Transfer.KtaxF k * pkDem b sv y vI i

/-- The discrepancy of a large packet demand: the packet or the reserve, whichever separates
row `i` from the reference buyer more. -/
noncomputable def pkPick (b sv : Fin k → ℝ) (C0 I : CakeSlot) (y vI : ℝ) (i : Fin k) :
    EnclosedLevelOutcome k :=
  if |b i - b inp.r_ref| ≤ |vI / sv i - y * b inp.r_ref| then .discrepancy I i inp.r_ref
  else .discrepancy C0 i inp.r_ref

/-- The packets that passed the test. -/
structure Packets (k m : ℕ) where
  I : Fin m → CakeSlot
  rem : CakeSlot
  vals : Fin k → Fin m → ℝ

/-- A failed packet test: the packets and their readings, and a row `i` that misvalues the packet
of pair `s`. -/
structure PkFail (k m : ℕ) where
  pk : Packets k m
  i : Fin k
  s : Fin m

/-- **Result of the neutral stage.** A verified outcome, a ready hand-off with passed packets, a
ready hand-off that keeps the whole reserve after a failed packet test, or a ready hand-off outside
the neutral regime. -/
inductive NeutralOutcome (n K k : ℕ)
  | done (out : EnclosedLevelOutcome k)
  | packets (r : FinePrelimReady n K k) (pk : Packets k r.v2.lay.S.numForeground)
  | whole (r : FinePrelimReady n K k) (f : PkFail k r.v2.lay.S.numForeground)
  | other (r : FinePrelimReady n K k)

/-- The reserves of a ready hand-off. -/
noncomputable def cR (r : FinePrelimReady n K k) : Fin k → ℝ := cRow r.v2.lay.S r.v2.full.sv

open Classical in
/-- **The packet stage** (Section F.4): cut the packets in the reference measure, let every row
read them, and test them. After a failed test, a demand above the anchor's room is a free
discrepancy, and otherwise the stage keeps the whole reserve. -/
noncomputable def runPackets (r : FinePrelimReady n K k) : RWTree n (NeutralOutcome n K k) :=
  (cutPackets inp r.v2.lay.S.C0 (yR r) (cR r inp.r_ref)).bind fun pcs =>
    (readPackets inp fun s => pcs s.castSucc).map fun vals =>
      if h : ∃ x, PkBad (cR r) (yR r) vals x then
        if hb : ∃ x : Fin k × Fin r.v2.lay.S.numForeground,
            PkBig r.v2.lay.S.bVal r.v2.full.sv (yR r x.2) (vals x.1 x.2) x.1 then
          .done (pkPick inp r.v2.lay.S.bVal r.v2.full.sv r.v2.lay.S.C0 (pcs hb.choose.2.castSucc)
            (yR r hb.choose.2) (vals hb.choose.1 hb.choose.2) hb.choose.1)
        else .whole r ⟨⟨fun s => pcs s.castSucc, pcs (Fin.last _), vals⟩, h.choose.1, h.choose.2⟩
      else .packets r ⟨fun s => pcs s.castSucc, pcs (Fin.last _), vals⟩

open Classical in
/-- **The dense preliminary stage of the neutral regime**: the stage with the neutral sites,
followed by the packet stage in the neutral regime. -/
noncomputable def runDenseFineNeutral : RWTree n (NeutralOutcome n K k) :=
  (runFineNeutralPrelim inp).bind fun o =>
    match o with
    | .done out => .pure (.done out)
    | .ready r => if RegimeR inp r then runPackets inp r else .pure (.other r)

end PacketTree

/-! ## Part 7: The discrepancy of a large packet demand -/

section PickSem

open OracleDenseC2Prelim OracleDensePrelim

variable {n K k : ℕ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {j₀ : ℕ}
  {r : FinePrelimReady n K k}

lemma cR_eq (hinp : inp.Valid j₀ V) (hr : r.Valid j₀ V inp) (i : Fin k) :
    cR r i = inp.mval V i r.v2.lay.S.C0.toSet := cRow_eq hinp hr i

/-- `c_i / σ_i(W) = b_i`. -/
lemma cR_div (hinp : inp.Valid j₀ V) (hr : r.Valid j₀ V inp) (i : Fin k) :
    cR r i / r.v2.full.sv i = r.v2.lay.S.bVal i := by
  unfold cR cRow
  have := sv_pos hinp hr.v2.sv_eq i
  field_simp

/-- **The discrepancy of a large packet demand is verified.** The reference buyer values the
packet at `y b_ref`, so the demand `|σ_i(I) - y b_i|` is at most the packet's gap plus the
reserve's gap, and the larger of the two is at least half the demand. -/
theorem pkPick_sem {C_w : ℝ} (hinp : inp.Valid j₀ V) (hr : r.Valid j₀ V inp) {I : CakeSlot}
    {y vI : ℝ} {i : Fin k} (hI : I.toSet ⊆ r.v2.lay.S.C0.toSet)
    (href : (V (refBuyer inp)).val I.toSet = y * cR r inp.r_ref)
    (hvI : vI = inp.mval V i I.toSet) (hy0 : 0 ≤ y) (hy1 : y ≤ 1)
    (hbig : PkBig r.v2.lay.S.bVal r.v2.full.sv y vI i) :
    (pkPick inp r.v2.lay.S.bVal r.v2.full.sv r.v2.lay.S.C0 I y vI i).Sem C_w V inp := by
  have hk1 : 1 ≤ k := by have := hinp.two_le_k; omega
  set b := r.v2.lay.S.bVal
  set sv := r.v2.full.sv
  have hsv : ∀ a, sv a = inp.mval V a inp.W_slot.toSet := hr.v2.sv_eq
  have hW : r.v2.lay.S.C0.toSet ⊆ inp.W_slot.toSet := C0_sub_W hr.v2
  -- the two gaps
  set gI := vI / sv i - y * b inp.r_ref
  set gC := b i - b inp.r_ref
  have hgI : inp.mval V i I.toSet / inp.mval V i inp.W_slot.toSet -
      inp.mval V inp.r_ref I.toSet / inp.mval V inp.r_ref inp.W_slot.toSet = gI := by
    rw [← hsv, ← hsv, ← hvI, ref_mval hinp, href, mul_div_assoc, cR_div hinp hr]
  have hgC : inp.mval V i r.v2.lay.S.C0.toSet / inp.mval V i inp.W_slot.toSet -
      inp.mval V inp.r_ref r.v2.lay.S.C0.toSet / inp.mval V inp.r_ref inp.W_slot.toSet = gC := by
    rw [← bVal_eq_r hinp hr.v2, ← bVal_eq_r hinp hr.v2]
  -- the demand is at most `|gI| + |gC|`
  have hdem : pkDem b sv y vI i ≤ |gI| + |gC| := by
    unfold pkDem
    have e : vI / sv i - y * b i = gI - y * gC := by simp only [gI, gC]; ring
    rw [e]
    have h1 : |gI - y * gC| ≤ |gI| + |y * gC| := abs_sub _ _
    have h2 : |y * gC| ≤ |gC| := by
      rw [abs_mul, abs_of_nonneg hy0]
      exact mul_le_of_le_one_left (abs_nonneg _) hy1
    linarith
  have hKt : 0 < OracleDenseF1Transfer.KtaxF k :=
    lt_of_lt_of_le one_pos (KtaxF_ge_one hk1)
  have hbig' : OracleDenseAuditF5.Fm k / (200 * k) / OracleDenseF1Transfer.KtaxF k <
      pkDem b sv y vI i := by
    rw [div_lt_iff₀ hKt]
    unfold PkBig at hbig
    linarith [mul_comm (OracleDenseF1Transfer.KtaxF k) (pkDem b sv y vI i)]
  have hgap := aux_gap hk1
  unfold pkPick
  split_ifs with hle
  · refine ⟨hI.trans hW, ?_⟩
    rw [disc_thr_eq, hgI]
    linarith
  · refine ⟨hW, ?_⟩
    rw [disc_thr_eq, hgC]
    push Not at hle
    linarith

lemma pkPick_disc (b sv : Fin k → ℝ) (C0 I : CakeSlot) (y vI : ℝ) (i : Fin k) :
    ∃ D i₁ i₂, pkPick inp b sv C0 I y vI i = .discrepancy D i₁ i₂ := by
  unfold pkPick
  split_ifs
  · exact ⟨_, _, _, rfl⟩
  · exact ⟨_, _, _, rfl⟩

end PickSem

/-! ## Part 8: What the neutral stage guarantees

`runPackets_spec`: in the neutral regime, the packet stage asks at most `m + k m` queries, and it
returns a verified discrepancy with the guarantee of the audit, packets that passed the test
(`Packets.Valid`), or a failed test whose demand fits the anchor (`PkFail.Valid`).
`runDenseFineNeutral_spec`: the whole stage asks at most `(31/64) levelWorkBudget C_w K j` queries
for `C_w ≥ C_w_fine_prelim`, and every outcome satisfies `NeutralOutcome.Valid`. -/

section NeutralValid

open OracleDenseC2Prelim OracleDensePrelim
open LeanCubic.UpperBound.OracleDenseF1Complete (AuditPost)

variable {n K k : ℕ}

/-- **What the cut and the readings of the packets satisfy**: the packets and the remainder are a
consecutive cut of `C_0` in the reference measure, the reference values are exact, and the
readings are exact. -/
structure PkCut.Valid (V : Fin n → CakeValuation) (inp : EnclosedLevelInput n K k)
    (r : FinePrelimReady n K k) (pk : Packets k r.v2.lay.S.numForeground) : Prop where
  consec : IsConsecutiveShellPartition (Nat.succ_le_succ (Nat.zero_le _)) r.v2.lay.S.C0
    (pkSlots pk.I pk.rem)
  union : ⋃ t, (pkSlots pk.I pk.rem t).toSet = r.v2.lay.S.C0.toSet
  ref_I : ∀ s, (V (refBuyer inp)).val (pk.I s).toSet = yR r s * cR r inp.r_ref
  ref_rem : (V (refBuyer inp)).val pk.rem.toSet = (1 - ∑ s, yR r s) * cR r inp.r_ref
  vals : ∀ i s, pk.vals i s = inp.mval V i (pk.I s).toSet

/-- **What passed packets satisfy**: the cut is valid, and every row values every packet within
`κ c_i` of `y_s c_i`. -/
structure Packets.Valid (V : Fin n → CakeValuation) (inp : EnclosedLevelInput n K k)
    (r : FinePrelimReady n K k) (pk : Packets k r.v2.lay.S.numForeground) : Prop
    extends PkCut.Valid V inp r pk where
  pass : ∀ i s, |pk.vals i s - yR r s * cR r i| ≤ κN (qS k) k * cR r i

/-- **What a failed packet test records**: the cut is valid, row `i` misses `y_s c_i` by more than
`κ c_i` on the packet of pair `s`, and every row's demand on every packet fits the anchor at
`K_tax = N^{1245}`. -/
structure PkFail.Valid (V : Fin n → CakeValuation) (inp : EnclosedLevelInput n K k)
    (r : FinePrelimReady n K k) (f : PkFail k r.v2.lay.S.numForeground) : Prop where
  cut : PkCut.Valid V inp r f.pk
  bad : κN (qS k) k * cR r f.i < |f.pk.vals f.i f.s - yR r f.s * cR r f.i|
  fit : ∀ i s, OracleDenseF1Transfer.KtaxF k *
    pkDem r.v2.lay.S.bVal r.v2.full.sv (yR r s) (f.pk.vals i s) i ≤
      OracleDenseAuditF5.Fm k / (200 * k)

/-- **What the neutral stage guarantees.** -/
def NeutralOutcome.Valid (C_w : ℝ) (j₀ : ℕ) (V : Fin n → CakeValuation)
    (inp : EnclosedLevelInput n K k) {β : Type*} [DecidableEq β] (blk : Fin k → β) :
    NeutralOutcome n K k → Prop
  | .done out => AuditPost C_w V inp blk out
  | .packets r pk => r.Valid j₀ V inp ∧ FineSiteFact inp (.ready r) ∧ RegimeR inp r ∧
      pk.Valid V inp r
  | .whole r f => r.Valid j₀ V inp ∧ FineSiteFact inp (.ready r) ∧ RegimeR inp r ∧
      f.Valid V inp r
  | .other r => r.Valid j₀ V inp ∧ FineSiteFact inp (.ready r) ∧ ¬ RegimeR inp r

variable {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {j₀ : ℕ}
  {r : FinePrelimReady n K k}

/-- `k q ≤ 1/1000`. -/
lemma k_qS_le (hk : 1 ≤ k) : (k : ℝ) * qS k ≤ 1 / 1000 := by
  have h1 : qS k ≤ yp k 1 := yp_anti hk (by norm_num)
  have h2 : yp k 1 = (N_prec k)⁻¹ := by rw [yp_def, pow_one]
  have h3 := OracleDenseAuditF5.k_mul_y hk
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  rw [h2] at h1
  nlinarith

lemma qS_le_one (hk : 1 ≤ k) : qS k ≤ 1 := yp_le_one hk 498

/-- Fine stock has `m = mS` pairs, at most `k`. -/
lemma nf_eq (hr : r.Valid j₀ V inp) (hfine : r.v2.lay.S.kind = .fine) :
    r.v2.lay.S.numForeground = mS inp := by
  have h1 := (hr.v2.stock_valid.hNonemptyCutoff (by rw [hfine]; decide)).2.2.1
  have h2 := hr.v2.P_m
  have h3 := hr.v2.P_m_le
  rw [h1]
  unfold mS
  rw [← h2]
  omega

lemma nf_le (hr : r.Valid j₀ V inp) (hfine : r.v2.lay.S.kind = .fine) :
    r.v2.lay.S.numForeground ≤ k := by
  rw [nf_eq hr hfine]; unfold mS; omega

/-- **The packets take less than `1/4000` of the reserve** in the reference measure:
`∑_s y_s ≤ m q/4 ≤ k q/4`. -/
lemma sum_yR_le (hr : r.Valid j₀ V inp) (hfine : r.v2.lay.S.kind = .fine) (hk : 1 ≤ k) :
    ∑ s, yR r s ≤ (k : ℝ) * (qS k / 4) := by
  have hm : (r.v2.lay.S.numForeground : ℝ) ≤ k := by exact_mod_cast nf_le hr hfine
  calc ∑ s, yR r s ≤ ∑ _s : Fin r.v2.lay.S.numForeground, qS k / 4 :=
        Finset.sum_le_sum fun s _ => (yR_spec hk s).2.1
    _ = (r.v2.lay.S.numForeground : ℝ) * (qS k / 4) := by simp
    _ ≤ (k : ℝ) * (qS k / 4) :=
        mul_le_mul_of_nonneg_right hm (by have := yp_pos hk 498; unfold qS; positivity)

lemma yR_nonneg (hk : 1 ≤ k) (s : Fin r.v2.lay.S.numForeground) : 0 ≤ yR r s := by
  have := (yR_spec (r := r) hk s).1
  have := yp_pos hk 498
  unfold qS at *
  linarith

lemma yR_le_one (hk : 1 ≤ k) (s : Fin r.v2.lay.S.numForeground) : yR r s ≤ 1 := by
  have := (yR_spec (r := r) hk s).2.1
  have := qS_le_one hk
  linarith

/-- **The packet stage.** -/
theorem runPackets_spec {C_w : ℝ} (hinp : inp.Valid j₀ V) (hr : r.Valid j₀ V inp)
    (hsite : FineSiteFact inp (.ready r)) (hreg : RegimeR inp r)
    {β : Type*} [DecidableEq β] (blk : Fin k → β) :
    SpecDep V (fun o q => q ≤ r.v2.lay.S.numForeground + k * r.v2.lay.S.numForeground ∧
        o.Valid C_w j₀ V inp blk)
      (runPackets inp r) := by
  classical
  have hk1 : 1 ≤ k := by have := hinp.two_le_k; omega
  have hfine := hreg.1
  set m := r.v2.lay.S.numForeground with hm
  have hcref : cR r inp.r_ref = (V (refBuyer inp)).val r.v2.lay.S.C0.toSet := by
    rw [cR_eq hinp hr, ref_mval hinp]
  have hc0 : 0 ≤ cR r inp.r_ref := by rw [hcref]; exact CakeValuation.val_nonneg _ _
  have hsumy : ∑ s, yR r s ≤ 1 := by
    have h1 := sum_yR_le hr hfine hk1
    have h2 := k_qS_le hk1
    linarith
  have hnn : ∀ t, 0 ≤ pkTarget (yR r) (cR r inp.r_ref) t := by
    intro t
    induction t using Fin.lastCases with
    | last => simp only [pkTarget, Fin.lastCases_last]; exact mul_nonneg (by linarith) hc0
    | cast s =>
        simp only [pkTarget, Fin.lastCases_castSucc]; exact mul_nonneg (yR_nonneg hk1 s) hc0
  have hsum : ∑ t, pkTarget (yR r) (cR r inp.r_ref) t =
      (V (refBuyer inp)).val r.v2.lay.S.C0.toSet := by
    rw [Fin.sum_univ_castSucc]
    simp only [pkTarget, Fin.lastCases_castSucc, Fin.lastCases_last]
    rw [← Finset.sum_mul, ← hcref]
    ring
  unfold runPackets
  refine (cut_spec V inp (m + 1) _ r.v2.lay.S.C0 _ hnn hsum).bind
    fun pcs q₁ ⟨⟨hcons, hU, hval⟩, hq₁⟩ => ?_
  have hsub : ∀ t, (pcs t).toSet ⊆ r.v2.lay.S.C0.toSet := fun t => by
    rw [← hU]; exact Set.subset_iUnion (fun t => (pcs t).toSet) t
  have hrefI : ∀ s, (V (refBuyer inp)).val (pcs s.castSucc).toSet = yR r s * cR r inp.r_ref :=
    fun s => by rw [hval]; simp [pkTarget]
  refine (SpecDep.of_spec (readPackets_spec inp V fun s => pcs s.castSucc)).map
    fun vals q₂ ⟨hvals, hq₂⟩ => ⟨by omega, ?_⟩
  have hcut : PkCut.Valid V inp r ⟨fun s => pcs s.castSucc, pcs (Fin.last _), vals⟩ :=
    ⟨by rw [pkSlots_eta]; exact hcons, by rw [pkSlots_eta]; exact hU, hrefI,
      by rw [hval]; unfold pkTarget; exact Fin.lastCases_last .., hvals⟩
  split_ifs with h hbig
  · have hs := pkPick_sem (C_w := C_w) hinp hr (hsub _) (hrefI hbig.choose.2) (hvals _ _)
      (yR_nonneg hk1 _) (yR_le_one hk1 _) hbig.choose_spec
    obtain ⟨D, i₁, i₂, he⟩ := pkPick_disc (inp := inp) r.v2.lay.S.bVal r.v2.full.sv r.v2.lay.S.C0
      (pcs hbig.choose.2.castSucc) (yR r hbig.choose.2) (vals hbig.choose.1 hbig.choose.2)
      hbig.choose.1
    show AuditPost C_w V inp blk _
    rw [he] at hs ⊢
    exact auditPost_disc blk hs
  · push Not at hbig
    exact ⟨hr, hsite, hreg, hcut, h.choose_spec, fun i s => not_lt.mp (hbig (i, s))⟩
  · push Not at h
    exact ⟨hr, hsite, hreg, hcut, fun i s => not_lt.mp (h (i, s))⟩

/-- The packet stage fits `(1/64)` of the level budget. -/
lemma pk_cost_le {C_w : ℝ} (hCw : C_w_fine_prelim ≤ C_w) (hinp : inp.Valid j₀ V)
    (hdense : inp.j ≤ GlobalComplexity.levelsH K) (hr : r.Valid j₀ V inp)
    (hfine : r.v2.lay.S.kind = .fine) :
    ((r.v2.lay.S.numForeground + k * r.v2.lay.S.numForeground : ℕ) : ℝ) ≤
      (1 / 64 : ℝ) * levelWorkBudget C_w K inp.j := by
  have hk1 : 1 ≤ k := by have := hinp.two_le_k; omega
  rw [nf_eq hr hfine]
  have hkm := k_mul_mS_le hinp hdense
  have hle : mS inp + k * mS inp ≤ 2 * (k * mS inp) := by nlinarith
  have hle' : ((mS inp + k * mS inp : ℕ) : ℝ) ≤ 2 * ((k * mS inp : ℕ) : ℝ) := by
    exact_mod_cast hle
  have hA0 : 0 ≤ GlobalComplexity.budgetA K (inp.j - 1) := by
    unfold GlobalComplexity.budgetA; positivity
  have hpow : (1 : ℝ) ≤ (128 : ℝ) ^ (inp.j - 1) := one_le_pow₀ (by norm_num)
  have hCw' : (10 ^ 6 : ℝ) ≤ C_w := by unfold C_w_fine_prelim at hCw; exact hCw
  rw [levelWorkBudget_eq_budgetA]
  have h1 : 10 ^ 6 * GlobalComplexity.budgetA K (inp.j - 1) ≤
      C_w * (128 : ℝ) ^ (inp.j - 1) * GlobalComplexity.budgetA K (inp.j - 1) := by
    have : (10 ^ 6 : ℝ) ≤ C_w * (128 : ℝ) ^ (inp.j - 1) := by nlinarith
    exact mul_le_mul_of_nonneg_right this hA0
  nlinarith

/-- **The specification of the neutral stage.** For a valid dense entrance whose joint blocks
are intervals of the stock's order, at most `B_*` of them, the stage asks at most
`(31/64) levelWorkBudget C_w K j` queries for `C_w ≥ C_w_fine_prelim`. Every verified outcome
has the guarantee of the audit (`AuditPost`). A ready hand-off is valid and records its sites. In
the neutral regime it carries passed packets or a failed packet test, and outside it, nothing
more. -/
theorem runDenseFineNeutral_spec {C_w : ℝ} (hCw : C_w_fine_prelim ≤ C_w)
    (hinp : inp.Valid j₀ V) (hdense : inp.j ≤ GlobalComplexity.levelsH K)
    {β : Type*} [DecidableEq β] (blk : Fin k → β)
    (hB : (Finset.univ.image blk).card ≤ OracleDenseH1Recut.Bmax K)
    (hc : OracleDenseBlockPrelim.ContigBlk (blk ∘ (stockOrder k).symm)) :
    SpecDep V (fun o q => (q : ℝ) ≤ (31 / 64 : ℝ) * levelWorkBudget C_w K inp.j ∧
        o.Valid C_w j₀ V inp blk)
      (runDenseFineNeutral inp) := by
  classical
  have hCw0 : 0 ≤ C_w := le_trans C_w_fine_prelim_pos.le hCw
  have hB0 := levelWorkBudget_nonneg hCw0 K inp.j
  unfold runDenseFineNeutral
  refine (runFineNeutralPrelim_spec inp hCw hinp hdense blk hB hc).bind
    fun o q₁ ⟨hq₁, hv, hsite⟩ => ?_
  cases o with
  | done out =>
      refine .pure ⟨?_, hv⟩
      simp only [add_zero]
      linarith
  | ready r =>
      dsimp only
      split_ifs with hreg
      · refine (runPackets_spec (C_w := C_w) hinp hv hsite hreg blk).mono fun o q₂ ⟨hq₂, hvo⟩ =>
          ⟨?_, hvo⟩
        have h1 := pk_cost_le hCw hinp hdense hv hreg.1
        have h2 : (q₂ : ℝ) ≤ ((r.v2.lay.S.numForeground + k * r.v2.lay.S.numForeground : ℕ) : ℝ) := by
          exact_mod_cast hq₂
        push_cast
        linarith
      · refine .pure ⟨?_, hv, hsite, hreg⟩
        simp only [add_zero]
        linarith

end NeutralValid

/-! ## Part 9: Posting the packets (Section F.4)

At a front we post, in row `i`, the larger of `v_i(P_s)` and `v_i(Q_s) + v_i(I_s)`, and at a back
the smaller of the two face values. In each stopped layout the matched holder `h` of the front
takes whichever of `P_s` and `Q_s ⊔ I_s` she values more (`TakesP`). We want this choice to
implement the threshold bit with actual pieces.

* The holder realizes her posted value exactly (`realized_P`, `realized_QI`).
* She takes `P_s` exactly when her bit is `1`, since every packet is worth `y_s c_i` up to `κ c_i`
  and every score misses `y_s` by `α > κ` (`takesP_iff`).
* Every rival receives at most her posted value, and a rival with the other bit loses at least
  `(α - κ) c_i` (`loss_P`, `loss_QI`).
* The physical back holds the other face, which exceeds the posted minimum by at most the
  difference of the faces, so by at most `e_back c_i` at a neutral back (`back_excess`).

These are statements about four numbers, so we prove them first for numbers (`Posting`) and then
for the readings of a ready hand-off with passed packets (`pk_choice`, `pk_rival_loss`,
`pk_back_excess`). -/

section Posting

/-- The posted front value: the larger of `v(P)` and `v(Q) + v(I)`. -/
noncomputable def postFront (vP vQ vI : ℝ) : ℝ := max vP (vQ + vI)

/-- The posted back value: the smaller of the two face values. -/
noncomputable def postBack (vP vQ : ℝ) : ℝ := min vP vQ

/-- The holder takes the single face `P` when it is worth at least `Q ⊔ I` to her. -/
def TakesP (vP vQ vI : ℝ) : Prop := vQ + vI ≤ vP

variable {vP vQ vI c y α κ : ℝ}

lemma realized_P (h : TakesP vP vQ vI) : vP = postFront vP vQ vI := (max_eq_left h).symm

lemma realized_QI (h : ¬ TakesP vP vQ vI) : vQ + vI = postFront vP vQ vI :=
  (max_eq_right (le_of_lt (not_le.mp h))).symm

lemma le_postFront_P : vP ≤ postFront vP vQ vI := le_max_left _ _

lemma le_postFront_QI : vQ + vI ≤ postFront vP vQ vI := le_max_right _ _

/-- **The holder's choice is her threshold bit.** -/
lemma takesP_iff (hc : 0 < c) (hpk : |vI - y * c| ≤ κ * c) (hsep : α ≤ |(vP - vQ) / c - y|)
    (hκα : κ < α) : TakesP vP vQ vI ↔ y < (vP - vQ) / c := by
  set z := (vP - vQ) / c with hz
  have hzc : vP - vQ = z * c := by rw [hz]; field_simp
  have hI := abs_le.mp hpk
  unfold TakesP
  constructor
  · intro h
    have hzκ : (y - κ) * c ≤ z * c := by nlinarith
    have hz' : y - κ ≤ z := le_of_mul_le_mul_right hzκ hc
    rcases le_abs'.mp hsep with h1 | h1
    · linarith
    · linarith
  · intro h
    have h1 : y + α ≤ z := by
      rcases le_abs'.mp hsep with h1 | h1
      · linarith
      · linarith
    have : (y + κ) * c ≤ z * c := mul_le_mul_of_nonneg_right (by linarith) hc.le
    nlinarith

/-- **A rival with bit `0` loses at least `(α - κ) c` on the face `P`.** -/
lemma loss_P (hc : 0 < c) (hpk : |vI - y * c| ≤ κ * c) (hsep : α ≤ |(vP - vQ) / c - y|)
    (hbit : (vP - vQ) / c < y) : vP ≤ postFront vP vQ vI - (α - κ) * c := by
  set z := (vP - vQ) / c with hz
  have hzc : vP - vQ = z * c := by rw [hz]; field_simp
  have hI := abs_le.mp hpk
  have h1 : z ≤ y - α := by
    rcases le_abs'.mp hsep with h1 | h1
    · linarith
    · linarith
  have h2 : z * c ≤ (y - α) * c := mul_le_mul_of_nonneg_right h1 hc.le
  have h3 := le_postFront_QI (vP := vP) (vQ := vQ) (vI := vI)
  nlinarith

/-- **A rival with bit `1` loses at least `(α - κ) c` on `Q ⊔ I`.** -/
lemma loss_QI (hc : 0 < c) (hpk : |vI - y * c| ≤ κ * c) (hsep : α ≤ |(vP - vQ) / c - y|)
    (hbit : y < (vP - vQ) / c) : vQ + vI ≤ postFront vP vQ vI - (α - κ) * c := by
  set z := (vP - vQ) / c with hz
  have hzc : vP - vQ = z * c := by rw [hz]; field_simp
  have hI := abs_le.mp hpk
  have h1 : y + α ≤ z := by
    rcases le_abs'.mp hsep with h1 | h1
    · linarith
    · linarith
  have h2 : (y + α) * c ≤ z * c := mul_le_mul_of_nonneg_right h1 hc.le
  have h3 := le_postFront_P (vP := vP) (vQ := vQ) (vI := vI)
  nlinarith

/-- **The physical back exceeds the posted minimum by at most the difference of the faces.** -/
lemma back_excess {e : ℝ} (h : |vP - vQ| ≤ e * c) :
    max vP vQ - postBack vP vQ ≤ e * c := by
  unfold postBack
  rcases le_total vP vQ with hle | hle
  · rw [max_eq_right hle, min_eq_left hle]
    rw [abs_sub_comm, abs_of_nonneg (by linarith)] at h
    exact h
  · rw [max_eq_left hle, min_eq_right hle]
    rw [abs_of_nonneg (by linarith)] at h
    exact h

/-- **The front debit** of a title in a row: the common extra cap minus the packets posted there.
-/
noncomputable def pkDebit {σ : Type*} (cap : ℝ) (L : Finset σ) (v : σ → ℝ) : ℝ :=
  cap - ∑ s ∈ L, v s

lemma pkDebit_add {σ : Type*} (cap : ℝ) (L : Finset σ) (v : σ → ℝ) :
    (∑ s ∈ L, v s) + pkDebit cap L v = cap := by
  unfold pkDebit; ring

end Posting

/-! ## Part 10: Posting the passed packets of a ready hand-off -/

section PostingR

open OracleDenseC2Prelim OracleDensePrelim

variable {n K k : ℕ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {j₀ : ℕ}
  {r : FinePrelimReady n K k}

/-- Row `i`'s reading of the face `P_s`. -/
noncomputable def vPR (r : FinePrelimReady n K k) (i : Fin k) (s : Fin r.v2.lay.S.numForeground) :
    ℝ :=
  if oriL r.v2.fgRead r.v2.lay.S.fgWitness s then (r.v2.fgRead i s).1 else (r.v2.fgRead i s).2

/-- Row `i`'s reading of the face `Q_s`. -/
noncomputable def vQR (r : FinePrelimReady n K k) (i : Fin k) (s : Fin r.v2.lay.S.numForeground) :
    ℝ :=
  if oriL r.v2.fgRead r.v2.lay.S.fgWitness s then (r.v2.fgRead i s).2 else (r.v2.fgRead i s).1

lemma vPR_eq (hr : r.Valid j₀ V inp) (i : Fin k) (s : Fin r.v2.lay.S.numForeground) :
    vPR r i s = inp.mval V i (faceP r s).toSet := by
  unfold vPR faceP; rw [hr.v2.fgRead_eq]; split_ifs <;> rfl

lemma vQR_eq (hr : r.Valid j₀ V inp) (i : Fin k) (s : Fin r.v2.lay.S.numForeground) :
    vQR r i s = inp.mval V i (faceQ r s).toSet := by
  unfold vQR faceQ; rw [hr.v2.fgRead_eq]; split_ifs <;> rfl

lemma zR_eq_vR (r : FinePrelimReady n K k) (i : Fin k) (s : Fin r.v2.lay.S.numForeground) :
    zR r s i = (vPR r i s - vQR r i s) / cR r i := by
  unfold zR zN zO dO vPR vQR cR
  split_ifs <;> rfl

/-- The common extra cap `k q c_i` of a row. -/
noncomputable def capR (r : FinePrelimReady n K k) (i : Fin k) : ℝ := k * qS k * cR r i

/-- A passed packet is worth at most `(q/4 + κ) c_i`. -/
lemma pk_le (hk : 1 ≤ k) {pk : Packets k r.v2.lay.S.numForeground} (hpk : pk.Valid V inp r)
    (i : Fin k) (s : Fin r.v2.lay.S.numForeground) (hc : 0 ≤ cR r i) :
    pk.vals i s ≤ (qS k / 4 + κN (qS k) k) * cR r i := by
  have h1 := (abs_le.mp (hpk.pass i s)).2
  have h2 := (yR_spec (r := r) hk s).2.1
  nlinarith

lemma κN_le (hk : 1 ≤ k) : κN (qS k) k ≤ qS k / 4 := by
  unfold κN
  have := αN_le (k := k) (yp_pos hk 498).le
  have := yp_pos hk 498
  unfold qS at *
  linarith

/-- **The packets at a title never exceed the common extra cap**, so its front debit is
nonnegative. -/
lemma pkDebit_nonneg (hinp : inp.Valid j₀ V) (hr : r.Valid j₀ V inp)
    (hfine : r.v2.lay.S.kind = .fine) {pk : Packets k r.v2.lay.S.numForeground}
    (hpk : pk.Valid V inp r) (i : Fin k) (L : Finset (Fin r.v2.lay.S.numForeground)) :
    0 ≤ pkDebit (capR r i) L (pk.vals i) := by
  have hk : 1 ≤ k := by have := hinp.two_le_k; omega
  have hc : 0 ≤ cR r i := by rw [cR_eq hinp hr]; exact CakeValuation.val_nonneg _ _
  have hq : 0 < qS k := yp_pos hk 498
  have hκ := κN_le hk
  have hm : (r.v2.lay.S.numForeground : ℝ) ≤ k := by exact_mod_cast nf_le hr hfine
  have hsum : ∑ s ∈ L, pk.vals i s ≤ k * qS k * cR r i := by
    have h0 : ∀ s, 0 ≤ pk.vals i s := fun s => by rw [hpk.vals]; exact CakeValuation.val_nonneg _ _
    calc ∑ s ∈ L, pk.vals i s ≤ ∑ s, pk.vals i s :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ L) fun s _ _ => h0 s
      _ ≤ ∑ _s : Fin r.v2.lay.S.numForeground, (qS k / 4 + κN (qS k) k) * cR r i :=
          Finset.sum_le_sum fun s _ => pk_le hk hpk i s hc
      _ = (r.v2.lay.S.numForeground : ℝ) * ((qS k / 4 + κN (qS k) k) * cR r i) := by simp
      _ ≤ k * ((qS k / 2) * cR r i) := by
          apply mul_le_mul hm _ (mul_nonneg (by linarith [κN_pos (k := k) hq]) hc)
            (Nat.cast_nonneg k)
          apply mul_le_mul_of_nonneg_right _ hc
          linarith
      _ ≤ k * qS k * cR r i := by
          have : (0 : ℝ) ≤ k * qS k := mul_nonneg (Nat.cast_nonneg k) hq.le
          nlinarith
  unfold pkDebit capR
  linarith

/-- **The remainder keeps at least half of every row's reserve**:
`v_i(C_0 ∖ ⋃ I_s) ≥ c_i / 2`. -/
theorem rem_ge_half (hinp : inp.Valid j₀ V) (hr : r.Valid j₀ V inp)
    (hfine : r.v2.lay.S.kind = .fine) {pk : Packets k r.v2.lay.S.numForeground}
    (hpk : pk.Valid V inp r) (i : Fin k) :
    cR r i / 2 ≤ inp.mval V i pk.rem.toSet := by
  have hk : 1 ≤ k := by have := hinp.two_le_k; omega
  have hdisj := hpk.consec.pairwise_disjoint
  have hadd : inp.mval V i r.v2.lay.S.C0.toSet =
      ∑ t, inp.mval V i (pkSlots pk.I pk.rem t).toSet := by
    rw [← hpk.union]
    exact measureReal_iUnion_fintype (μ := (V (inp.reader i)).measure) hdisj
      (fun t => CakeSlot.measurableSet _)
  rw [Fin.sum_univ_castSucc] at hadd
  simp only [pkSlots, Fin.lastCases_castSucc, Fin.lastCases_last] at hadd
  rw [← cR_eq hinp hr] at hadd
  have hc : 0 ≤ cR r i := by rw [cR_eq hinp hr]; exact CakeValuation.val_nonneg _ _
  have hq : 0 < qS k := yp_pos hk 498
  have hκ := κN_le hk
  have hm : (r.v2.lay.S.numForeground : ℝ) ≤ k := by exact_mod_cast nf_le hr hfine
  have hkq := k_qS_le hk
  have hsum : ∑ s, inp.mval V i (pk.I s).toSet ≤ cR r i / 2 := by
    calc ∑ s, inp.mval V i (pk.I s).toSet = ∑ s, pk.vals i s :=
          Finset.sum_congr rfl fun s _ => (hpk.vals i s).symm
      _ ≤ ∑ _s : Fin r.v2.lay.S.numForeground, (qS k / 4 + κN (qS k) k) * cR r i :=
          Finset.sum_le_sum fun s _ => pk_le hk hpk i s hc
      _ = (r.v2.lay.S.numForeground : ℝ) * ((qS k / 4 + κN (qS k) k) * cR r i) := by simp
      _ ≤ k * ((qS k / 2) * cR r i) := by
          apply mul_le_mul hm _ (mul_nonneg (by linarith [κN_pos (k := k) hq]) hc)
            (Nat.cast_nonneg k)
          apply mul_le_mul_of_nonneg_right _ hc
          linarith
      _ ≤ cR r i / 2 := by
          have : (k : ℝ) * (qS k / 2) ≤ 1 / 2 := by nlinarith
          nlinarith
  linarith

variable {pk : Packets k r.v2.lay.S.numForeground}

lemma dN_eq_vR (r : FinePrelimReady n K k) (s : Fin r.v2.lay.S.numForeground) (i : Fin k) :
    dN r.v2.lay.S r.v2.fgRead s i = vPR r i s - vQR r i s := by
  unfold dN dO vPR vQR
  split_ifs <;> rfl

lemma cR_pos (hinp : inp.Valid j₀ V) (hr : r.Valid j₀ V inp) (hb : ∀ i, 0 < r.v2.lay.S.bVal i)
    (i : Fin k) : 0 < cR r i :=
  mul_pos (hb i) (sv_pos hinp hr.v2.sv_eq i)

/-- **The holder's choice at a front is her threshold bit**: she takes `P_s` exactly when her
score is above `y_s`. -/
theorem pk_choice (hinp : inp.Valid j₀ V) (hr : r.Valid j₀ V inp) (hpk : pk.Valid V inp r)
    (hb : ∀ i, 0 < r.v2.lay.S.bVal i) (h : Fin k) (s : Fin r.v2.lay.S.numForeground) :
    TakesP (vPR r h s) (vQR r h s) (pk.vals h s) ↔
      LastScale.thresholdBits (zR r) (yR r) s h = true := by
  have hk : 1 ≤ k := by have := hinp.two_le_k; omega
  have hq := yp_pos hk 498
  have hsep := (yR_spec (r := r) hk s).2.2 h
  rw [zR_eq_vR] at hsep
  rw [takesP_iff (cR_pos hinp hr hb h) (hpk.pass h s) hsep (κN_lt_αN hq)]
  unfold LastScale.thresholdBits
  rw [zR_eq_vR, decide_eq_true_iff]

/-- The value to row `i` of what the holder `h` takes at the front of pair `s`. -/
noncomputable def awardVal (r : FinePrelimReady n K k) (pk : Packets k r.v2.lay.S.numForeground)
    (h i : Fin k) (s : Fin r.v2.lay.S.numForeground) : ℝ := by
  classical
  exact if TakesP (vPR r h s) (vQR r h s) (pk.vals h s) then vPR r i s else vQR r i s + pk.vals i s

/-- The value to row `i` of the face that the holder `h` leaves at the back of pair `s`. -/
noncomputable def backVal (r : FinePrelimReady n K k) (pk : Packets k r.v2.lay.S.numForeground)
    (h i : Fin k) (s : Fin r.v2.lay.S.numForeground) : ℝ := by
  classical
  exact if TakesP (vPR r h s) (vQR r h s) (pk.vals h s) then vQR r i s else vPR r i s

/-- **The holder realizes her posted value exactly.** -/
theorem pk_realized (h : Fin k) (s : Fin r.v2.lay.S.numForeground) :
    awardVal r pk h h s = postFront (vPR r h s) (vQR r h s) (pk.vals h s) := by
  classical
  unfold awardVal
  split_ifs with ht
  · exact realized_P ht
  · exact realized_QI ht

/-- **Every rival receives at most her posted front value.** -/
theorem pk_rival_le (h i : Fin k) (s : Fin r.v2.lay.S.numForeground) :
    awardVal r pk h i s ≤ postFront (vPR r i s) (vQR r i s) (pk.vals i s) := by
  classical
  unfold awardVal
  split_ifs
  · exact le_postFront_P
  · exact le_postFront_QI

/-- **A rival with the other bit loses at least `(α - κ) c_i`.** -/
theorem pk_rival_loss (hinp : inp.Valid j₀ V) (hr : r.Valid j₀ V inp) (hpk : pk.Valid V inp r)
    (hb : ∀ i, 0 < r.v2.lay.S.bVal i) {h i : Fin k} {s : Fin r.v2.lay.S.numForeground}
    (hbit : LastScale.thresholdBits (zR r) (yR r) s i ≠
      LastScale.thresholdBits (zR r) (yR r) s h) :
    awardVal r pk h i s ≤ postFront (vPR r i s) (vQR r i s) (pk.vals i s) -
      (αN (qS k) k - κN (qS k) k) * cR r i := by
  classical
  have hk : 1 ≤ k := by have := hinp.two_le_k; omega
  have hq := yp_pos hk 498
  have hsep := (yR_spec (r := r) hk s).2.2 i
  rw [zR_eq_vR] at hsep
  have hc := cR_pos hinp hr hb i
  have hch := pk_choice hinp hr hpk hb h s
  unfold awardVal
  split_ifs with ht
  · -- the holder took `P_s`, so her bit is `1` and the rival's bit is `0`
    have hbh := hch.mp ht
    have hbi : LastScale.thresholdBits (zR r) (yR r) s i = false := by
      rw [hbh] at hbit; simpa using hbit
    unfold LastScale.thresholdBits at hbi
    rw [zR_eq_vR, decide_eq_false_iff_not, not_lt] at hbi
    have hlt : (vPR r i s - vQR r i s) / cR r i < yR r s := by
      rcases hbi.lt_or_eq with h1 | h1
      · exact h1
      · exfalso
        rw [h1, sub_self, abs_zero] at hsep
        exact absurd hsep (not_le.mpr (αN_pos hq))
    exact loss_P hc (hpk.pass i s) hsep hlt
  · -- the holder took `Q_s ⊔ I_s`, so her bit is `0` and the rival's bit is `1`
    have hbh : LastScale.thresholdBits (zR r) (yR r) s h = false := by
      cases hv : LastScale.thresholdBits (zR r) (yR r) s h
      · rfl
      · exact absurd (hch.mpr hv) ht
    have hbi : LastScale.thresholdBits (zR r) (yR r) s i = true := by
      rw [hbh] at hbit; simpa using hbit
    unfold LastScale.thresholdBits at hbi
    rw [zR_eq_vR, decide_eq_true_iff] at hbi
    exact loss_QI hc (hpk.pass i s) hsep hbi

/-- **Each physical back exceeds its posted minimum by at most `e_back c_i`** for the readers of a
neutral back. -/
theorem pk_back_excess {s : Fin r.v2.lay.S.numForeground} (hs : s ∈ nbR inp r) (h : Fin k)
    {i : Fin k} (hi : i ∈ inp.G.readers (backR inp r s)) :
    backVal r pk h i s - postBack (vPR r i s) (vQR r i s) ≤ eBack k * cR r i := by
  classical
  have hn := backR_neutral hs i hi
  have hd : |vPR r i s - vQR r i s| ≤ eBack k * cR r i := by
    rw [← dN_eq_vR]; exact hn
  have hb : backVal r pk h i s ≤ max (vPR r i s) (vQR r i s) := by
    unfold backVal
    split_ifs
    · exact le_max_right _ _
    · exact le_max_left _ _
  have := back_excess hd
  linarith

end PostingR

/-! ## Part 11: The failed packet test and the small-`E` exits

After a failed packet test the stage keeps the whole reserve `C_0` and no variable placement
(Section F.4). The failed packet has demand above `κ b_i` (`pkFail_dem_gt`), so an exit that
assumes every demand below the fine trigger `2 t_F b_i` cannot be reached (`pkFail_not_small`),
just as after a failed calibration (`OracleDenseFinePrelim.calFailed_not_small`).

The exits that Section F.5 runs on a small held tail are callbacks of a ready hand-off
(`NeutralExits`): an exit with the passed packets, and the fixed exit on the whole reserve. We
want every outcome they return to have the guarantee of the audit within `(5/64)` of the level
budget (`NeutralExits.Valid`). The fixed calibrated exit of `OracleDenseFinePrelim` meets this for
both (`fixedExits_valid`), and `exitOf_spec` dispatches every ready outcome to its exit. -/

section Exits

open OracleDenseC2Prelim OracleDensePrelim
open LeanCubic.UpperBound.OracleDenseProp334 (PlOutcome)
open LeanCubic.UpperBound.OracleDenseF1Complete (AuditPost)

variable {n K k : ℕ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {j₀ : ℕ}
  {r : FinePrelimReady n K k}

/-- The fine trigger `t_F = x^16 = N^{-1328}` (Section G.4). -/
noncomputable def tF (k : ℕ) : ℝ := yp k 1328

/-- `2 t_F ≤ κ`: the packet tolerance is far above the fine trigger. -/
lemma two_tF_le_κ (hk : 1 ≤ k) : 2 * tF k ≤ κN (qS k) k := by
  have e : tF k = yp k 1 * yp k 1327 := by unfold tF; rw [← yp_add]
  have h1 : yp k 1 = (N_prec k)⁻¹ := by rw [yp_def, pow_one]
  have h2 := OracleDenseAuditF5.k_mul_y hk
  have h3 := c_yp_le hk (show 498 < 1327 by norm_num) (show (6 / 5 : ℝ) ≤ 1000 by norm_num)
  have h4 := yp_pos hk 1327
  have h5 := yp_pos hk 1
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hky : ((k : ℝ) + 1) * yp k 1 ≤ 2 / 1000 := by rw [h1]; rw [h1] at h5; nlinarith
  unfold κN αN
  rw [e, div_div, le_div_iff₀ (by positivity)]
  unfold qS
  nlinarith

/-- **A failed packet has demand above `κ b_i`.** -/
theorem pkFail_dem_gt (hinp : inp.Valid j₀ V) (hr : r.Valid j₀ V inp)
    {f : PkFail k r.v2.lay.S.numForeground} (hf : f.Valid V inp r) :
    κN (qS k) k * r.v2.lay.S.bVal f.i <
      pkDem r.v2.lay.S.bVal r.v2.full.sv (yR r f.s) (f.pk.vals f.i f.s) f.i := by
  have hsv := sv_pos hinp hr.v2.sv_eq f.i
  have hbad := hf.bad
  unfold cR cRow at hbad
  unfold pkDem
  rw [show f.pk.vals f.i f.s / r.v2.full.sv f.i - yR r f.s * r.v2.lay.S.bVal f.i =
      (f.pk.vals f.i f.s - yR r f.s * (r.v2.lay.S.bVal f.i * r.v2.full.sv f.i)) /
        r.v2.full.sv f.i by
    field_simp, abs_div, abs_of_pos hsv, lt_div_iff₀ hsv]
  linarith

/-- **An exit that assumes the demand below `2 t_F b_i` cannot be reached** after a failed packet
test. -/
theorem pkFail_not_small (hinp : inp.Valid j₀ V) (hr : r.Valid j₀ V inp)
    {f : PkFail k r.v2.lay.S.numForeground} (hf : f.Valid V inp r) :
    ¬ pkDem r.v2.lay.S.bVal r.v2.full.sv (yR r f.s) (f.pk.vals f.i f.s) f.i ≤
      2 * tF k * r.v2.lay.S.bVal f.i := by
  intro h
  have hk : 1 ≤ k := by have := hinp.two_le_k; omega
  have h1 := pkFail_dem_gt hinp hr hf
  have h2 := two_tF_le_κ hk
  have hb : 0 ≤ r.v2.lay.S.bVal f.i := by
    rw [bVal_eq_r hinp hr.v2]
    exact div_nonneg (CakeValuation.val_nonneg _ _) (hinp.mval_pos _).le
  nlinarith

/-- **The small-`E` exits of a ready hand-off** (Section F.5): the calibrated exit with passed
packets, and the fixed exit on the whole reserve. -/
structure NeutralExits (n K k : ℕ) where
  pkExit : (r : FinePrelimReady n K k) → Packets k r.v2.lay.S.numForeground →
    CalExitIn n K k → RWTree n (PlOutcome k)
  wholeExit : FinePrelimReady n K k → CalExitIn n K k → RWTree n (PlOutcome k)

/-- The guarantee we want of an exit: at most `(5/64) levelWorkBudget C_w K j` queries, and the
guarantee of the audit on every verified outcome. -/
def ExitPost (C_w : ℝ) (V : Fin n → CakeValuation) (inp : EnclosedLevelInput n K k)
    {β : Type*} [DecidableEq β] (blk : Fin k → β) (o : PlOutcome k) (q : ℕ) : Prop :=
  (q : ℝ) ≤ (5 / 64 : ℝ) * levelWorkBudget C_w K inp.j ∧
    ∀ out, o = .done out → AuditPost C_w V inp blk out

/-- **What the exits guarantee** on the hand-offs of the neutral stage and the inputs of
Section F.5. -/
structure NeutralExits.Valid (E : NeutralExits n K k) (C_w : ℝ) (j₀ : ℕ)
    (V : Fin n → CakeValuation) (inp : EnclosedLevelInput n K k) {β : Type*} [DecidableEq β]
    (blk : Fin k → β) : Prop where
  pk : ∀ (r : FinePrelimReady n K k) (pk : Packets k r.v2.lay.S.numForeground)
    (X : CalExitIn n K k), r.Valid j₀ V inp → RegimeR inp r → pk.Valid V inp r →
    X.Valid C_w j₀ V inp blk r → SpecDep V (ExitPost C_w V inp blk) (E.pkExit r pk X)
  whole : ∀ (r : FinePrelimReady n K k) (X : CalExitIn n K k), r.Valid j₀ V inp →
    X.Valid C_w j₀ V inp blk r → SpecDep V (ExitPost C_w V inp blk) (E.wholeExit r X)

variable (inp) in
/-- **The fixed exits**: the calibrated exit of `OracleDenseFinePrelim` on the whole reserve, with
the arms at their sites. -/
noncomputable def fixedExits : NeutralExits n K k where
  pkExit r _ X := runCalibratedExit inp r X
  wholeExit r X := runCalibratedExit inp r X

/-- **The fixed exits are valid.** -/
theorem fixedExits_valid {C_w : ℝ} (hCw : C_w_fine_prelim ≤ C_w) (hinp : inp.Valid j₀ V)
    (hdense : inp.j ≤ GlobalComplexity.levelsH K)
    {β : Type*} [DecidableEq β] {blk : Fin k → β}
    (hB : (Finset.univ.image blk).card ≤ OracleDenseH1Recut.Bmax K)
    (hc : OracleDenseBlockPrelim.ContigBlk (blk ∘ (stockOrder k).symm)) :
    (fixedExits inp).Valid C_w j₀ V inp blk where
  pk _r _ _X hr _ _ hX := (runCalibratedExit_spec hCw hinp hdense hB hc hr hX).mono
    fun _ _ ⟨hq, hpost, _⟩ => ⟨hq, hpost⟩
  whole _r _X hr hX := (runCalibratedExit_spec hCw hinp hdense hB hc hr hX).mono
    fun _ _ ⟨hq, hpost, _⟩ => ⟨hq, hpost⟩

/-- The ready hand-off of an outcome of the neutral stage. -/
def NeutralOutcome.ready? : NeutralOutcome n K k → Option (FinePrelimReady n K k)
  | .done _ => none
  | .packets r _ => some r
  | .whole r _ => some r
  | .other r => some r

/-- **The exit of an outcome**: the packet exit with passed packets, and the fixed exit on the
whole reserve otherwise. A verified outcome needs no exit. -/
def NeutralOutcome.exitOf (E : NeutralExits n K k) :
    NeutralOutcome n K k → CalExitIn n K k → RWTree n (PlOutcome k)
  | .done _ => fun _ => .pure .declined
  | .packets r pk => E.pkExit r pk
  | .whole r _ => E.wholeExit r
  | .other r => E.wholeExit r

/-- **Every exit of a valid outcome meets the guarantee of the audit within budget.** -/
theorem exitOf_spec {C_w : ℝ} {β : Type*} [DecidableEq β] {blk : Fin k → β}
    {E : NeutralExits n K k} (hE : E.Valid C_w j₀ V inp blk) {o : NeutralOutcome n K k}
    (ho : o.Valid C_w j₀ V inp blk) (hCw : 0 ≤ C_w) {X : CalExitIn n K k}
    (hX : ∀ r, o.ready? = some r → X.Valid C_w j₀ V inp blk r) :
    SpecDep V (ExitPost C_w V inp blk) (o.exitOf E X) := by
  cases o with
  | done out =>
      refine .pure ⟨?_, fun _ h => by cases h⟩
      have := levelWorkBudget_nonneg hCw K inp.j
      simp only [Nat.cast_zero]
      positivity
  | packets r pk => exact hE.pk r pk X ho.1 ho.2.2.1 ho.2.2.2 (hX r rfl)
  | whole r f => exact hE.whole r X ho.1 (hX r rfl)
  | other r => exact hE.whole r X ho.1 (hX r rfl)

end Exits

/-! ## Part 12: The fronts that split are public

Lemma C.1 places pair `s` at a title where two readers that agree on the earlier pairs placed
there differ on their bit for `s`, whenever such a title exists (`chooseFronts_splits`, a copy of
the private specification of `chooseFrontsWithFallback` in `CyclePacking`). Bits are constant on
the incoming classes, so such a front is public (`frontR_public`). In an enclosed call
`ActivePublicNotRetained` charges the deletions at public fronts. -/

section SplitFronts

variable {Buyer Title : Type*}

lemma cfPrefix_castLE [Fintype Buyer] [DecidableEq Buyer] [DecidableEq Title]
    (G : BipOpenGraph Buyer Title) {m : ℕ} (bits : Fin m → Buyer → Bool)
    (fallback : Fin m → Title) :
    ∀ {k n : ℕ} (hkn : k ≤ n) (hnm : n ≤ m) (r : Fin k),
      chooseFrontsPrefix G bits fallback k (hkn.trans hnm) r =
        chooseFrontsPrefix G bits fallback n hnm (r.castLE hkn) := by
  intro k n hkn
  induction hkn with
  | refl =>
      intro hnm r
      rfl
  | @step n' hkn' ih =>
      intro hnm r
      rw [ih (Nat.le_of_succ_le hnm) r]
      have hlt : (r.castLE (Nat.le_succ_of_le hkn')).val < n' := r.isLt.trans_le hkn'
      conv_rhs => unfold chooseFrontsPrefix
      simp only [hlt, ↓reduceDIte]
      rfl

/-- **Lemma C.1 places a pair at a splitting title whenever one exists.** -/
theorem chooseFronts_splits [Fintype Buyer] [DecidableEq Buyer] [DecidableEq Title]
    (G : BipOpenGraph Buyer Title) {m : ℕ} (bits : Fin m → Buyer → Bool)
    (fallback : Fin m → Title) (s : Fin m) :
    let front := chooseFrontsWithFallback G bits fallback
    let splits (l : Title) : Prop :=
      ∃ i₁ ∈ G.readers l, ∃ i₂ ∈ G.readers l,
        (∀ q : Fin m, q.val < s.val → front q = l → bits q i₁ = bits q i₂) ∧
        bits s i₁ ≠ bits s i₂
    (∃ l : Title, splits l) → splits (front s) := by
  rcases s with ⟨k, hk⟩
  intro front splits hex
  have hfront_eq :
      front ⟨k, hk⟩ =
        chooseFrontsPrefix G bits fallback (k + 1) hk (Fin.last k) := by
    dsimp [front, chooseFrontsWithFallback]
    have h := cfPrefix_castLE G bits fallback hk le_rfl (Fin.last k)
    exact h.symm
  have hprev_eq : ∀ q : Fin k,
      chooseFrontsPrefix G bits fallback k (Nat.le_of_succ_le hk) q =
        front (q.castLE (Nat.le_of_succ_le hk)) := by
    intro q
    exact cfPrefix_castLE G bits fallback (Nat.le_of_succ_le hk) le_rfl q
  have hiff : ∀ l : Title,
      (∃ i₁ ∈ G.readers l, ∃ i₂ ∈ G.readers l,
        (∀ q : Fin k,
          chooseFrontsPrefix G bits fallback k (Nat.le_of_succ_le hk) q = l →
          bits (q.castLE (Nat.le_of_succ_le hk)) i₁ =
            bits (q.castLE (Nat.le_of_succ_le hk)) i₂) ∧
        bits ⟨k, hk⟩ i₁ ≠ bits ⟨k, hk⟩ i₂) ↔ splits l := by
    intro l
    dsimp [splits]
    refine exists_congr fun i₁ => and_congr_right fun _ =>
      exists_congr fun i₂ => and_congr_right fun _ => and_congr_left fun _ => ?_
    constructor
    · intro h q hq hfl
      let q' : Fin k := ⟨q.val, hq⟩
      have hq_eq : q'.castLE (Nat.le_of_succ_le hk) = q := Fin.ext rfl
      have hprev_l : chooseFrontsPrefix G bits fallback k (Nat.le_of_succ_le hk) q' = l := by
        rw [hprev_eq q', hq_eq, hfl]
      simpa [hq_eq] using h q' hprev_l
    · intro h q hprev_l
      rw [hprev_eq q] at hprev_l
      exact h (q.castLE (Nat.le_of_succ_le hk)) q.isLt hprev_l
  have hex' : ∃ l : Title,
      ∃ i₁ ∈ G.readers l, ∃ i₂ ∈ G.readers l,
        (∀ q : Fin k,
          chooseFrontsPrefix G bits fallback k (Nat.le_of_succ_le hk) q = l →
          bits (q.castLE (Nat.le_of_succ_le hk)) i₁ =
            bits (q.castLE (Nat.le_of_succ_le hk)) i₂) ∧
        bits ⟨k, hk⟩ i₁ ≠ bits ⟨k, hk⟩ i₂ := by
    rcases hex with ⟨l, hl⟩
    exact ⟨l, (hiff l).mpr hl⟩
  rw [hfront_eq]
  unfold chooseFrontsPrefix
  classical
  simp only [Fin.val_last, lt_self_iff_false, hex', ↓reduceDIte]
  exact (hiff _).mp (Classical.choose_spec hex')

end SplitFronts

section FrontPublic

variable {n K k : ℕ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {j₀ : ℕ}
  {r : FinePrelimReady n K k}

/-- **A front is public whenever some title splits its pair.** If some title has two readers
that agree on the earlier pairs placed there and differ on their bit for pair `s`, the front of
`s` has two readers with different bits, so it is not private to an incoming class. -/
theorem frontR_public (hinp : inp.Valid j₀ V) (hr : r.Valid j₀ V inp) (hk : 1 ≤ k)
    (s : Fin r.v2.lay.S.numForeground)
    (hex : ∃ l, ∃ i₁ ∈ inp.G.readers l, ∃ i₂ ∈ inp.G.readers l,
      (∀ q : Fin r.v2.lay.S.numForeground, q.val < s.val → frontR inp hk r q = l →
        fBits inp r.v2.lay.S r.v2.full.sv r.v2.fgRead q i₁ =
          fBits inp r.v2.lay.S r.v2.full.sv r.v2.fgRead q i₂) ∧
      fBits inp r.v2.lay.S r.v2.full.sv r.v2.fgRead s i₁ ≠
        fBits inp r.v2.lay.S r.v2.full.sv r.v2.fgRead s i₂) :
    ¬ inp.IsPrivateTitle (frontR inp hk r s) := by
  obtain ⟨i₁, h₁, i₂, h₂, -, hne⟩ := chooseFronts_splits inp.G
    (fBits inp r.v2.lay.S r.v2.full.sv r.v2.fgRead)
    (fun s => otherT hk (backN inp r.v2.lay.S r.v2.full.sv r.v2.fgRead s)) s hex
  exact mixed_public hinp hr h₁ h₂ hne

end FrontPublic

end LeanCubic.UpperBound.OracleDenseFineNeutral
