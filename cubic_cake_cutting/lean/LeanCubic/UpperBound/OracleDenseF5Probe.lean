import LeanCubic.UpperBound.OracleDenseHandOff
import LeanCubic.UpperBound.OracleEncBotDebitLay

/-!
# Section F.5 on recut grants: the probe of the rows' comparisons

`OracleDenseF1Complete` hands the recut grants of a stopped dense pair to Section F.5 when neither
lift and neither restoration returned an outcome. Section F.5 then needs, for every row, a demand
that measures how far the call's comparisons stray from what the children's accounts promise, and a
signed witness for each positive demand: a slot `X` of a child's slot `W_a` and a slot `Y` of its
spare host that the child reader of the row values equally, but the row does not. This module
builds this probe (`runF5RecutProbe`) and proves its guarantee (`runF5RecutProbe_spec`): within
`(5/64)` of the level budget, it returns a verified discrepancy, or the demands and witnesses with
`RecutProbeRes.Valid`.

## The idea

In row `i` of layout `a`, the comparison of a title `l` against the matched title of the last
child's account is a signed comparison of pieces of `W_a`. Two plain lists, the debit intervals and
the recut grants of the two titles, enter with weights `±1`, and each held slot enters with a
fractional coefficient (the account's tolerance and refund rates). The child reader values this
comparison at most `0` (`child_signed`), and the row's excess over the child's tolerance and the
compression error `b_i` is at most the row's value of it (`call_signed`). We want a pair of equal child-reader value that witnesses the
excess. For the plain lists, the two orders disagree, so Lemma A.4 aligns them into such a pair
on `W_a` and its spare host (`OracleEncBotDebitLay.auditE`). For a fractional coefficient we bisect
the held slot in the child reader's measure (`dyad`): each halving is a pair of equal value, and in
the row's measure the bisection strays from the fraction only by the gaps of these pairs and its
last piece. So the excess beyond the last pieces is covered by the better of the two witnesses
(`rowWit_spec`).

## What the module proves

1. *The bisection* (Parts 1 and 2). `dyad_spec`: `s` cuts approximate `c` times a slot, exactly in
   the child reader and up to the gaps of the halving pairs and `2^{-s}` of the slot in every
   measure. We take `s = 124 (⌊log₂ N⌋ + 1)`, so that `2^{-s} ≤ ξ N^{-84}` with `ξ = N^{-40}`.
2. *The witness of a signed comparison* (Part 3). `rowWit_spec`: if the child reader values the
   comparison at most `0`, the row's excess beyond `2^{-s} ν(E)` is at most `rowMult` times the gap
   of a pair on `W_a` and the spare host.
3. *A row's comparison* (Part 4). `lastHeld_facts`, `child_signed`, `call_signed`, and `child_clip`
   (a matched debit is worth at most `2 μ(W_a)` to the child reader), for all four kinds of last
   outcome.
4. *The open stages* (Parts 5 and 6). Each row's open demand is its larger excess over the child's
   tolerance, the slack `ξ` and `b_i`, read exactly. A clipped matched debit is a discrepancy
   (`clipStep_spec`), and a positive demand gets a witness that covers it with the multiplier
   `N^4` (`rowStep_spec`, `rowMult_le_Cprobe`).
5. *The cost* (Parts 7 and 9). The bisections add a logarithmic factor, which fits the budget since
   `k (divSlotCap K (j + 1) + 1) (s + 1) ≤ 16384000 A_{j-1}` (`k_held_depth_le`). The other readings
   cost `O(A_{j-1})` under the extended fragmentation invariant.
6. *The guards* (Part 8). In the child's model, every pruned comparison trails a title of the kept
   graph by `γ - u` times the held chart (`child_guard`, `acct_guard`). In one row per layout, the
   first whose guard excess is significant, the probe witnesses this excess
   (`guardStage_spec`).
7. *The guarantee* (Part 10). `RecutProbeRes.Valid`: the demands are nonnegative and fit
   `F σ_i(W) / (200 k)` after the tax `N^{1245}`; a positive demand has a witness that covers it with
   the multiplier `N^4`; every row's shortfall on the intact grants is at most
   `(β + ξ) EffVal + b_i + D_i`; no matched debit is clipped; and a failed restoration has a
   significant demand (`no_sig_keepFails`, from `keepOK_of_small` and `guard_sig`).

## Where this departs from the prompt

* *The shortfall bound has the slack `ξ = N^{-40}`.* A fractional coefficient cannot be transferred
  exactly by pairs, since the last piece of a bisection is not witnessed. Lemma F.1 of the paper
  loses `ξ v(E)` for the same reason. The slack fits `ε_g / 2` in the checks of the restoration.
* *The multiplier of a witness is `N^4`, not `6400 (k + 4)`.* Lemma A.4 aligns two lists of `t`
  pieces with the loss `2 (6 t + 4)`, and `t` grows with the recut grants of the two titles, which
  are bounded only by `21100 A_{j-1}`. The bisection pairs add `64` each. The fit of a demand still
  leaves a gap far above `N^{-18000}` (`fit_gap`).
* *The single-slot shortcut of the prompt does not hold.* `transferSignedComparison` on a slot with
  its complement as regions needs `log(1/ξ)` levels of bisection, and its specification does not
  say where the pairs lie, so the spare-host separation of Lemma A.4 cannot follow it. A
  discrepancy measured against `inp.W_slot` cannot be witnessed by a pair at all: if the row is
  proportional to the child reader on `W_a` and the spare host, every pair of equal child-reader
  value has equal value for the row. So we align the plain lists exactly and bisect only the held
  slots, in the child reader's own units.
* *The cost has a logarithmic factor*, from the bisections. `C_w_f5_probe = 6 · 10^{10}`.
* *`pktErr` is not used.* The parent tables already carry the one-sided compression error
  `b_i = st.bErr i`, and every other step of the transfer is exact.
* *`no_sig_keepFails` needs `KeepFails` and a guard stage.* An account does not record which title
  guards a pruned comparison, so in one row per layout the probe reads the child reader's scores of
  the titles of the kept graph and compares the child reader's best one (`bestTitle`). The demand
  of that row also counts its guard excess.
* *The hypotheses are bundled in `ProbeHyp`*, and the result has the extra field `unclipped`.
-/


namespace LeanCubic.UpperBound.OracleDenseF5Probe

open LeanCubic.UpperBound
open LeanCubic.UpperBound.TrialToolkit
open LeanCubic.UpperBound.OracleDenseTypes
open LeanCubic.UpperBound.OracleDenseAuditF5
open LeanCubic.UpperBound.OracleDenseAuditG3
open LeanCubic.UpperBound.OracleDenseG3Restore
open LeanCubic.UpperBound.OracleDenseG3F5Bridge
open LeanCubic.UpperBound.OracleDenseH1Recut
open LeanCubic.UpperBound.OracleDenseBlockPrelim
open LeanCubic.UpperBound.OracleDenseF1Transfer
open LeanCubic.UpperBound.OracleDenseF1Complete
open LeanCubic.UpperBound.OracleDenseHandOff
open Set MeasureTheory
open scoped BigOperators

/-! ## Part 1: The depth of the bisection and the slack of the transfer

A held slot enters a row's comparison with a fractional coefficient, such as the tolerance `β` of
the child's account. We transfer such a fraction by bisecting the slot `s` times in the child
reader's measure. The last piece is worth `2^{-s}` of the slot, and we choose `s` so that it fits
the slack `ξ = N^{-40}` of the transfer even after dividing by the residual floor `N^{-84}`. -/

section Depth

variable {k : ℕ}

/-- Depth of the bisection: `s = 124 (⌊log₂ N⌋ + 1)`, so that `2^{-s} ≤ N^{-124}`. -/
noncomputable def depthS (k : ℕ) : ℕ := 124 * (Nat.log 2 (1000 * k) + 1)

/-- The slack `ξ = N^{-40}` of the transfer, in units of the effective value of the held chart. -/
noncomputable def xiTol (k : ℕ) : ℝ := ypow k 40

lemma xiTol_pos (hk : 1 ≤ k) : 0 < xiTol k := ypow_pos hk 40

lemma pow_le_pow_aux {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (m : ℕ) : x ^ m ≤ y ^ m :=
  pow_le_pow_left₀ hx hxy m

/-- `2^{-s} ≤ N^{-124}`. -/
lemma half_pow_depthS_le (hk : 1 ≤ k) : (1 / 2 : ℝ) ^ depthS k ≤ ypow k 124 := by
  have hL := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) (1000 * k)
  set L := Nat.log 2 (1000 * k)
  have hR : N_prec k ≤ (2 : ℝ) ^ (L + 1) := by
    unfold N_prec
    have : ((1000 * k : ℕ) : ℝ) ≤ ((2 ^ (L + 1) : ℕ) : ℝ) := by exact_mod_cast hL.le
    push_cast at this
    exact this
  have hpos : 0 < N_prec k := lt_of_lt_of_le (by norm_num) (N_prec_ge hk)
  have h1 : (1 / 2 : ℝ) ^ (L + 1) ≤ (N_prec k)⁻¹ := by
    rw [one_div, inv_pow]
    exact inv_anti₀ hpos hR
  unfold depthS
  rw [pow_mul', ← ypow_def]
  exact pow_le_pow_aux (by positivity) h1 124

/-- The bisection's last piece fits the slack after the residual floor:
`2^{-s} ≤ ξ N^{-84}`. -/
lemma half_pow_depthS_le_xi (hk : 1 ≤ k) :
    (1 / 2 : ℝ) ^ depthS k ≤ xiTol k * ypow k 84 := by
  unfold xiTol
  rw [← ypow_add' k (rfl : 40 + 84 = 124)]
  exact half_pow_depthS_le hk

end Depth

/-! ## Part 2: Bisecting a held slot

To transfer `c` times a slot `T` from the child reader `μ` to a row's measure `ν`, we halve `T` in
`μ` and keep the half on the side of the binary digits of `c`, `s` times
(`dyad`). The pieces kept so far form a list `lo` with `μ(lo) + c_s μ(top) = c μ(T)`, where `top` is
the current half and `c_s ∈ [0, 1]`. Each halving `T = A ∪ B` costs one cut, and it is the only
place where `ν` can stray from `c ν(T)`: the error of a step is at most `|ν(A) - ν(B)|`, the gap of
a pair of equal `μ`-value. So in every measure `ν`, the list `lo` is worth `c ν(T)` up to the gaps
of the `s` pairs and the last piece `top` (`DyadOK`). -/

section Dyad

variable {n : ℕ}

/-- Sum of the gaps of a list of pairs in a measure. -/
noncomputable def pgap (v : CakeValuation) (ps : List (CakeSlot × CakeSlot)) : ℝ :=
  (ps.map fun p => |v.val p.1.toSet - v.val p.2.toSet|).sum

lemma pgap_nonneg (v : CakeValuation) (ps : List (CakeSlot × CakeSlot)) : 0 ≤ pgap v ps :=
  List.sum_nonneg fun x hx => by
    obtain ⟨p, -, rfl⟩ := List.mem_map.mp hx
    exact abs_nonneg _

@[simp] lemma pgap_nil (v : CakeValuation) : pgap v [] = 0 := rfl

lemma pgap_cons (v : CakeValuation) (p : CakeSlot × CakeSlot) (ps : List (CakeSlot × CakeSlot)) :
    pgap v (p :: ps) = |v.val p.1.toSet - v.val p.2.toSet| + pgap v ps := by
  simp [pgap]

lemma pgap_append (v : CakeValuation) (ps qs : List (CakeSlot × CakeSlot)) :
    pgap v (ps ++ qs) = pgap v ps + pgap v qs := by
  simp [pgap]

/-- A sum of gaps is at most the number of pairs times the largest gap. -/
lemma pgap_le_length {v : CakeValuation} {ps : List (CakeSlot × CakeSlot)} {d : ℝ}
    (h : ∀ p ∈ ps, |v.val p.1.toSet - v.val p.2.toSet| ≤ d) : pgap v ps ≤ ps.length * d := by
  unfold pgap
  have := List.sum_le_length_nsmul (ps.map fun p => |v.val p.1.toSet - v.val p.2.toSet|) d
    (fun x hx => by obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx; exact h p hp)
  simpa using this

/-- **One bisection path of the slot `T`**, of value `m` in the measure of `r`, approximating the
fraction `c` of it. Returns the kept pieces `lo`, the last half `top`, and the halving pairs. -/
noncomputable def dyad (r : Fin n) : ℕ → CakeSlot → ℝ → ℝ →
    RWTree n (List CakeSlot × CakeSlot × List (CakeSlot × CakeSlot))
  | 0, T, _, _ => .pure ([], T, [])
  | s + 1, T, m, c =>
      (OracleDenseStockPrelim.cutPrefix r T (m / 2)).bind fun A =>
        if 1 / 2 ≤ c then
          (dyad r s (T.suffixAt A.rightEnd) (m / 2) (2 * c - 1)).map fun d =>
            (A :: d.1, d.2.1, (A, T.suffixAt A.rightEnd) :: d.2.2)
        else
          (dyad r s A (m / 2) (2 * c)).map fun d =>
            (d.1, d.2.1, (A, T.suffixAt A.rightEnd) :: d.2.2)

/-- What a bisection path guarantees: the pieces lie in `T`, the pairs have equal `μ`-value, and in
every measure `ν` the kept pieces are worth `c ν(T)` up to the gaps of the pairs and the last
piece, which is worth at most `2^{-s} ν(T)` up to the gaps. -/
structure DyadOK (μ : CakeValuation) (s : ℕ) (T : CakeSlot) (c : ℝ)
    (d : List CakeSlot × CakeSlot × List (CakeSlot × CakeSlot)) : Prop where
  lo_sub : ∀ S ∈ d.1, S.toSet ⊆ T.toSet
  top_sub : d.2.1.toSet ⊆ T.toSet
  pairs_sub : ∀ p ∈ d.2.2, p.1.toSet ⊆ T.toSet ∧ p.2.toSet ⊆ T.toSet
  pairs_eq : ∀ p ∈ d.2.2, μ.val p.1.toSet = μ.val p.2.toSet
  lo_len : d.1.length ≤ s
  pairs_len : d.2.2.length = s
  frac : ∃ cs : ℝ, 0 ≤ cs ∧ cs ≤ 1 ∧ listVal μ d.1 + cs * μ.val d.2.1.toSet = c * μ.val T.toSet ∧
    ∀ v : CakeValuation,
      |listVal v d.1 + cs * v.val d.2.1.toSet - c * v.val T.toSet| ≤ pgap v d.2.2 ∧
      v.val d.2.1.toSet ≤ (1 / 2) ^ s * v.val T.toSet + pgap v d.2.2

/-- A prefix and the rest of a slot partition it. -/
lemma prefix_split {T A : CakeSlot} (h : OracleDenseStockPrelim.IsPrefix T A) :
    A.toSet ∪ (T.suffixAt A.rightEnd).toSet = T.toSet ∧
      Disjoint A.toSet (T.suffixAt A.rightEnd).toSet := by
  have hl : T.leftEnd ≤ A.rightEnd := h.left ▸ A.hLe
  have hA : A.toSet = (T.prefixAt A.rightEnd).toSet := by
    simp only [CakeSlot.toSet, CakeSlot.prefixAt, T.clamp_eq_of_mem hl h.right_le, h.left]
  rw [hA]
  exact ⟨T.prefixAt_union_suffixAt _, T.disjoint_prefixAt_suffixAt _⟩

lemma val_split (v : CakeValuation) {T A : CakeSlot} (h : OracleDenseStockPrelim.IsPrefix T A) :
    v.val T.toSet = v.val A.toSet + v.val (T.suffixAt A.rightEnd).toSet := by
  obtain ⟨hu, hd⟩ := prefix_split h
  rw [← hu, v.val_union_disjoint hd (CakeSlot.measurableSet _)]

/-- The step of the induction for a halving, in one measure: if the halves of `T` are `A` and `B`,
the error of the path changes by at most the gap of the pair. -/
lemma dyad_step_val {vA vB vT X lo top cs c c' s0 p : ℝ} (hT : vT = vA + vB)
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (hs0 : 0 ≤ s0) (hs1 : s0 ≤ 1 / 2)
    (hcase : (X = vA + lo ∧ c' = 2 * c - 1 ∧ (|lo + cs * top - c' * vB| ≤ p ∧
        top ≤ (2 * s0) * vB + p)) ∨
      (X = lo ∧ c' = 2 * c ∧ (|lo + cs * top - c' * vA| ≤ p ∧ top ≤ (2 * s0) * vA + p))) :
    |X + cs * top - c * vT| ≤ |vA - vB| + p ∧ top ≤ s0 * vT + (|vA - vB| + p) := by
  rcases hcase with ⟨hX, hc', h1, h2⟩ | ⟨hX, hc', h1, h2⟩
  · subst hc'
    rw [hX]
    have e : vA + lo + cs * top - c * vT = (lo + cs * top - (2 * c - 1) * vB) + (1 - c) * (vA - vB) := by
      rw [hT]; ring
    refine ⟨?_, ?_⟩
    · rw [e]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ 1 - c)]
      have : (1 - c) * |vA - vB| ≤ |vA - vB| :=
        mul_le_of_le_one_left (abs_nonneg _) (by linarith)
      linarith
    · have hab := le_abs_self (vB - vA)
      rw [abs_sub_comm] at hab
      have : 2 * s0 * vB ≤ s0 * vT + |vA - vB| := by
        rw [hT]
        have h3 : s0 * (vB - vA) ≤ (1 / 2) * |vA - vB| :=
          (mul_le_mul_of_nonneg_left hab hs0).trans (by nlinarith [abs_nonneg (vA - vB)])
        nlinarith [abs_nonneg (vA - vB)]
      linarith
  · subst hc'
    rw [hX]
    have e : lo + cs * top - c * vT = (lo + cs * top - 2 * c * vA) + c * (vA - vB) := by
      rw [hT]; ring
    refine ⟨?_, ?_⟩
    · rw [e]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_of_nonneg hc0]
      have : c * |vA - vB| ≤ |vA - vB| := mul_le_of_le_one_left (abs_nonneg _) hc1
      linarith
    · have hab := le_abs_self (vA - vB)
      have : 2 * s0 * vA ≤ s0 * vT + |vA - vB| := by
        rw [hT]
        have h3 : s0 * (vA - vB) ≤ (1 / 2) * |vA - vB| :=
          (mul_le_mul_of_nonneg_left hab hs0).trans (by nlinarith [abs_nonneg (vA - vB)])
        nlinarith [abs_nonneg (vA - vB)]
      linarith

/-- **The bisection path is exact in the child reader and approximate in every measure**, within
`s` cut queries. -/
theorem dyad_spec (V : Fin n → CakeValuation) (r : Fin n) :
    ∀ (s : ℕ) (T : CakeSlot) (m c : ℝ), m = (V r).val T.toSet → 0 ≤ c → c ≤ 1 →
      RWTree.Spec V (DyadOK (V r) s T c) s (dyad r s T m c)
  | 0, T, m, c, _, hc0, hc1 => by
      refine .pure ⟨fun S hS => (List.not_mem_nil hS).elim, le_rfl,
        fun p hp => (List.not_mem_nil hp).elim, fun p hp => (List.not_mem_nil hp).elim,
        le_rfl, rfl, c, hc0, hc1, by simp [listVal], fun v => ⟨by simp [listVal, pgap], by simp⟩⟩
  | s + 1, T, m, c, hm, hc0, hc1 => by
      have hm0 : 0 ≤ m := hm ▸ (V r).val_nonneg _
      unfold dyad
      refine RWTree.Spec.mono_budget (q₁ := 1 + s) ?_ (by omega)
      refine (OracleDenseStockPrelim.cutPrefix_spec V r T (by linarith)
        (by rw [← hm]; linarith)).bind fun A ⟨hpre, hAv⟩ => ?_
      set B := T.suffixAt A.rightEnd with hBdef
      have hsplit := val_split (V r) hpre
      have hBv : (V r).val B.toSet = m / 2 := by rw [← hm] at hsplit; linarith
      have hAsub : A.toSet ⊆ T.toSet := hpre.subset
      have hBsub : B.toSet ⊆ T.toSet := T.suffixAt_subset _
      have hs0 : (0 : ℝ) ≤ (1 / 2) ^ (s + 1) := by positivity
      have hs1 : (1 / 2 : ℝ) ^ (s + 1) ≤ 1 / 2 := by
        rw [pow_succ]
        have : (1 / 2 : ℝ) ^ s ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
        nlinarith
      have h2s : 2 * (1 / 2 : ℝ) ^ (s + 1) = (1 / 2) ^ s := by rw [pow_succ]; ring
      split_ifs with hc
      · refine (dyad_spec V r s B (m / 2) (2 * c - 1) hBv.symm (by linarith)
          (by linarith)).map fun d hd => ?_
        obtain ⟨cs, hcs0, hcs1, hμ, hv⟩ := hd.frac
        refine ⟨fun S hS => ?_, hd.top_sub.trans hBsub, fun p hp => ?_, fun p hp => ?_, ?_, ?_,
          cs, hcs0, hcs1, ?_, fun v => ?_⟩
        · rcases List.mem_cons.mp hS with rfl | hS
          · exact hAsub
          · exact (hd.lo_sub S hS).trans hBsub
        · rcases List.mem_cons.mp hp with rfl | hp
          · exact ⟨hAsub, hBsub⟩
          · exact ⟨(hd.pairs_sub p hp).1.trans hBsub, (hd.pairs_sub p hp).2.trans hBsub⟩
        · rcases List.mem_cons.mp hp with rfl | hp
          · exact hAv.trans hBv.symm
          · exact hd.pairs_eq p hp
        · simp only [List.length_cons]; have := hd.lo_len; omega
        · simp only [List.length_cons, hd.pairs_len]
        · show listVal (V r) (A :: d.1) + cs * (V r).val d.2.1.toSet = c * (V r).val T.toSet
          have e : listVal (V r) (A :: d.1) = (V r).val A.toSet + listVal (V r) d.1 := by
            simp [listVal]
          rw [e, ← hm, hAv]
          rw [hBv] at hμ
          linarith
        · have hvs := val_split v hpre
          obtain ⟨h1, h2⟩ := hv v
          have := dyad_step_val (X := listVal v (A :: d.1)) (lo := listVal v d.1)
            (top := v.val d.2.1.toSet) (cs := cs) (c := c) (c' := 2 * c - 1)
            (s0 := (1 / 2) ^ (s + 1)) (p := pgap v d.2.2) hvs hc0 hc1 hs0 hs1
            (Or.inl ⟨by simp [listVal], rfl, h1, by rw [h2s]; exact h2⟩)
          show |listVal v (A :: d.1) + cs * v.val d.2.1.toSet - c * v.val T.toSet| ≤
              pgap v ((A, B) :: d.2.2) ∧
            v.val d.2.1.toSet ≤ (1 / 2) ^ (s + 1) * v.val T.toSet + pgap v ((A, B) :: d.2.2)
          rw [pgap_cons]
          exact this
      · refine (dyad_spec V r s A (m / 2) (2 * c) hAv.symm (by linarith)
          (by linarith)).map fun d hd => ?_
        obtain ⟨cs, hcs0, hcs1, hμ, hv⟩ := hd.frac
        refine ⟨fun S hS => (hd.lo_sub S hS).trans hAsub, hd.top_sub.trans hAsub, fun p hp => ?_,
          fun p hp => ?_, ?_, ?_, cs, hcs0, hcs1, ?_, fun v => ?_⟩
        · rcases List.mem_cons.mp hp with rfl | hp
          · exact ⟨hAsub, hBsub⟩
          · exact ⟨(hd.pairs_sub p hp).1.trans hAsub, (hd.pairs_sub p hp).2.trans hAsub⟩
        · rcases List.mem_cons.mp hp with rfl | hp
          · exact hAv.trans hBv.symm
          · exact hd.pairs_eq p hp
        · show d.1.length ≤ s + 1
          have := hd.lo_len; omega
        · simp only [List.length_cons, hd.pairs_len]
        · show listVal (V r) d.1 + cs * (V r).val d.2.1.toSet = c * (V r).val T.toSet
          rw [hμ, hAv, ← hm]; ring
        · have hvs := val_split v hpre
          obtain ⟨h1, h2⟩ := hv v
          have := dyad_step_val (X := listVal v d.1) (lo := listVal v d.1)
            (top := v.val d.2.1.toSet) (cs := cs) (c := c) (c' := 2 * c)
            (s0 := (1 / 2) ^ (s + 1)) (p := pgap v d.2.2) hvs hc0 hc1 hs0 hs1
            (Or.inr ⟨rfl, rfl, h1, by rw [h2s]; exact h2⟩)
          show |listVal v d.1 + cs * v.val d.2.1.toSet - c * v.val T.toSet| ≤
              pgap v ((A, B) :: d.2.2) ∧
            v.val d.2.1.toSet ≤ (1 / 2) ^ (s + 1) * v.val T.toSet + pgap v ((A, B) :: d.2.2)
          rw [pgap_cons]
          exact this

/-- The two lists of a bisection path: `lo` undershoots and `lo ++ [top]` overshoots `c μ(T)`. In
every measure, they are within twice the gaps and `2^{-s} ν(T)` of `c ν(T)`. -/
lemma DyadOK.bounds {μ : CakeValuation} {s : ℕ} {T : CakeSlot} {c : ℝ}
    {d : List CakeSlot × CakeSlot × List (CakeSlot × CakeSlot)} (h : DyadOK μ s T c d) :
    listVal μ d.1 ≤ c * μ.val T.toSet ∧ c * μ.val T.toSet ≤ listVal μ (d.1 ++ [d.2.1]) ∧
    ∀ v : CakeValuation,
      c * v.val T.toSet - 2 * pgap v d.2.2 - (1 / 2) ^ s * v.val T.toSet ≤ listVal v d.1 ∧
      listVal v (d.1 ++ [d.2.1]) ≤
        c * v.val T.toSet + 2 * pgap v d.2.2 + (1 / 2) ^ s * v.val T.toSet := by
  obtain ⟨cs, hcs0, hcs1, hμ, hv⟩ := h.frac
  have hlv : ∀ v : CakeValuation, listVal v (d.1 ++ [d.2.1]) = listVal v d.1 + v.val d.2.1.toSet :=
    fun v => by simp [listVal]
  have htop := μ.val_nonneg d.2.1.toSet
  refine ⟨?_, ?_, fun v => ?_⟩
  · nlinarith
  · rw [hlv]; nlinarith
  · obtain ⟨h1, h2⟩ := hv v
    have ha := abs_le.mp h1
    have ht0 := v.val_nonneg d.2.1.toSet
    have hp := pgap_nonneg v d.2.2
    rw [hlv]
    constructor <;> nlinarith

end Dyad

/-! ## Part 3: The witness of a row's comparison

A row's comparison in layout `a` is a signed comparison of slots of the child's slot `W_a`. Two
plain lists `P` and `Q` enter with weights `+1` and `-1`, and each slot `e` of the held chart enters
with a fractional coefficient `cf e ∈ [-1, 1]`. The child's model says that the child reader `μ`
values the comparison at most `0`:
`μ(P) - μ(Q) ≤ ∑_e cf_e μ(e)`.
We want to show that if the row's measure `ν` values it well above `0`, a pair of equal `μ`-value
witnesses the excess. We bisect every held slot at its coefficient (`heldLists`). The slots with a
nonnegative coefficient join `Q` with their overshooting list, the others join `P` with their
undershooting list, so the child reader still values `P` below `Q` (`HeldListsOK.mu`). In `ν`, the
excess survives up to the gaps of the bisection pairs and `2^{-s} ν(E)` (`HeldListsOK.nu`). Then
either the two lists are in the opposite order in `ν`, and Lemma A.4 aligns them into a pair on
`W_a` and its spare host (`OracleEncBotDebitLay.auditE`), or the largest bisection pair carries a
fixed share of the excess, and Lemma A.4 separates that pair onto `W_a` and the spare host. The
witness is the better of the two (`rowWit`, `rowWit_spec`). -/

section Held

variable {n k : ℕ}

/-- Read a slot in one buyer's measure. -/
noncomputable def readSlot1 (b : Fin n) (S : CakeSlot) : RWTree n ℝ :=
  .eval b S.leftEnd S.rightEnd .pure

lemma readSlot1_spec (V : Fin n → CakeValuation) (b : Fin n) (S : CakeSlot) :
    RWTree.Spec V (fun x => x = (V b).val S.toSet) 1 (readSlot1 b S) :=
  .eval S.hLeft S.hLe S.hRight (.pure (val_Ioc_eq_val_Icc _ S.hLe).symm)

/-- Read the value of a list in one buyer's measure, one query per slot. -/
noncomputable def readListV (b : Fin n) : List CakeSlot → RWTree n ℝ
  | [] => .pure 0
  | S :: L => (readSlot1 b S).bind fun x => (readListV b L).map fun y => x + y

theorem readListV_spec (V : Fin n → CakeValuation) (b : Fin n) :
    ∀ L : List CakeSlot,
      RWTree.Spec V (fun x => x = listVal (V b) L) L.length (readListV b L)
  | [] => .pure (by simp [listVal])
  | S :: L => by
      unfold readListV
      rw [show (S :: L).length = 1 + L.length by simp [Nat.add_comm]]
      refine (readSlot1_spec V b S).bind fun x hx => (readListV_spec V b L).map fun y hy => ?_
      rw [hx, hy]
      simp [listVal]

/-- Bisect every slot `e` of the held chart at the fraction `|cf e|`, in the measure of `r`. A slot
with `cf e ≥ 0` gives its overshooting list to the first list, the others give their undershooting
list to the second. The third list collects the bisection pairs. -/
noncomputable def heldLists (r : Fin n) (s : ℕ) (cf : TK.WeightedSlot (Fin k) → ℝ) :
    List (TK.WeightedSlot (Fin k)) →
      RWTree n (List CakeSlot × List CakeSlot × List (CakeSlot × CakeSlot))
  | [] => .pure ([], [], [])
  | e :: E => (readSlot1 r e.slot).bind fun m =>
      (dyad r s e.slot m |cf e|).bind fun d =>
        (heldLists r s cf E).map fun h =>
          if 0 ≤ cf e then (d.1 ++ [d.2.1] ++ h.1, h.2.1, d.2.2 ++ h.2.2)
          else (h.1, d.1 ++ h.2.1, d.2.2 ++ h.2.2)

/-- What the bisection of a held chart guarantees. -/
structure HeldListsOK (μ : CakeValuation) (s : ℕ) (cf : TK.WeightedSlot (Fin k) → ℝ)
    (E : List (TK.WeightedSlot (Fin k))) (W : Set ℝ)
    (h : List CakeSlot × List CakeSlot × List (CakeSlot × CakeSlot)) : Prop where
  big_sub : ∀ S ∈ h.1, S.toSet ⊆ W
  small_sub : ∀ S ∈ h.2.1, S.toSet ⊆ W
  pairs_sub : ∀ p ∈ h.2.2, p.1.toSet ⊆ W ∧ p.2.toSet ⊆ W
  pairs_eq : ∀ p ∈ h.2.2, μ.val p.1.toSet = μ.val p.2.toSet
  big_len : h.1.length ≤ E.length * (s + 1)
  small_len : h.2.1.length ≤ E.length * s
  pairs_len : h.2.2.length = E.length * s
  mu : listVal μ h.2.1 - listVal μ h.1 ≤ -(E.map fun e => cf e * μ.val e.slot.toSet).sum
  nu : ∀ v : CakeValuation,
    -(E.map fun e => cf e * v.val e.slot.toSet).sum - 2 * pgap v h.2.2 -
        (1 / 2) ^ s * (E.map fun e => v.val e.slot.toSet).sum ≤
      listVal v h.2.1 - listVal v h.1

theorem heldLists_spec (V : Fin n → CakeValuation) (r : Fin n) (s : ℕ)
    (cf : TK.WeightedSlot (Fin k) → ℝ) {W : Set ℝ} :
    ∀ E : List (TK.WeightedSlot (Fin k)), (∀ e ∈ E, e.slot.toSet ⊆ W) → (∀ e ∈ E, |cf e| ≤ 1) →
      RWTree.Spec V (HeldListsOK (V r) s cf E W) (E.length * (s + 1)) (heldLists r s cf E)
  | [], _, _ => .pure ⟨fun S hS => (List.not_mem_nil hS).elim,
      fun S hS => (List.not_mem_nil hS).elim, fun p hp => (List.not_mem_nil hp).elim,
      fun p hp => (List.not_mem_nil hp).elim, by simp, by simp, by simp, by simp [listVal],
      fun v => by simp [listVal]⟩
  | e :: E, hsub, hcf => by
      unfold heldLists
      have hb : (e :: E).length * (s + 1) = 1 + (s + E.length * (s + 1)) := by
        simp only [List.length_cons]; ring
      rw [hb]
      have heW := hsub e List.mem_cons_self
      have hEW : ∀ e' ∈ E, e'.slot.toSet ⊆ W := fun e' he' => hsub e' (List.mem_cons_of_mem _ he')
      have hcfE : ∀ e' ∈ E, |cf e'| ≤ 1 := fun e' he' => hcf e' (List.mem_cons_of_mem _ he')
      refine (readSlot1_spec V r e.slot).bind fun m hm => ?_
      refine (dyad_spec V r s e.slot m |cf e| hm (abs_nonneg _) (hcf e List.mem_cons_self)).bind
        fun d hd => ?_
      refine (heldLists_spec V r s cf E hEW hcfE).map fun h hh => ?_
      obtain ⟨hlo, hhi, hv⟩ := hd.bounds
      have hsum : ∀ (f : TK.WeightedSlot (Fin k) → ℝ),
          ((e :: E).map f).sum = f e + (E.map f).sum := fun f => by simp
      split_ifs with hc
      · have hab : |cf e| = cf e := abs_of_nonneg hc
        rw [hab] at hlo hhi hv
        refine ⟨fun S hS => ?_, hh.small_sub, fun p hp => ?_, fun p hp => ?_, ?_, ?_, ?_, ?_,
          fun v => ?_⟩
        · rcases List.mem_append.mp hS with hS | hS
          · rcases List.mem_append.mp hS with hS | hS
            · exact (hd.lo_sub S hS).trans heW
            · rw [List.mem_singleton] at hS; subst hS; exact hd.top_sub.trans heW
          · exact hh.big_sub S hS
        · rcases List.mem_append.mp hp with hp | hp
          · exact ⟨(hd.pairs_sub p hp).1.trans heW, (hd.pairs_sub p hp).2.trans heW⟩
          · exact hh.pairs_sub p hp
        · rcases List.mem_append.mp hp with hp | hp
          · exact hd.pairs_eq p hp
          · exact hh.pairs_eq p hp
        · show (d.1 ++ [d.2.1] ++ h.1).length ≤ (e :: E).length * (s + 1)
          have := hd.lo_len; have := hh.big_len
          simp only [List.length_append, List.length_cons, List.length_nil]
          nlinarith
        · show h.2.1.length ≤ (e :: E).length * s
          have := hh.small_len
          simp only [List.length_cons]
          nlinarith
        · show (d.2.2 ++ h.2.2).length = (e :: E).length * s
          rw [List.length_append, hd.pairs_len, hh.pairs_len]
          simp only [List.length_cons]; ring
        · show listVal (V r) h.2.1 - listVal (V r) (d.1 ++ [d.2.1] ++ h.1) ≤ _
          rw [listVal_append, hsum]
          have := hh.mu
          linarith
        · show _ ≤ listVal v h.2.1 - listVal v (d.1 ++ [d.2.1] ++ h.1)
          rw [listVal_append, hsum, hsum, pgap_append]
          have h1 := (hv v).2
          have h2 := hh.nu v
          nlinarith
      · have hab : |cf e| = -cf e := abs_of_neg (lt_of_not_ge hc)
        rw [hab] at hlo hhi hv
        refine ⟨hh.big_sub, fun S hS => ?_, fun p hp => ?_, fun p hp => ?_, ?_, ?_, ?_, ?_,
          fun v => ?_⟩
        · rcases List.mem_append.mp hS with hS | hS
          · exact (hd.lo_sub S hS).trans heW
          · exact hh.small_sub S hS
        · rcases List.mem_append.mp hp with hp | hp
          · exact ⟨(hd.pairs_sub p hp).1.trans heW, (hd.pairs_sub p hp).2.trans heW⟩
          · exact hh.pairs_sub p hp
        · rcases List.mem_append.mp hp with hp | hp
          · exact hd.pairs_eq p hp
          · exact hh.pairs_eq p hp
        · show h.1.length ≤ (e :: E).length * (s + 1)
          have := hh.big_len
          simp only [List.length_cons]
          nlinarith
        · show (d.1 ++ h.2.1).length ≤ (e :: E).length * s
          have := hd.lo_len; have := hh.small_len
          simp only [List.length_append, List.length_cons]
          nlinarith
        · show (d.2.2 ++ h.2.2).length = (e :: E).length * s
          rw [List.length_append, hd.pairs_len, hh.pairs_len]
          simp only [List.length_cons]; ring
        · show listVal (V r) (d.1 ++ h.2.1) - listVal (V r) h.1 ≤ _
          rw [listVal_append, hsum]
          have := hh.mu
          linarith
        · show _ ≤ listVal v (d.1 ++ h.2.1) - listVal v h.1
          rw [listVal_append, hsum, hsum, pgap_append]
          have h1 := (hv v).1
          have h2 := hh.nu v
          nlinarith

/-- The empty slot at the left end of `S`. -/
def emptyIn (S : CakeSlot) : CakeSlot := S.prefixAt S.leftEnd

lemma emptyIn_toSet (S : CakeSlot) : (emptyIn S).toSet = ∅ := by
  have hc : S.clamp S.leftEnd = S.leftEnd := S.clamp_eq_of_mem le_rfl S.hLe
  simp [emptyIn, CakeSlot.prefixAt, CakeSlot.toSet, hc]

lemma emptyIn_sub (S : CakeSlot) (X : Set ℝ) : (emptyIn S).toSet ⊆ X := by
  rw [emptyIn_toSet]; exact Set.empty_subset _

lemma val_emptyIn (v : CakeValuation) (S : CakeSlot) : v.val (emptyIn S).toSet = 0 := by
  rw [emptyIn_toSet, v.val_empty]

/-- The pair with the largest gap in the measure of `b`, with its two values, or the default pair
`dflt` of gap `0`. -/
noncomputable def bestPair (b : Fin n) (dflt : CakeSlot × CakeSlot) :
    List (CakeSlot × CakeSlot) → RWTree n ((CakeSlot × CakeSlot) × ℝ × ℝ)
  | [] => .pure (dflt, 0, 0)
  | p :: ps => (readSlot1 b p.1).bind fun x => (readSlot1 b p.2).bind fun y =>
      (bestPair b dflt ps).map fun q => if |x - y| ≤ |q.2.1 - q.2.2| then q else (p, x, y)

theorem bestPair_spec (V : Fin n → CakeValuation) (b : Fin n) (dflt : CakeSlot × CakeSlot)
    (h0 : (V b).val dflt.1.toSet = 0 ∧ (V b).val dflt.2.toSet = 0) :
    ∀ ps : List (CakeSlot × CakeSlot),
      RWTree.Spec V (fun q => (q.1 = dflt ∨ q.1 ∈ ps) ∧ q.2.1 = (V b).val q.1.1.toSet ∧
          q.2.2 = (V b).val q.1.2.toSet ∧
          ∀ p ∈ ps, |(V b).val p.1.toSet - (V b).val p.2.toSet| ≤ |q.2.1 - q.2.2|)
        (2 * ps.length) (bestPair b dflt ps)
  | [] => .pure ⟨Or.inl rfl, h0.1.symm, h0.2.symm, fun p hp => (List.not_mem_nil hp).elim⟩
  | p :: ps => by
      unfold bestPair
      rw [show 2 * (p :: ps).length = 1 + (1 + 2 * ps.length) by simp; ring]
      refine (readSlot1_spec V b p.1).bind fun x hx => (readSlot1_spec V b p.2).bind fun y hy =>
        (bestPair_spec V b dflt h0 ps).map fun q ⟨hq1, hq2, hq3, hq4⟩ => ?_
      split_ifs with hle
      · refine ⟨hq1.imp_right (List.mem_cons_of_mem _), hq2, hq3, fun p' hp' => ?_⟩
        rcases List.mem_cons.mp hp' with rfl | hp'
        · rw [← hx, ← hy]; exact hle
        · exact hq4 p' hp'
      · refine ⟨Or.inr List.mem_cons_self, hx, hy, fun p' hp' => ?_⟩
        rcases List.mem_cons.mp hp' with rfl | hp'
        · rw [hx, hy]
        · exact (hq4 p' hp').trans (le_of_lt (lt_of_not_ge hle))

open Classical in
/-- **The witness of a row's comparison** (Lemmas F.1 and A.4). `μb` is the child reader, `vb` the
row's reader, `P` and `Q` the plain lists with weights `+1` and `-1`, and `E` the held chart with
the coefficients `cf`. -/
noncomputable def rowWit (μb vb : Fin n) (Wa spare : CakeSlot) (s : ℕ)
    (cf : TK.WeightedSlot (Fin k) → ℝ) (E : List (TK.WeightedSlot (Fin k)))
    (P Q : List CakeSlot) : RWTree n (CakeSlot × CakeSlot) :=
  (heldLists μb s cf E).bind fun h =>
    (readListV vb (P ++ h.2.1)).bind fun vS =>
      (readListV vb (Q ++ h.1)).bind fun vB =>
        (if vB < vS then OracleEncBotDebitLay.auditE μb vb Wa spare (Q ++ h.1) (P ++ h.2.1)
          else .pure (emptyIn Wa, emptyIn spare)).bind fun w₁ =>
          (bestPair vb (emptyIn Wa, emptyIn Wa) h.2.2).bind fun bp =>
            (if bp.2.1 < bp.2.2 then
                OracleEncBotDebitLay.auditE μb vb Wa spare [bp.1.1] [bp.1.2]
              else if bp.2.2 < bp.2.1 then
                OracleEncBotDebitLay.auditE μb vb Wa spare [bp.1.2] [bp.1.1]
              else .pure (emptyIn Wa, emptyIn spare)).bind fun w₂ =>
              (readSlot1 vb w₁.1).bind fun a₁ => (readSlot1 vb w₁.2).bind fun b₁ =>
                (readSlot1 vb w₂.1).bind fun a₂ => (readSlot1 vb w₂.2).map fun b₂ =>
                  if |a₂ - b₂| ≤ |a₁ - b₁| then w₁ else w₂

/-- The total length of the two lists that the first alignment of a row sees. -/
def rowLen (tP tQ e s : ℕ) : ℕ := tP + tQ + e * (2 * s + 1)

/-- The multiplier of a row's witness: `2 (6 t + 4)` for the alignment of the two lists, and `64`
for each bisection pair. -/
noncomputable def rowMult (tP tQ e s : ℕ) : ℝ :=
  2 * (6 * (rowLen tP tQ e s : ℝ) + 4) + 64 * ((e * s : ℕ) : ℝ)

/-- Queries of a row's witness. -/
def rowCost (tP tQ e s : ℕ) : ℕ :=
  e * (s + 1) + (rowLen tP tQ e s + (OracleEncBotDebitLay.auditECost (rowLen tP tQ e s) +
    (2 * (e * s) + (OracleEncBotDebitLay.auditECost 2 + 4))))

/-- What a row's witness guarantees: a slot of `W_a` and a slot of the spare host of equal value
for the child reader, whose values for the row differ by at least `1 / mult` of the gap. -/
structure RowWitOK (μ ν : CakeValuation) (Wa spare : CakeSlot) (mult gap : ℝ)
    (XY : CakeSlot × CakeSlot) : Prop where
  X_sub : XY.1.toSet ⊆ Wa.toSet
  Y_sub : XY.2.toSet ⊆ spare.toSet
  eq : μ.val XY.1.toSet = μ.val XY.2.toSet
  cover : gap ≤ mult * |ν.val XY.1.toSet - ν.val XY.2.toSet|

lemma auditE_cost_mono {a b : ℕ} (h : a ≤ b) :
    OracleEncBotDebitLay.auditECost a ≤ OracleEncBotDebitLay.auditECost b := by
  unfold OracleEncBotDebitLay.auditECost; omega

lemma div_le_of_le_mul_aux {g d t : ℝ} (ht : 0 < t) (h : g / t ≤ d) : g ≤ t * d := by
  rw [div_le_iff₀ ht] at h; linarith

/-- **A row's witness covers the row's excess** (Lemmas F.1 and A.4). If the child reader values
the signed comparison at most `0`, then the row's excess beyond `2^{-s} ν(E)` is at most
`rowMult` times the gap of the witness, which lies on `W_a` and the spare host and has equal value
for the child reader. -/
theorem rowWit_spec (V : Fin n → CakeValuation) (μb vb : Fin n) {Wa spare : CakeSlot}
    (hdisj : Disjoint Wa.toSet spare.toSet)
    (hfit : (V μb).val Wa.toSet / 2 ≤ (V μb).val spare.toSet) (s : ℕ)
    (cf : TK.WeightedSlot (Fin k) → ℝ) (E : List (TK.WeightedSlot (Fin k)))
    (hE : ∀ e ∈ E, e.slot.toSet ⊆ Wa.toSet) (hcf : ∀ e ∈ E, |cf e| ≤ 1)
    (P Q : List CakeSlot) (hP : ∀ S ∈ P, S.toSet ⊆ Wa.toSet) (hQ : ∀ S ∈ Q, S.toSet ⊆ Wa.toSet)
    (hmodel : listVal (V μb) P - listVal (V μb) Q ≤
      (E.map fun e => cf e * (V μb).val e.slot.toSet).sum) :
    RWTree.Spec V (RowWitOK (V μb) (V vb) Wa spare (rowMult P.length Q.length E.length s)
        (listVal (V vb) P - listVal (V vb) Q -
          (E.map fun e => cf e * (V vb).val e.slot.toSet).sum -
          (1 / 2) ^ s * (E.map fun e => (V vb).val e.slot.toSet).sum))
      (rowCost P.length Q.length E.length s) (rowWit μb vb Wa spare s cf E P Q) := by
  classical
  unfold rowWit rowCost
  set t := rowLen P.length Q.length E.length s with htdef
  refine (heldLists_spec V μb s cf E hE hcf).bind fun h hh => ?_
  have hlenS : (P ++ h.2.1).length ≤ P.length + E.length * s := by
    rw [List.length_append]; have := hh.small_len; omega
  have hlenB : (Q ++ h.1).length ≤ Q.length + E.length * (s + 1) := by
    rw [List.length_append]; have := hh.big_len; omega
  have hlen : (Q ++ h.1).length + (P ++ h.2.1).length ≤ t := by
    rw [htdef]; unfold rowLen; nlinarith
  have hsubS : ∀ S ∈ P ++ h.2.1, S.toSet ⊆ Wa.toSet := fun S hS => by
    rcases List.mem_append.mp hS with hS | hS
    · exact hP S hS
    · exact hh.small_sub S hS
  have hsubB : ∀ S ∈ Q ++ h.1, S.toSet ⊆ Wa.toSet := fun S hS => by
    rcases List.mem_append.mp hS with hS | hS
    · exact hQ S hS
    · exact hh.big_sub S hS
  have hμord : listVal (V μb) (P ++ h.2.1) ≤ listVal (V μb) (Q ++ h.1) := by
    rw [listVal_append, listVal_append]; have := hh.mu; linarith
  refine RWTree.Spec.mono_budget (q₁ := (P ++ h.2.1).length + ((Q ++ h.1).length +
    (OracleEncBotDebitLay.auditECost t + (2 * h.2.2.length +
      (OracleEncBotDebitLay.auditECost 2 + (1 + (1 + (1 + 1)))))))) ?_ (by
        rw [hh.pairs_len]; have := hlenS; have := hlenB; omega)
  refine (readListV_spec V vb (P ++ h.2.1)).bind fun vS hvS => ?_
  refine (readListV_spec V vb (Q ++ h.1)).bind fun vB hvB => ?_
  -- the first witness: the two lists aligned
  have hw₁ : RWTree.Spec V (fun w => w.1.toSet ⊆ Wa.toSet ∧ w.2.toSet ⊆ spare.toSet ∧
      (V μb).val w.1.toSet = (V μb).val w.2.toSet ∧
      (vS - vB) ≤ 2 * (6 * (t : ℝ) + 4) * |(V vb).val w.1.toSet - (V vb).val w.2.toSet|)
      (OracleEncBotDebitLay.auditECost t)
      (if vB < vS then OracleEncBotDebitLay.auditE μb vb Wa spare (Q ++ h.1) (P ++ h.2.1)
        else .pure (emptyIn Wa, emptyIn spare)) := by
    split_ifs with hlt
    · refine (OracleEncBotDebitLay.auditE_spec V μb vb Wa spare hdisj hfit (Q ++ h.1) (P ++ h.2.1)
        hsubB hsubS hμord (by rw [hvS, hvB] at hlt; exact hlt)).mono_budget
        (auditE_cost_mono hlen) |>.mono_post ?_
      rintro w ⟨h1, h2, h3, h4⟩
      refine ⟨h1, h2, h3, ?_⟩
      have hpos : (0 : ℝ) < 2 * (6 * (((Q ++ h.1).length + (P ++ h.2.1).length : ℕ) : ℝ) + 4) := by
        positivity
      have h5 := div_le_of_le_mul_aux hpos h4
      have hgap : 0 ≤ listVal (V vb) (P ++ h.2.1) - listVal (V vb) (Q ++ h.1) := by
        rw [hvS, hvB] at hlt; linarith
      have hcast : (((Q ++ h.1).length + (P ++ h.2.1).length : ℕ) : ℝ) ≤ t := by exact_mod_cast hlen
      have hab := abs_nonneg ((V vb).val w.1.toSet - (V vb).val w.2.toSet)
      rw [hvS, hvB]
      unfold listVal at hgap ⊢
      nlinarith
    · refine .pure ⟨emptyIn_sub _ _, emptyIn_sub _ _, by rw [val_emptyIn, val_emptyIn], ?_⟩
      rw [val_emptyIn, val_emptyIn]
      simp only [sub_self, abs_zero, mul_zero]
      linarith
  refine hw₁.bind fun w₁ ⟨hw₁X, hw₁Y, hw₁eq, hw₁c⟩ => ?_
  refine (bestPair_spec V vb (emptyIn Wa, emptyIn Wa) ⟨val_emptyIn _ _, val_emptyIn _ _⟩
    h.2.2).bind fun bp ⟨hbp1, hbp2, hbp3, hbp4⟩ => ?_
  have hbpsub : bp.1.1.toSet ⊆ Wa.toSet ∧ bp.1.2.toSet ⊆ Wa.toSet := by
    rcases hbp1 with h1 | h1
    · rw [h1]; exact ⟨emptyIn_sub _ _, emptyIn_sub _ _⟩
    · exact hh.pairs_sub _ h1
  have hbpeq : (V μb).val bp.1.1.toSet = (V μb).val bp.1.2.toSet := by
    rcases hbp1 with h1 | h1
    · rw [h1]
    · exact hh.pairs_eq _ h1
  -- the second witness: the largest bisection pair, separated
  have hw₂ : RWTree.Spec V (fun w => w.1.toSet ⊆ Wa.toSet ∧ w.2.toSet ⊆ spare.toSet ∧
      (V μb).val w.1.toSet = (V μb).val w.2.toSet ∧
      |bp.2.1 - bp.2.2| ≤ 32 * |(V vb).val w.1.toSet - (V vb).val w.2.toSet|)
      (OracleEncBotDebitLay.auditECost 2)
      (if bp.2.1 < bp.2.2 then OracleEncBotDebitLay.auditE μb vb Wa spare [bp.1.1] [bp.1.2]
        else if bp.2.2 < bp.2.1 then OracleEncBotDebitLay.auditE μb vb Wa spare [bp.1.2] [bp.1.1]
        else .pure (emptyIn Wa, emptyIn spare)) := by
    have hl1 : ∀ S ∈ [bp.1.1], S.toSet ⊆ Wa.toSet := fun S hS => by
      rw [List.mem_singleton] at hS; subst hS; exact hbpsub.1
    have hl2 : ∀ S ∈ [bp.1.2], S.toSet ⊆ Wa.toSet := fun S hS => by
      rw [List.mem_singleton] at hS; subst hS; exact hbpsub.2
    split_ifs with hlt hlt'
    · refine (OracleEncBotDebitLay.auditE_spec V μb vb Wa spare hdisj hfit [bp.1.1] [bp.1.2]
        hl1 hl2 (by simp [hbpeq]) (by simpa [← hbp2, ← hbp3] using hlt)).mono_post ?_
      rintro w ⟨h1, h2, h3, h4⟩
      refine ⟨h1, h2, h3, ?_⟩
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
        List.length_singleton] at h4
      rw [← hbp2, ← hbp3] at h4
      rw [abs_of_neg (by linarith : bp.2.1 - bp.2.2 < 0)]
      have := div_le_of_le_mul_aux (by norm_num) h4
      norm_num at this ⊢
      linarith
    · refine (OracleEncBotDebitLay.auditE_spec V μb vb Wa spare hdisj hfit [bp.1.2] [bp.1.1]
        hl2 hl1 (by simp [hbpeq]) (by simpa [← hbp2, ← hbp3] using hlt')).mono_post ?_
      rintro w ⟨h1, h2, h3, h4⟩
      refine ⟨h1, h2, h3, ?_⟩
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
        List.length_singleton] at h4
      rw [← hbp2, ← hbp3] at h4
      rw [abs_of_pos (by linarith : 0 < bp.2.1 - bp.2.2)]
      have := div_le_of_le_mul_aux (by norm_num) h4
      norm_num at this ⊢
      linarith
    · refine .pure ⟨emptyIn_sub _ _, emptyIn_sub _ _, by rw [val_emptyIn, val_emptyIn], ?_⟩
      have : bp.2.1 = bp.2.2 := le_antisymm (not_lt.mp hlt') (not_lt.mp hlt)
      rw [this, sub_self, abs_zero]
      positivity
  refine hw₂.bind fun w₂ ⟨hw₂X, hw₂Y, hw₂eq, hw₂c⟩ => ?_
  refine (readSlot1_spec V vb w₁.1).bind fun a₁ ha₁ => (readSlot1_spec V vb w₁.2).bind
    fun b₁ hb₁ => (readSlot1_spec V vb w₂.1).bind fun a₂ ha₂ =>
      (readSlot1_spec V vb w₂.2).map fun b₂ hb₂ => ?_
  -- the excess is covered by the two gaps
  have hcover : listVal (V vb) P - listVal (V vb) Q -
        (E.map fun e => cf e * (V vb).val e.slot.toSet).sum -
        (1 / 2) ^ s * (E.map fun e => (V vb).val e.slot.toSet).sum ≤
      2 * (6 * (t : ℝ) + 4) * |a₁ - b₁| + 64 * ((E.length * s : ℕ) : ℝ) * |a₂ - b₂| := by
    have hnu := hh.nu (V vb)
    have hpg := pgap_le_length (v := V vb) (ps := h.2.2) (d := |bp.2.1 - bp.2.2|)
      (fun p hp => hbp4 p hp)
    rw [hh.pairs_len] at hpg
    have hvS' : vS = listVal (V vb) P + listVal (V vb) h.2.1 := by rw [hvS, listVal_append]
    have hvB' : vB = listVal (V vb) Q + listVal (V vb) h.1 := by rw [hvB, listVal_append]
    rw [← ha₁, ← hb₁] at hw₁c
    rw [← ha₂, ← hb₂] at hw₂c
    have hcastE : (((E.length * s : ℕ) : ℝ)) = (E.length : ℝ) * s := by push_cast; ring
    have hnn : (0 : ℝ) ≤ ((E.length * s : ℕ) : ℝ) := by positivity
    have h64 : 2 * (((E.length * s : ℕ) : ℝ) * |bp.2.1 - bp.2.2|) ≤
        64 * ((E.length * s : ℕ) : ℝ) * |a₂ - b₂| := by
      have := mul_le_mul_of_nonneg_left hw₂c hnn
      nlinarith
    rw [hcastE] at h64 hpg
    rw [hcastE]
    have h1 : vS - vB ≤ 2 * (6 * (t : ℝ) + 4) * |a₁ - b₁| := hw₁c
    linarith
  split_ifs with hsel
  · refine ⟨hw₁X, hw₁Y, hw₁eq, ?_⟩
    rw [← ha₁, ← hb₁]
    unfold rowMult
    rw [← htdef]
    have := mul_le_mul_of_nonneg_left hsel (by positivity : (0 : ℝ) ≤ 64 * ((E.length * s : ℕ) : ℝ))
    linarith
  · refine ⟨hw₂X, hw₂Y, hw₂eq, ?_⟩
    rw [← ha₂, ← hb₂]
    unfold rowMult
    rw [← htdef]
    have hle : |a₁ - b₁| ≤ |a₂ - b₂| := le_of_lt (lt_of_not_ge hsel)
    have := mul_le_mul_of_nonneg_left hle (by positivity : (0 : ℝ) ≤ 2 * (6 * (t : ℝ) + 4))
    linarith

end Held

/-! ## Part 4: A row's comparison as a signed comparison of pieces of `W_a`

Whatever the last child of layout `a` returned, it left an account on its slot: a held chart
`E_a`, a matching `M_a` and a tolerance `β_a` (`lastHeld`, `lastMatch`, `lastTol`). In row `i`, the
comparison of a title `l` against the matched title `m = M_a i` is a signed comparison of pieces of
`W_a`. The plain list `P = L_{im} ++ g_l` enters with weight `+1`, the plain list
`Q = L_{il} ++ g_m` with weight `-1`, and each held slot `e` with the coefficient
`cf_e = β_a r_e + ρ_{e,m} - ρ_{e,l} ∈ [-1, 1]`, where `r_e` is its residual and `ρ_e` its refund
rates (`cfOf`).

* In the child reader `μ` of row `i`, this comparison is at most `0`, because the child's account
  bounds every comparison of the call's graph (`last_full_graph`, `child_signed`).
* In the row's own measure `ν`, the comparison is the row's excess over `β_a` times the effective
  value, beyond the compression error `b_i`, as long as the debit of the matched title is not
  clipped (`call_signed`).
* A clipped matched debit is worth at most `2 μ(W_a)` to the child reader (`child_clip`), so it is
  a large comparison of its own.

Before we can use these, we collect the facts about the held chart that the bisection needs
(`lastHeld_facts`): its slots lie in `W_a` and are disjoint, its refund rates are nonnegative, its
residuals are at least `N^{-84}`, and `0 ≤ β_a ≤ 1`. -/

section LastOf

variable {n K k : ℕ}

/-- The held chart of the account that the last of `steps` leaves. -/
def heldOf (steps : List (ChildStep n K k)) : List (TK.WeightedSlot (Fin k)) :=
  match steps.getLast? with
  | some t => lastHeld t
  | none => []

/-- The matching of that account. -/
def matchOf (steps : List (ChildStep n K k)) : Fin k ≃ Fin k :=
  match steps.getLast? with
  | some t => lastMatch t
  | none => Equiv.refl _

/-- The tolerance of that account. -/
noncomputable def tolOf (K k j : ℕ) (steps : List (ChildStep n K k)) : ℝ :=
  match steps.getLast? with
  | some t => lastTol K k j t
  | none => 0

lemma heldOf_eq {steps : List (ChildStep n K k)} {t : ChildStep n K k}
    (h : steps.getLast? = some t) : heldOf steps = lastHeld t := by
  unfold heldOf; rw [h]

lemma matchOf_eq {steps : List (ChildStep n K k)} {t : ChildStep n K k}
    (h : steps.getLast? = some t) : matchOf steps = lastMatch t := by
  unfold matchOf; rw [h]

lemma tolOf_eq {steps : List (ChildStep n K k)} {t : ChildStep n K k}
    (h : steps.getLast? = some t) (j : ℕ) : tolOf K k j steps = lastTol K k j t := by
  unfold tolOf; rw [h]

/-- The coefficient of a held slot in row `i`'s comparison of `l` against `m`. -/
noncomputable def cfOf (β : ℝ) (m l : Fin k) (e : TK.WeightedSlot (Fin k)) : ℝ :=
  β * TK.wslotResidual e + e.refund m - e.refund l

/-- What the bisection needs of a held chart. -/
structure HeldFacts (W : Set ℝ) (E : List (TK.WeightedSlot (Fin k))) (β : ℝ) : Prop where
  sub : ∀ e ∈ E, e.slot.toSet ⊆ W
  pw : (E.map TK.WeightedSlot.slot).Pairwise fun S T => Disjoint S.toSet T.toSet
  ref : ∀ e ∈ E, ∀ l, 0 ≤ e.refund l
  res : ∀ e ∈ E, ypow k 84 ≤ TK.wslotResidual e
  β0 : 0 ≤ β
  β1 : β ≤ 1

lemma refund_le_sub_res {e : TK.WeightedSlot (Fin k)} (h : ∀ l, 0 ≤ e.refund l) (l : Fin k) :
    e.refund l ≤ 1 - TK.wslotResidual e := by
  unfold TK.wslotResidual
  have := Finset.single_le_sum (fun l' _ => h l') (Finset.mem_univ l)
  linarith

lemma HeldFacts.res_nonneg {W : Set ℝ} {E : List (TK.WeightedSlot (Fin k))} {β : ℝ}
    (h : HeldFacts W E β) (hk : 1 ≤ k) {e : TK.WeightedSlot (Fin k)} (he : e ∈ E) :
    0 ≤ TK.wslotResidual e :=
  (ypow_pos hk 84).le.trans (h.res e he)

/-- The coefficients of a held chart lie in `[-1, 1]`. -/
lemma HeldFacts.cf_abs {W : Set ℝ} {E : List (TK.WeightedSlot (Fin k))} {β : ℝ}
    (h : HeldFacts W E β) (hk : 1 ≤ k) (m l : Fin k) {e : TK.WeightedSlot (Fin k)} (he : e ∈ E) :
    |cfOf β m l e| ≤ 1 := by
  have hr0 := h.res_nonneg hk he
  have hm := refund_le_sub_res (h.ref e he) m
  have hl := refund_le_sub_res (h.ref e he) l
  have hm0 := h.ref e he m
  have hl0 := h.ref e he l
  have hβr : β * TK.wslotResidual e ≤ TK.wslotResidual e :=
    mul_le_of_le_one_left hr0 h.β1
  have hβr0 : 0 ≤ β * TK.wslotResidual e := mul_nonneg h.β0 hr0
  unfold cfOf
  rw [abs_le]
  constructor <;> linarith

/-- The physical value of a held chart is at most `N^{84}` times its effective value. -/
lemma HeldFacts.sum_le_effVal {W : Set ℝ} {E : List (TK.WeightedSlot (Fin k))} {β : ℝ}
    (h : HeldFacts W E β) (v : CakeValuation) :
    ypow k 84 * (E.map fun e => v.val e.slot.toSet).sum ≤ TK.wslotEffVal v E := by
  unfold TK.wslotEffVal
  rw [← List.sum_map_mul_left]
  refine List.sum_le_sum fun e he => ?_
  exact mul_le_mul_of_nonneg_right (h.res e he) (v.val_nonneg _)

/-- The physical value of a disjoint held chart in `W` is at most the value of `W`. -/
lemma HeldFacts.sum_le_W {W : Set ℝ} {E : List (TK.WeightedSlot (Fin k))} {β : ℝ}
    (h : HeldFacts W E β) (v : CakeValuation) :
    (E.map fun e => v.val e.slot.toSet).sum ≤ v.val W := by
  have h1 := val_slotListSet_of_pw v h.pw
  rw [List.map_map] at h1
  have e1 : (E.map fun e => v.val e.slot.toSet) =
      (E.map ((fun S : CakeSlot => v.val S.toSet) ∘ TK.WeightedSlot.slot)) := rfl
  rw [e1, ← h1]
  refine v.val_mono ?_
  intro x hx
  simp only [TK.slotListSet, Set.mem_iUnion] at hx
  obtain ⟨S, hS, hx⟩ := hx
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hS
  exact h.sub e he hx

/-- A signed sum over a held chart splits into its three parts. -/
lemma sum_cf_split (β : ℝ) (m l : Fin k) (x : TK.WeightedSlot (Fin k) → ℝ) :
    ∀ E : List (TK.WeightedSlot (Fin k)),
      (E.map fun e => cfOf β m l e * x e).sum =
        β * (E.map fun e => TK.wslotResidual e * x e).sum +
          (E.map fun e => e.refund m * x e).sum - (E.map fun e => e.refund l * x e).sum
  | [] => by simp
  | e :: E => by
      simp only [List.map_cons, List.sum_cons, sum_cf_split β m l x E]
      unfold cfOf
      ring

variable {C_w : ℝ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {j₀ : ℕ}
  {st : DensePrelimState n K k} {ext : DenseAuditExtData n K k}

/-- **The held chart of the last child, and its matching.** Its slots lie in the child's slot and
are disjoint, its refund rates are nonnegative, its residuals are at least `N^{-84}`, its tolerance
lies in `[0, 1]`, and its matching uses edges of the call's graph. -/
theorem lastHeld_facts (hinp : inp.Valid j₀ V) (hdense : inp.j ≤ GlobalComplexity.levelsH K)
    (hst : st.Valid j₀ V inp) (a : Fin 2) {steps : List (ChildStep n K k)}
    (hrec : LayoutRecord.Valid C_w j₀ V inp (st.layout a).child steps) {t : ChildStep n K k}
    (ht : steps.getLast? = some t) :
    HeldFacts (st.layout a).child.W_slot.toSet (lastHeld t) (lastTol K k inp.j t) ∧
      ∀ i, (i, lastMatch t i) ∈ inp.G.edges := by
  have hlev := childLevel hinp hdense
  have hk := hlev.hk
  have hF := lastFacts hrec ht
  have hGc : (st.layout a).child.G = inp.G := (hst.child_frame a).2.2.2
  have hgr : t.input.G.edges ⊆ inp.G.edges := by have := hF.graph; rwa [hGc] at this
  have hcov := hF.cover
  have hs := hF.sem
  have ha0 : 0 ≤ a_tol TK.A_trial k (inp.j + 1) / k := by
    have := a_tol_nonneg hk TK.A_trial (inp.j + 1); positivity
  have hu1 : u_cont_tol TK.T_trial K k (inp.j + 1) ≤ 1 := hlev.u_le_a.trans hlev.a_le_one
  have hplain : ∀ S : CakeSlot, ∀ e ∈ [plainSlot (k := k) S], ypow k 84 ≤ TK.wslotResidual e := by
    intro S e he
    rw [List.mem_singleton] at he; subst he
    simp only [TK.wslotResidual, plainSlot, Finset.sum_const_zero, sub_zero]
    exact ypow_le_one hk 84
  rcases hto : t.out with ⟨g, M⟩ | ⟨g, T, G', M', newA⟩ | ⟨acct, kind⟩ | ⟨D, i₁, i₂⟩
  · obtain ⟨h1, h2, h3⟩ := last_of_done (K := K) hto inp.j
    rw [h1, h2, h3]
    rw [hto] at hs
    refine ⟨⟨fun e he => (List.not_mem_nil he).elim, List.Pairwise.nil,
      fun e he => (List.not_mem_nil he).elim, fun e he => (List.not_mem_nil he).elim, le_rfl,
      zero_le_one⟩, fun i => hgr (hs.2.1 i)⟩
  · obtain ⟨h1, h2, h3⟩ := last_of_cont (K := K) hto inp.j
    rw [h1, h2, h3]
    rw [hto] at hs hcov
    have hT : T.toSet ⊆ (st.layout a).child.W_slot.toSet :=
      (subset_slotListSet List.mem_cons_self).trans hcov.rest_subset
    refine ⟨⟨fun e he => ?_, List.pairwise_singleton _ _, fun e he l => ?_, hplain T,
      hlev.u_nonneg, hu1⟩, fun i => hgr (hs.2.2.1 (hs.2.2.2.2.1 i))⟩
    · rw [List.mem_singleton] at he; subst he; exact hT
    · rw [List.mem_singleton] at he; subst he; simp [plainSlot]
  · obtain ⟨h1, h2, h3⟩ := last_of_div (K := K) hto inp.j
    rw [h1, h2, h3]
    rw [hto] at hs hcov
    obtain ⟨hV, -⟩ := hs
    refine ⟨⟨fun e he => ?_, hcov.rest_pw, hV.refund_nonneg, fun e he => ?_, ha0,
      hlev.a_le_one⟩, fun i => hgr (hV.G_div_sub (hV.matching i))⟩
    · exact (subset_slotListSet (List.mem_map_of_mem he)).trans hcov.rest_subset
    · rw [← floor_eq]; exact hV.residual_floor e he
  · obtain ⟨h1, h2, h3⟩ := last_of_disc (K := K) hto inp.j
    rw [h1, h2, h3]
    rw [hto] at hs hcov
    have hcar := tail_carved hinp hrec ht hto
    have hWc : t.input.W_slot.toSet ⊆ (st.layout a).child.W_slot.toSet :=
      (subset_slotListSet List.mem_cons_self).trans hcov.rest_subset
    refine ⟨⟨fun e he => ?_, ?_, fun e he l => ?_, fun e he => ?_, hlev.u_nonneg, hu1⟩,
      fun i => hgr (hF.valid.matching i)⟩
    · simp only [carveE, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl
      · exact (CakeSlot.prefixAt_subset _ _).trans hWc
      · exact hs.1.trans hWc
      · exact (CakeSlot.suffixAt_subset _ _).trans hWc
    · rw [carveE_slots]; exact carve_pw hcar
    · simp only [carveE, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl <;> simp
    · have : TK.wslotResidual e = 1 := by
        simp only [carveE, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl <;> simp [TK.wslotResidual]
      rw [this]; exact ypow_le_one hk 84

/-- The child's score of title `x` in row `i`, on recut grants, in list form. -/
lemma chain_list (hst : st.Valid j₀ V inp) (hext : DenseAuditExtValid j₀ V inp st ext)
    (a : Fin 2) (steps : List (ChildStep n K k)) {cg : Fin k → List CakeSlot}
    (hpw : ∀ x, (intactGrants st a cg x).Pairwise fun S T => Disjoint S.toSet T.toSet)
    (hval : ∀ i x, (i, x) ∈ inp.G.edges →
      (V ((st.layout a).child.reader i)).val (TK.slotListSet (cg x)) =
        listVal (V ((st.layout a).child.reader i)) (listGrants steps x))
    {i x : Fin k} (hix : (i, x) ∈ inp.G.edges) :
    chainScore V (st.layout a).child.reader (st.layout a).child.A_mod steps i x =
      -listVal (V (inp.reader (rch st a i))) (ext.debits a i x) +
        listVal (V (inp.reader (rch st a i))) (cg x) := by
  rw [← childSc_eq_chain hst hext a steps hval hix]
  unfold childSc EnclosedLevelInput.mval
  have h := hpw x
  unfold intactGrants at h
  rw [val_slotListSet_of_pw _ (List.pairwise_append.mp h).2.1]
  rfl

/-- **A row's comparison in the child's model** (Section F.5, `μ`-order). The child reader of
row `i` values the signed comparison of `l` against the matched title at most `0`. -/
theorem child_signed (hinp : inp.Valid j₀ V) (hdense : inp.j ≤ GlobalComplexity.levelsH K)
    (hst : st.Valid j₀ V inp) (hext : DenseAuditExtValid j₀ V inp st ext) (a : Fin 2)
    {β' : Type*} [DecidableEq β'] {blk : Fin k → β'} {steps : List (ChildStep n K k)}
    (hrec : LayoutRecord.Valid C_w j₀ V inp (st.layout a).child steps)
    {recut : Fin k → List CakeSlot} (hok : RecutOK V st blk a steps recut)
    (hnl : NoLift V inp steps)
    (hfree : ∀ i, ∃ x₀, (i, x₀) ∈ inp.G.edges ∧ ext.debits a i x₀ = [])
    {t : ChildStep n K k} (ht : steps.getLast? = some t) {i l : Fin k}
    (hil : (i, l) ∈ inp.G.edges) :
    listVal (V (inp.reader (rch st a i))) (ext.debits a i (lastMatch t i) ++ recut l) -
        listVal (V (inp.reader (rch st a i))) (ext.debits a i l ++ recut (lastMatch t i)) ≤
      ((lastHeld t).map fun e => cfOf (lastTol K k inp.j t) (lastMatch t i) l e *
        (V (inp.reader (rch st a i))).val e.slot.toSet).sum := by
  obtain ⟨hpw, -, hval⟩ := recut_transfer_facts hst hrec hok
  have hLB := last_full_graph hinp hdense hst hext a hrec hnl hfree t ht i l hil
  have hm := (lastHeld_facts hinp hdense hst a hrec ht).2 i
  have hr : V ((st.layout a).child.reader i) = V (inp.reader (rch st a i)) := by
    rw [reader_rch hst a i]
  rw [chain_list hst hext a steps hpw hval hil, chain_list hst hext a steps hpw hval hm] at hLB
  rw [hr] at hLB
  rw [sum_cf_split, listVal_append, listVal_append]
  unfold TK.wslotRefundVal TK.wslotEffVal at hLB
  linarith

/-- **A row's comparison in the call's measures** (Section F.5, Lemma F.1 with the old scores).
If the matched debit is not clipped, the row's excess beyond the compression error is the row's
value of the signed comparison. -/
theorem call_signed (hext : DenseAuditExtValid j₀ V inp st ext) (a : Fin 2)
    {cg : Fin k → List CakeSlot}
    (hpw : ∀ x, (intactGrants st a cg x).Pairwise fun S T => Disjoint S.toSet T.toSet)
    (E : List (TK.WeightedSlot (Fin k))) (β : ℝ) {i l m : Fin k} (hil : (i, l) ∈ inp.G.edges)
    (him : (i, m) ∈ inp.G.edges)
    (hunc : listVal (V (inp.reader i)) (ext.debits a i m) <
      4 * inp.mval V i (st.layout a).child.W_slot.toSet) :
    effScoreOf V inp (intactGrants st a cg) E i l - effScoreOf V inp (intactGrants st a cg) E i m -
        β * TK.wslotEffVal (V (inp.reader i)) E - st.bErr i ≤
      listVal (V (inp.reader i)) (ext.debits a i m ++ cg l) -
        listVal (V (inp.reader i)) (ext.debits a i l ++ cg m) -
        (E.map fun e => cfOf β m l e * (V (inp.reader i)).val e.slot.toSet).sum := by
  unfold effScoreOf
  rw [score_intact hext a hpw hil, score_intact hext a hpw him]
  have hU := hext.parent_table_le a i l hil
  have hL := hext.parent_table_ge a i m him hunc
  have hg : ∀ x, inp.mval V i (TK.slotListSet (cg x)) = listVal (V (inp.reader i)) (cg x) := by
    intro x
    have h := hpw x
    unfold intactGrants at h
    unfold EnclosedLevelInput.mval
    rw [val_slotListSet_of_pw _ (List.pairwise_append.mp h).2.1]
    rfl
  rw [hg, hg, sum_cf_split, listVal_append, listVal_append]
  unfold TK.wslotRefundVal TK.wslotEffVal
  linarith

/-- **A matched debit is worth at most `2 μ(W_a)` to the child reader.** The row has an entry title
without debit, and the child's account bounds its comparison with the matched title. -/
theorem child_clip (hinp : inp.Valid j₀ V) (hdense : inp.j ≤ GlobalComplexity.levelsH K)
    (hst : st.Valid j₀ V inp) (hext : DenseAuditExtValid j₀ V inp st ext) (a : Fin 2)
    {β' : Type*} [DecidableEq β'] {blk : Fin k → β'} {steps : List (ChildStep n K k)}
    (hrec : LayoutRecord.Valid C_w j₀ V inp (st.layout a).child steps)
    {recut : Fin k → List CakeSlot} (hok : RecutOK V st blk a steps recut)
    (hnl : NoLift V inp steps)
    (hfree : ∀ i, ∃ x₀, (i, x₀) ∈ inp.G.edges ∧ ext.debits a i x₀ = [])
    {t : ChildStep n K k} (ht : steps.getLast? = some t) (i : Fin k) :
    listVal (V (inp.reader (rch st a i))) (ext.debits a i (lastMatch t i)) ≤
      2 * (V (inp.reader (rch st a i))).val (st.layout a).child.W_slot.toSet := by
  have hk : 1 ≤ k := (childLevel hinp hdense).hk
  obtain ⟨hpw, hcgW, hval⟩ := recut_transfer_facts hst hrec hok
  obtain ⟨x₀, hx₀, hdeb⟩ := hfree i
  obtain ⟨hH, hM⟩ := lastHeld_facts hinp hdense hst a hrec ht
  have hLB := last_full_graph hinp hdense hst hext a hrec hnl hfree t ht i x₀ hx₀
  have hr : V ((st.layout a).child.reader i) = V (inp.reader (rch st a i)) := by
    rw [reader_rch hst a i]
  rw [chain_list hst hext a steps hpw hval hx₀, chain_list hst hext a steps hpw hval (hM i)] at hLB
  rw [hr, hdeb] at hLB
  set μ := V (inp.reader (rch st a i))
  set E := lastHeld t
  set β := lastTol K k inp.j t
  set m := lastMatch t i
  have hg0 : 0 ≤ listVal μ (recut x₀) := listVal_nonneg _ _
  have hrf0 : 0 ≤ TK.wslotRefundVal μ E x₀ := by
    unfold TK.wslotRefundVal
    exact List.sum_nonneg fun y hy => by
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hy
      exact mul_nonneg (hH.ref e he x₀) (μ.val_nonneg _)
  -- the matched refund and the tolerance fit the physical value of the held chart
  have hfit : β * TK.wslotEffVal μ E + TK.wslotRefundVal μ E m ≤ μ.val (st.layout a).child.W_slot.toSet := by
    have h1 : β * TK.wslotEffVal μ E + TK.wslotRefundVal μ E m ≤
        (E.map fun e => μ.val e.slot.toSet).sum := by
      unfold TK.wslotEffVal TK.wslotRefundVal
      rw [← List.sum_map_mul_left, ← List.sum_map_add]
      refine List.sum_le_sum fun e he => ?_
      have hr0 := hH.res_nonneg hk he
      have hm' := refund_le_sub_res (hH.ref e he) m
      have hv := μ.val_nonneg e.slot.toSet
      have : β * TK.wslotResidual e ≤ TK.wslotResidual e := mul_le_of_le_one_left hr0 hH.β1
      nlinarith
    exact h1.trans (hH.sum_le_W μ)
  have hgm : listVal μ (recut m) ≤ μ.val (st.layout a).child.W_slot.toSet := by
    have h := hpw m
    unfold intactGrants at h
    unfold listVal
    rw [← val_slotListSet_of_pw _ (List.pairwise_append.mp h).2.1]
    exact μ.val_mono (hcgW m)
  simp only [listVal, List.map_nil, List.sum_nil, neg_zero, zero_add] at hLB
  unfold listVal at hg0 hgm ⊢
  linarith

end LastOf
/-! ## Part 5: The open stages of the probe

We now run the probe on both layouts. We want every row to know how far its shortfall in each
layout exceeds what the child's account allows, so we first read, for each layout `a`, the held
chart of its last child in every reader and the recut grants of every title in its readers
(`OracleDenseG3F5Bridge.readRestore`), and the working slot in every reader. From these exact
readings, each row knows its shortfall in each layout, and its excess beyond the tolerance of the
child's account, the slack `ξ` and the compression error `b_i` (`obsExc`). The row's open demand
is the larger excess, if it is positive (`Dof`). Two stages act on it.

* *Clipped matched debits* (`clipStep`). A matched debit worth more than twice the child's slot to
  the row is aligned against two copies of the child's slot. By `child_clip`, the child reader
  values the two lists in the opposite order, so the witness is a discrepancy.
* *The rows' witnesses* (`rowStep`). A row with a positive demand runs `rowWit` on the comparison
  that attains its larger excess. If its taxed demand exceeds the fit `F σ_i(W) / (200 k)`, the
  pieces of its witness are candidate discrepancies.

The guard stage of Part 8 adds the guard excesses, and Part 10 checks all candidates and assembles
the probe. -/

section Probe

variable {n K k : ℕ}

/-- **A signed witness of a row** (Lemmas F.1 and A.4): a slot `X` of the child's slot of layout
`lay` and a slot `Y` of its spare host, of equal value for the row `r_other` whose measure the child
reads the row in. -/
structure SignedRecutWit (k : ℕ) where
  lay : Fin 2
  r_other : Fin k
  X : CakeSlot
  Y : CakeSlot

/-- **The result of the probe**: the rows' demands and their witnesses. -/
structure RecutProbeRes (k : ℕ) where
  D_tr : Fin k → ℝ
  wit : Fin k → Option (SignedRecutWit k)

/-- The multiplier of the witnesses, `N^4`. -/
noncomputable def C_probe (k : ℕ) : ℝ := (ypow k 4)⁻¹

/-- A row's effective score of title `l` in layout `a`, on the readings `o`. -/
noncomputable def obsEff (inp : EnclosedLevelInput n K k) (ext : DenseAuditExtData n K k)
    (a : Fin 2) (E : List (TK.WeightedSlot (Fin k))) (cg : Fin k → List CakeSlot)
    (o : RestoreObs n k) (i l : Fin k) : ℝ :=
  obsSC inp (ext.placedVal a) cg o i l + obsRF inp E o i l

/-- A row's excess in layout `a` on the readings `o`: its shortfall beyond the tolerance of the
child's account and the slack `ξ` times the effective value, and the compression error. -/
noncomputable def obsExc (inp : EnclosedLevelInput n K k) (st : DensePrelimState n K k)
    (ext : DenseAuditExtData n K k) (a : Fin 2) (steps : List (ChildStep n K k))
    (cg : Fin k → List CakeSlot) (o : RestoreObs n k) (i : Fin k) : ℝ :=
  inp.G.rowShortfall (obsEff inp ext a (heldOf steps) cg o) (matchOf steps) i -
    (tolOf K k inp.j steps + xiTol k) * obsEV inp (heldOf steps) o i - st.bErr i

/-- The demand of a row: its larger excess, if positive. -/
noncomputable def Dof (inp : EnclosedLevelInput n K k) (st : DensePrelimState n K k)
    (ext : DenseAuditExtData n K k) (steps : Fin 2 → List (ChildStep n K k))
    (recut : Fin 2 → Fin k → List CakeSlot) (obs : Fin 2 → RestoreObs n k) (i : Fin k) : ℝ :=
  max 0 (max (obsExc inp st ext 0 (steps 0) (recut 0) (obs 0) i)
    (obsExc inp st ext 1 (steps 1) (recut 1) (obs 1) i))

open Classical in
/-- The layout that attains a row's larger excess. -/
noncomputable def astar (inp : EnclosedLevelInput n K k) (st : DensePrelimState n K k)
    (ext : DenseAuditExtData n K k) (steps : Fin 2 → List (ChildStep n K k))
    (recut : Fin 2 → Fin k → List CakeSlot) (obs : Fin 2 → RestoreObs n k) (i : Fin k) : Fin 2 :=
  if obsExc inp st ext 0 (steps 0) (recut 0) (obs 0) i <
      obsExc inp st ext 1 (steps 1) (recut 1) (obs 1) i then 1 else 0

open Classical in
/-- A neighbor of row `i` with the largest value of `f`, or `i` if there is none. -/
noncomputable def argmaxN (G : BipOpenGraph (Fin k) (Fin k)) (f : Fin k → ℝ) (i : Fin k) : Fin k :=
  if h : (G.neighbors i).Nonempty then (Finset.exists_max_image _ f h).choose else i

lemma argmaxN_spec {G : BipOpenGraph (Fin k) (Fin k)} (f : Fin k → ℝ) {i : Fin k}
    (h : (G.neighbors i).Nonempty) :
    (i, argmaxN G f i) ∈ G.edges ∧ ∀ l, (i, l) ∈ G.edges → f l ≤ f (argmaxN G f i) := by
  classical
  unfold argmaxN
  rw [dite_eq_left h]
  obtain ⟨hmem, hmax⟩ := (Finset.exists_max_image _ f h).choose_spec
  exact ⟨BipOpenGraph.mem_neighbors.mp hmem, fun l hl => hmax l (BipOpenGraph.mem_neighbors.mpr hl)⟩

/-- A row's shortfall is attained at the neighbor of largest score. -/
lemma rowShortfall_eq_argmax {G : BipOpenGraph (Fin k) (Fin k)} (A : Fin k → Fin k → ℝ)
    (M : Fin k ≃ Fin k) {i : Fin k} (h : (G.neighbors i).Nonempty) :
    G.rowShortfall A M i = A i (argmaxN G (A i) i) - A i (M i) := by
  obtain ⟨hmem, hmax⟩ := argmaxN_spec (A i) h
  refine le_antisymm ?_ (BipOpenGraph.sub_le_rowShortfall A M hmem)
  unfold BipOpenGraph.rowShortfall
  rw [dite_eq_left h]
  exact Finset.sup'_le _ _ fun l hl => by
    have := hmax l (BipOpenGraph.mem_neighbors.mp hl)
    linarith

/-- A row's shortfall depends only on the scores of its neighbors and of its matched title. -/
lemma rowShortfall_congr {G : BipOpenGraph (Fin k) (Fin k)} {A A' : Fin k → Fin k → ℝ}
    (M : Fin k ≃ Fin k) {i : Fin k} (h : ∀ l, (i, l) ∈ G.edges → A i l = A' i l)
    (hm : (i, M i) ∈ G.edges) : G.rowShortfall A M i = G.rowShortfall A' M i := by
  unfold BipOpenGraph.rowShortfall
  split_ifs with hne
  · exact Finset.sup'_congr hne rfl fun l hl => by
      rw [h l (BipOpenGraph.mem_neighbors.mp hl), h (M i) hm]
  · rfl

open Classical in
/-- **The clip test of row `i` in layout `a`.** If the matched debit is worth more than twice the
child's slot to the row, align it against two copies of the child's slot, and return the two
pieces of the witness as candidate discrepancies. -/
noncomputable def clipStep (inp : EnclosedLevelInput n K k) (st : DensePrelimState n K k)
    (ext : DenseAuditExtData n K k) (spareHost : Fin 2 → CakeSlot)
    (steps : Fin 2 → List (ChildStep n K k)) (a : Fin 2) (i : Fin k) :
    RWTree n (List (CakeSlot × Fin k × Fin k)) :=
  (readListV (inp.reader i) (ext.debits a i (matchOf (steps a) i))).bind fun vd =>
    (readSlot1 (inp.reader i) (st.layout a).child.W_slot).bind fun vw =>
      if 2 * vw < vd then
        (OracleEncBotDebitLay.auditE (inp.reader (rch st a i)) (inp.reader i)
            (st.layout a).child.W_slot (spareHost a)
            [(st.layout a).child.W_slot, (st.layout a).child.W_slot]
            (ext.debits a i (matchOf (steps a) i))).map fun XY =>
          [(XY.1, i, rch st a i), (XY.2, i, rch st a i)]
      else .pure []

/-- The data of the comparison that a row probes in layout `a`: the title `l` of largest score,
and the matched title `m`. -/
noncomputable def lstar (inp : EnclosedLevelInput n K k) (ext : DenseAuditExtData n K k)
    (steps : Fin 2 → List (ChildStep n K k)) (recut : Fin 2 → Fin k → List CakeSlot)
    (obs : Fin 2 → RestoreObs n k) (a : Fin 2) (i : Fin k) : Fin k :=
  argmaxN inp.G (obsEff inp ext a (heldOf (steps a)) (recut a) (obs a) i) i

open Classical in
/-- **The witness of row `i`.** A row with a positive demand runs `rowWit` on the comparison that
attains its larger excess. If the taxed demand exceeds the fit `F σ_i(W) / (200 k)` (read in
`fW`), the two pieces of the witness are candidate discrepancies. -/
noncomputable def rowStep (inp : EnclosedLevelInput n K k) (st : DensePrelimState n K k)
    (ext : DenseAuditExtData n K k) (spareHost : Fin 2 → CakeSlot)
    (steps : Fin 2 → List (ChildStep n K k)) (recut : Fin 2 → Fin k → List CakeSlot)
    (obs : Fin 2 → RestoreObs n k) (fW : Fin n → ℝ) (i : Fin k) :
    RWTree n (Option (SignedRecutWit k) × List (CakeSlot × Fin k × Fin k)) :=
  if Dof inp st ext steps recut obs i ≤ 0 then .pure (none, [])
  else
    let a := astar inp st ext steps recut obs i
    let m := matchOf (steps a) i
    let l := lstar inp ext steps recut obs a i
    (rowWit (inp.reader (rch st a i)) (inp.reader i) (st.layout a).child.W_slot (spareHost a)
        (depthS k) (cfOf (tolOf K k inp.j (steps a)) m l) (heldOf (steps a))
        (ext.debits a i m ++ recut a l) (ext.debits a i l ++ recut a m)).map fun XY =>
      (some ⟨a, rch st a i, XY.1, XY.2⟩,
        if Fm k * fW (inp.reader i) / (200 * k) < KtaxF k * Dof inp st ext steps recut obs i then
          [(XY.1, i, rch st a i), (XY.2, i, rch st a i)]
        else [])

lemma length_flatMap_le {α β : Type*} (f : α → List β) (c : ℕ) (hf : ∀ x, (f x).length ≤ c) :
    ∀ L : List α, (L.flatMap f).length ≤ L.length * c
  | [] => by simp
  | x :: L => by
      simp only [List.flatMap_cons, List.length_append, List.length_cons]
      have := length_flatMap_le f c hf L
      have := hf x
      nlinarith

end Probe

/-! ## Part 6: What the stages of the probe guarantee

We collect the hypotheses of the probe in `ProbeHyp`: the facts of the preliminary stage, the
spare hosts of Lemma A.4, and what the stages before the hand-off guarantee about both layouts
(their records, the recut, the failed lifts and the failed restorations, and the extended
fragmentation invariant of the intact grants). A witness pair with a large gap is a discrepancy (`pair_disc`), so a clipped
matched debit is found by its clip test (`clipStep_spec`). A row with a positive demand gets a
witness that covers the demand once its matched debits are not clipped (`rowStep_spec`). -/

section Stages

variable {n K k : ℕ} {C_w : ℝ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k}
  {j₀ : ℕ} {st : DensePrelimState n K k} {ext : DenseAuditExtData n K k}

/-- **The hypotheses of the probe.** -/
structure ProbeHyp (C_w : ℝ) (j₀ : ℕ) (V : Fin n → CakeValuation) (inp : EnclosedLevelInput n K k)
    (st : DensePrelimState n K k) (ext : DenseAuditExtData n K k) {β : Type*} [DecidableEq β]
    (blk : Fin k → β) (spareHost : Fin 2 → CakeSlot) (steps : Fin 2 → List (ChildStep n K k))
    (recut : Fin 2 → Fin k → List CakeSlot) : Prop where
  inp_valid : inp.Valid j₀ V
  dense : inp.j ≤ GlobalComplexity.levelsH K
  st_valid : st.Valid j₀ V inp
  ext_valid : DenseAuditExtValid j₀ V inp st ext
  free : ∀ a i, ∃ x₀, (i, x₀) ∈ inp.G.edges ∧ ext.debits a i x₀ = []
  spare_sub : ∀ a, (spareHost a).toSet ⊆ inp.W_slot.toSet
  spare_disj : ∀ a, Disjoint (st.layout a).child.W_slot.toSet (spareHost a).toSet
  spare_fit : ∀ a r, (V (inp.reader r)).val (st.layout a).child.W_slot.toSet / 2 ≤
    (V (inp.reader r)).val (spareHost a).toSet
  record : ∀ a, LayoutRecord.Valid C_w j₀ V inp (st.layout a).child (steps a)
  div_len : ∀ a, ∀ t ∈ steps a, ∀ acct kind, t.out = .earlyDivision acct kind →
    acct.E.length ≤ divSlotCap K (inp.j + 1)
  recut_ok : ∀ a, RecutOK V st blk a (steps a) (recut a)
  no_lift : ∀ a, NoLift V inp (steps a)
  frag : ∀ a, DenseGrantsFrag2 K inp.j inp.G inp.reader blk (intactGrants st a (recut a))
  keep_fails : ∀ a, KeepFails V inp st a (steps a) (recut a)

variable {β : Type*} [DecidableEq β] {blk : Fin k → β} {spareHost : Fin 2 → CakeSlot}
  {steps : Fin 2 → List (ChildStep n K k)} {recut : Fin 2 → Fin k → List CakeSlot}

lemma ProbeHyp.hk (h : ProbeHyp C_w j₀ V inp st ext blk spareHost steps recut) : 1 ≤ k :=
  le_trans (by norm_num) h.inp_valid.two_le_k

lemma ProbeHyp.last (h : ProbeHyp C_w j₀ V inp st ext blk spareHost steps recut) (a : Fin 2) :
    ∃ t, (steps a).getLast? = some t := by
  obtain ⟨s, rest, hsteps, -⟩ := (h.record a).head
  rw [hsteps, List.getLast?_eq_some_getLast (List.cons_ne_nil _ _)]
  exact ⟨_, rfl⟩

/-- The held chart of the last child has at most `divSlotCap K (j + 1)` slots. -/
lemma ProbeHyp.held_len (h : ProbeHyp C_w j₀ V inp st ext blk spareHost steps recut) (a : Fin 2) :
    (heldOf (steps a)).length ≤ divSlotCap K (inp.j + 1) := by
  have h100 := hundred_le_divSlotCap K (inp.j + 1)
  obtain ⟨t, ht⟩ := h.last a
  rw [heldOf_eq ht]
  unfold lastHeld
  rcases hto : t.out with ⟨g, M⟩ | ⟨g, T, G', M', newA⟩ | ⟨acct, kind⟩ | ⟨D, i₁, i₂⟩
  · simp
  · simp; omega
  · exact h.div_len a t (List.mem_of_getLast? ht) acct kind hto
  · simp [carveE]; omega

/-- The child's slot is worth at least `F / 2` of the call's slot to every row. -/
lemma ProbeHyp.slot_pos (h : ProbeHyp C_w j₀ V inp st ext blk spareHost steps recut) (a : Fin 2)
    (i : Fin k) : F_slot k / 2 * inp.mval V i inp.W_slot.toSet ≤
      inp.mval V i (st.layout a).child.W_slot.toSet :=
  h.ext_valid.slot_share a i

/-- **A pair with a large gap is a discrepancy.** If two slots of the call's slot have equal value
for row `r` and values for row `i` that differ by more than `2 N^{-18000}` of the row's value of the
call's slot, one of them is a discrepancy between `i` and `r`. -/
lemma pair_disc (hinp : inp.Valid j₀ V) {X Y : CakeSlot} (hX : X.toSet ⊆ inp.W_slot.toSet)
    (hY : Y.toSet ⊆ inp.W_slot.toSet) {i r : Fin k}
    (hμ : inp.mval V r X.toSet = inp.mval V r Y.toSet)
    (hg : 2 * ypow k 18000 * inp.mval V i inp.W_slot.toSet <
      |inp.mval V i X.toSet - inp.mval V i Y.toSet|) :
    DiscExact V inp (X, i, r) ∨ DiscExact V inp (Y, i, r) := by
  have hk : 1 ≤ k := le_trans (by norm_num) hinp.two_le_k
  have hwi := hinp.mval_pos i
  have hwr := hinp.mval_pos r
  have hy := ypow_pos hk 18000
  set wi := inp.mval V i inp.W_slot.toSet
  set wr := inp.mval V r inp.W_slot.toSet
  set dX := inp.mval V i X.toSet / wi - inp.mval V r X.toSet / wr
  set dY := inp.mval V i Y.toSet / wi - inp.mval V r Y.toSet / wr
  have hdiff : dX - dY = (inp.mval V i X.toSet - inp.mval V i Y.toSet) / wi := by
    simp only [dX, dY, hμ]; ring
  have hbig : 2 * ypow k 18000 < |dX - dY| := by
    rw [hdiff, abs_div, abs_of_pos hwi, lt_div_iff₀ hwi]
    exact hg
  have hne : ∀ S : CakeSlot, S.toSet ⊆ inp.W_slot.toSet →
      ypow k 18000 ≤ |inp.mval V i S.toSet / wi - inp.mval V r S.toSet / wr| →
      DiscExact V inp (S, i, r) := by
    intro S hS hd
    have hSne : S.toSet.Nonempty := by
      by_contra hne
      rw [Set.not_nonempty_iff_eq_empty] at hne
      simp only [EnclosedLevelInput.mval, hne, CakeValuation.val_empty, zero_div, sub_zero,
        abs_zero] at hd
      linarith
    have hc := Carved.of_subset hS hSne
    exact ⟨hc.left, hc.right, hd⟩
  by_cases hXd : ypow k 18000 ≤ |dX|
  · exact Or.inl (hne X hX hXd)
  · refine Or.inr (hne Y hY ?_)
    by_contra hYd
    have := abs_sub dX dY
    linarith [lt_of_not_ge hXd, lt_of_not_ge hYd]

/-- `F / 92 > 2 N^{-18000}`. -/
lemma clip_gap_big (hk : 1 ≤ k) : 2 * ypow k 18000 < F_slot k / 92 := by
  rw [Fslot_eq, ypow_add' k (rfl : 3 + 17997 = 18000)]
  have h1 := ypow_anti hk (show 1 ≤ 17997 by norm_num)
  have h2 := ypow_one_le hk
  have h3 := ypow_pos hk 3
  nlinarith

/-- **The clip test of a row finds a clipped matched debit**, within `91` queries. -/
theorem clipStep_spec (h : ProbeHyp C_w j₀ V inp st ext blk spareHost steps recut) (a : Fin 2)
    (i : Fin k) :
    RWTree.Spec V (fun cs => cs.length ≤ 2 ∧
        (∀ t, (steps a).getLast? = some t →
          4 * inp.mval V i (st.layout a).child.W_slot.toSet ≤
            listVal (V (inp.reader i)) (ext.debits a i (lastMatch t i)) →
          ∃ c ∈ cs, DiscExact V inp c))
      91 (clipStep inp st ext spareHost steps a i) := by
  classical
  have hk := h.hk
  have hinp := h.inp_valid
  obtain ⟨t, ht⟩ := h.last a
  set Wa := (st.layout a).child.W_slot with hWa
  set deb := ext.debits a i (matchOf (steps a) i) with hdebdef
  have hdeb : deb = ext.debits a i (lastMatch t i) := by rw [hdebdef, matchOf_eq ht]
  have hlen : deb.length ≤ 5 := h.ext_valid.debits_len a i _
  have hdsub : ∀ S ∈ deb, S.toSet ⊆ Wa.toSet := fun S hS => h.ext_valid.debits_sub a i _ S hS
  have hwpos : 0 < inp.mval V i Wa.toSet := by
    have := h.slot_pos a i
    have := hinp.mval_pos i
    have := Fm_pos hk
    unfold Fm at this
    rw [← Fslot_eq] at this
    nlinarith
  unfold clipStep
  refine RWTree.Spec.mono_budget (q₁ := deb.length + (1 +
    OracleEncBotDebitLay.auditECost ([Wa, Wa].length + deb.length))) ?_ (by
      unfold OracleEncBotDebitLay.auditECost; simp only [List.length_cons, List.length_nil]
      omega)
  refine (readListV_spec V (inp.reader i) deb).bind fun vd hvd => ?_
  refine (readSlot1_spec V (inp.reader i) Wa).bind fun vw hvw => ?_
  split_ifs with hlt
  · have hμ := child_clip hinp h.dense h.st_valid h.ext_valid a (h.record a) (h.recut_ok a)
      (h.no_lift a) (h.free a) ht i
    rw [← hdeb] at hμ
    refine (OracleEncBotDebitLay.auditE_spec V (inp.reader (rch st a i)) (inp.reader i) Wa
      (spareHost a) (h.spare_disj a) (h.spare_fit a (rch st a i)) [Wa, Wa] deb
      (fun S hS => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hS
                      rcases hS with rfl | rfl <;> exact le_rfl)
      hdsub (by simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
                unfold listVal at hμ; linarith)
      (by simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
          rw [hvd, hvw] at hlt; unfold listVal at hlt; linarith)).map fun XY hXY => ?_
    obtain ⟨hX, hY, heq, hgap⟩ := hXY
    refine ⟨by simp, fun t' ht' hclip => ?_⟩
    rw [ht'] at ht; cases ht
    rw [← hdeb] at hclip
    -- the witness has a gap of at least `F σ_i(W) / 92`
    have hden : (2 * (6 * (([Wa, Wa].length + deb.length : ℕ) : ℝ) + 4)) ≤ 92 := by
      have : (([Wa, Wa].length + deb.length : ℕ) : ℝ) ≤ 7 := by
        simp only [List.length_cons, List.length_nil]
        exact_mod_cast (show 0 + 1 + 1 + deb.length ≤ 7 by omega)
      linarith
    have hnum : 2 * inp.mval V i Wa.toSet ≤ (deb.map fun S => (V (inp.reader i)).val S.toSet).sum -
        ([Wa, Wa].map fun S => (V (inp.reader i)).val S.toSet).sum := by
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
      unfold listVal at hclip
      unfold EnclosedLevelInput.mval at hclip ⊢
      linarith
    have hpos : (0 : ℝ) < 2 * (6 * (([Wa, Wa].length + deb.length : ℕ) : ℝ) + 4) := by positivity
    have hg1 := div_le_of_le_mul_aux hpos hgap
    have hFW := h.slot_pos a i
    have hw0 := hinp.mval_pos i
    have hbig := clip_gap_big hk
    have hgap2 : 2 * ypow k 18000 * inp.mval V i inp.W_slot.toSet <
        |inp.mval V i XY.1.toSet - inp.mval V i XY.2.toSet| := by
      have hab := abs_nonneg ((V (inp.reader i)).val XY.1.toSet - (V (inp.reader i)).val XY.2.toSet)
      have h92 : 2 * inp.mval V i Wa.toSet ≤
          92 * |(V (inp.reader i)).val XY.1.toSet - (V (inp.reader i)).val XY.2.toSet| := by
        nlinarith
      unfold EnclosedLevelInput.mval
      unfold EnclosedLevelInput.mval at hFW h92 hw0
      nlinarith
    have hXW : XY.1.toSet ⊆ inp.W_slot.toSet := hX.trans (childSlot_sub h.st_valid a)
    have hYW : XY.2.toSet ⊆ inp.W_slot.toSet := hY.trans (h.spare_sub a)
    have hμeq : inp.mval V (rch st a i) XY.1.toSet = inp.mval V (rch st a i) XY.2.toSet := heq
    rcases pair_disc hinp hXW hYW hμeq hgap2 with hd | hd
    · exact ⟨_, List.mem_cons_self, hd⟩
    · exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, hd⟩
  · refine .pure ⟨by simp, fun t' ht' hclip => ?_⟩
    rw [ht'] at ht; cases ht
    rw [← hdeb] at hclip
    rw [hvd, hvw] at hlt
    unfold listVal at hclip hlt
    unfold EnclosedLevelInput.mval at hclip hwpos
    linarith

end Stages

/-! ### The witness of a row covers its demand -/

section RowSpec

variable {n K k : ℕ} {C_w : ℝ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k}
  {j₀ : ℕ} {st : DensePrelimState n K k} {ext : DenseAuditExtData n K k}
  {β : Type*} [DecidableEq β] {blk : Fin k → β} {spareHost : Fin 2 → CakeSlot}
  {steps : Fin 2 → List (ChildStep n K k)} {recut : Fin 2 → Fin k → List CakeSlot}

lemma Dof_nonneg (obs : Fin 2 → RestoreObs n k) (i : Fin k) :
    0 ≤ Dof inp st ext steps recut obs i := le_max_left _ _

/-- A positive demand is the excess of the layout `astar`. -/
lemma Dof_pos_eq {obs : Fin 2 → RestoreObs n k} {i : Fin k}
    (h : 0 < Dof inp st ext steps recut obs i) :
    Dof inp st ext steps recut obs i =
      obsExc inp st ext (astar inp st ext steps recut obs i)
        (steps (astar inp st ext steps recut obs i)) (recut (astar inp st ext steps recut obs i))
        (obs (astar inp st ext steps recut obs i)) i := by
  classical
  unfold Dof at h ⊢
  unfold astar
  have hpos : ∀ x : ℝ, 0 < max 0 x → max 0 x = x := fun x hx => by
    rcases lt_max_iff.mp hx with h' | h'
    · exact absurd h' (lt_irrefl 0)
    · exact max_eq_right h'.le
  split_ifs with hlt
  · rw [max_eq_right hlt.le] at h ⊢
    exact hpos _ h
  · rw [max_eq_left (le_of_not_gt hlt)] at h ⊢
    exact hpos _ h

/-- Every excess is at most the demand. -/
lemma obsExc_le_Dof (obs : Fin 2 → RestoreObs n k) (a : Fin 2) (i : Fin k) :
    obsExc inp st ext a (steps a) (recut a) (obs a) i ≤ Dof inp st ext steps recut obs i := by
  unfold Dof
  refine le_trans ?_ (le_max_right _ _)
  rcases Fin.exists_fin_two.mp ⟨a, rfl⟩ with rfl | rfl
  · exact le_max_left _ _
  · exact le_max_right _ _

/-- The readings give the exact effective scores of the intact layout. -/
lemma obsEff_eq (hext : DenseAuditExtValid j₀ V inp st ext) (a : Fin 2)
    {E : List (TK.WeightedSlot (Fin k))} {cg : Fin k → List CakeSlot} {o : RestoreObs n k}
    (ho : RestoreObs.OK V inp (E.map TK.WeightedSlot.slot) none cg o)
    (hpw : ∀ x, (intactGrants st a cg x).Pairwise fun S T => Disjoint S.toSet T.toSet)
    {i x : Fin k} (hix : (i, x) ∈ inp.G.edges) :
    obsEff inp ext a E cg o i x = effScoreOf V inp (intactGrants st a cg) E i x := by
  unfold obsEff effScoreOf
  rw [obsSC_eq ho (fg := intactGrants st a cg) (old := (st.layout a).placed) (fun _ => rfl) hpw
    (fun i l hil => hext.placedVal_eq a i l hil) hix, obsRF_eq ho]

/-- A title of a row's neighborhood has at most `21100 A_{j-1}` recut grants. -/
lemma ProbeHyp.recut_len (h : ProbeHyp C_w j₀ V inp st ext blk spareHost steps recut) (a : Fin 2)
    {i x : Fin k} (hix : (i, x) ∈ inp.G.edges) :
    ((recut a x).length : ℝ) ≤ 21100 * GlobalComplexity.budgetA K (inp.j - 1) := by
  classical
  have hinp := h.inp_valid
  set f : Fin k → Fin k := fun i' => if i' = i then x else inp.M₀ i'
  have hf : ∀ i', (i', f i') ∈ inp.G.edges := by
    intro i'
    by_cases hi : i' = i
    · subst hi; simp [f, hix]
    · simp only [f, hi, ite_false]; exact hinp.matching i'
  have hs := sum_rival_length_le hinp (h.frag a) f hf
  have h1 : (recut a x).length ≤ ∑ i', (intactGrants st a (recut a) (f i')).length := by
    have h2 : (recut a x).length ≤ (intactGrants st a (recut a) (f i)).length := by
      simp [f, intactGrants]
    exact h2.trans (Finset.single_le_sum
      (f := fun i' => (intactGrants st a (recut a) (f i')).length) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ i))
  exact le_trans (by exact_mod_cast h1) hs

/-- `A_{j-1} ≤ 4 k^2`. -/
lemma budgetA_le_four_k_sq (hinp : inp.Valid j₀ V) (j : ℕ) :
    GlobalComplexity.budgetA K j ≤ 4 * (k : ℝ) ^ 2 := by
  have hA : GlobalComplexity.budgetA K j ≤ (K : ℝ) ^ 2 := by
    unfold GlobalComplexity.budgetA
    exact div_le_self (by positivity) (by exact_mod_cast GlobalComplexity.one_le_scaleT _)
  have hK : (K : ℝ) < 2 * k := by exact_mod_cast hinp.K_lt
  have hK0 : (0 : ℝ) ≤ K := by positivity
  nlinarith

/-- The child's cap on held slots is at most `2k`. -/
lemma divSlotCap_le_two_k (hinp : inp.Valid j₀ V) (hdense : inp.j ≤ GlobalComplexity.levelsH K) :
    (divSlotCap K (inp.j + 1) : ℝ) ≤ 2 * k := by
  have hk : (1 : ℝ) ≤ k := by exact_mod_cast le_trans (by norm_num) hinp.two_le_k
  have h1 := k_mul_divSlotCap_le hinp.K_cutoff hinp.k_le (j := inp.j + 1) (by omega)
  have hA := budgetA_le_four_k_sq hinp (inp.j + 1 - 1)
  have h2 : ((2 * k * (divSlotCap K (inp.j + 1) + 1) : ℕ) : ℝ) ≤ 4 * (k : ℝ) ^ 2 := h1.trans hA
  push_cast at h2
  have hD0 : (0 : ℝ) ≤ divSlotCap K (inp.j + 1) := by positivity
  nlinarith

/-- **The multiplier of a row's witness is at most `N^4`.** -/
lemma rowMult_le_Cprobe (hinp : inp.Valid j₀ V) (hdense : inp.j ≤ GlobalComplexity.levelsH K)
    {tP tQ e : ℕ} (htP : (tP : ℝ) ≤ 5 + 21100 * GlobalComplexity.budgetA K (inp.j - 1))
    (htQ : (tQ : ℝ) ≤ 5 + 21100 * GlobalComplexity.budgetA K (inp.j - 1))
    (he : e ≤ divSlotCap K (inp.j + 1)) : rowMult tP tQ e (depthS k) ≤ C_probe k := by
  have hk1 : 1 ≤ k := le_trans (by norm_num) hinp.two_le_k
  have hk : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  have hA := budgetA_le_four_k_sq hinp (inp.j - 1)
  have he' : (e : ℝ) ≤ 2 * k :=
    le_trans (by exact_mod_cast he) (divSlotCap_le_two_k hinp hdense)
  have hs : (depthS k : ℝ) ≤ 124 * (1000 * k + 1) := by
    unfold depthS
    have := Nat.log_le_self 2 (1000 * k)
    have h2 : (Nat.log 2 (1000 * k) : ℝ) ≤ 1000 * k := by exact_mod_cast this
    push_cast
    linarith
  have hC : C_probe k = (1000 * (k : ℝ)) ^ 4 := by
    unfold C_probe
    rw [← ypow_def, ← inv_pow, inv_inv]
    rfl
  rw [hC]
  unfold rowMult rowLen
  push_cast
  have he0 : (0 : ℝ) ≤ e := by positivity
  have hs0 : (0 : ℝ) ≤ depthS k := by positivity
  have hes : (e : ℝ) * (depthS k) ≤ 2 * k * (124 * (1000 * k + 1)) :=
    mul_le_mul he' hs hs0 (by positivity)
  have hk2 : (k : ℝ) ^ 2 ≤ (k : ℝ) ^ 4 := pow_le_pow_right₀ hk (by norm_num)
  have hk3 : (k : ℝ) ≤ (k : ℝ) ^ 4 := by nlinarith
  have hk4 : (1 : ℝ) ≤ (k : ℝ) ^ 4 := one_le_pow₀ hk
  nlinarith

lemma rowCost_mono {tP tQ e s tP' tQ' e' : ℕ} (h1 : tP ≤ tP') (h2 : tQ ≤ tQ') (h3 : e ≤ e') :
    rowCost tP tQ e s ≤ rowCost tP' tQ' e' s := by
  unfold rowCost rowLen OracleEncBotDebitLay.auditECost
  have := Nat.mul_le_mul_right (s + 1) h3
  have := Nat.mul_le_mul_right s h3
  have := Nat.mul_le_mul_right (2 * s + 1) h3
  omega

/-- The queries of the witness of row `i`, as chosen on the readings `obs`. -/
noncomputable def rowQ (inp : EnclosedLevelInput n K k) (st : DensePrelimState n K k)
    (ext : DenseAuditExtData n K k) (steps : Fin 2 → List (ChildStep n K k))
    (recut : Fin 2 → Fin k → List CakeSlot) (obs : Fin 2 → RestoreObs n k) (i : Fin k) : ℕ :=
  rowCost (5 + (recut (astar inp st ext steps recut obs i)
      (lstar inp ext steps recut obs (astar inp st ext steps recut obs i) i)).length)
    (5 + (recut (astar inp st ext steps recut obs i)
      (matchOf (steps (astar inp st ext steps recut obs i)) i)).length)
    (divSlotCap K (inp.j + 1)) (depthS k)

/-- What the step of row `i` guarantees. -/
def RowPost (V : Fin n → CakeValuation) (inp : EnclosedLevelInput n K k)
    (st : DensePrelimState n K k) (ext : DenseAuditExtData n K k) (spareHost : Fin 2 → CakeSlot)
    (steps : Fin 2 → List (ChildStep n K k)) (recut : Fin 2 → Fin k → List CakeSlot)
    (obs : Fin 2 → RestoreObs n k) (fW : Fin n → ℝ) (i : Fin k)
    (res : Option (SignedRecutWit k) × List (CakeSlot × Fin k × Fin k)) : Prop :=
  res.2.length ≤ 2 ∧
  (Dof inp st ext steps recut obs i ≤ 0 → res.1 = none) ∧
  (0 < Dof inp st ext steps recut obs i → ∃ w : SignedRecutWit k, res.1 = some w ∧
    w.r_other = rch st w.lay i ∧
    w.X.toSet ⊆ (st.layout w.lay).child.W_slot.toSet ∧ w.Y.toSet ⊆ (spareHost w.lay).toSet ∧
    inp.mval V w.r_other w.X.toSet = inp.mval V w.r_other w.Y.toSet ∧
    ((∀ t, (steps w.lay).getLast? = some t →
        listVal (V (inp.reader i)) (ext.debits w.lay i (lastMatch t i)) <
          4 * inp.mval V i (st.layout w.lay).child.W_slot.toSet) →
      Dof inp st ext steps recut obs i ≤
        C_probe k * |inp.mval V i w.X.toSet - inp.mval V i w.Y.toSet|) ∧
    (Fm k * fW (inp.reader i) / (200 * k) < KtaxF k * Dof inp st ext steps recut obs i →
      (w.X, i, w.r_other) ∈ res.2 ∧ (w.Y, i, w.r_other) ∈ res.2))

/-- **The step of a row.** A row with a positive demand gets a witness on the layout that attains
it. Once the matched debits of that layout are not clipped, the witness covers the demand with the
multiplier `N^4`. -/
theorem rowStep_spec (h : ProbeHyp C_w j₀ V inp st ext blk spareHost steps recut)
    {obs : Fin 2 → RestoreObs n k}
    (hobs : ∀ a, RestoreObs.OK V inp ((heldOf (steps a)).map TK.WeightedSlot.slot) none (recut a)
      (obs a))
    (fW : Fin n → ℝ) (i : Fin k) :
    RWTree.Spec V (RowPost V inp st ext spareHost steps recut obs fW i)
      (rowQ inp st ext steps recut obs i) (rowStep inp st ext spareHost steps recut obs fW i) := by
  classical
  have hk := h.hk
  have hinp := h.inp_valid
  unfold rowStep
  split
  · rename_i hD
    exact .pure ⟨by simp, fun _ => rfl, fun hpos => absurd hD (not_le.mpr hpos)⟩
  rename_i hD
  have hDpos : 0 < Dof inp st ext steps recut obs i := lt_of_not_ge hD
  dsimp only
  set a := astar inp st ext steps recut obs i with ha
  obtain ⟨t, ht⟩ := h.last a
  obtain ⟨hH, hM⟩ := lastHeld_facts hinp h.dense h.st_valid a (h.record a) ht
  obtain ⟨hpw, hcgW, -⟩ := recut_transfer_facts h.st_valid (h.record a) (h.recut_ok a)
  set m := matchOf (steps a) i with hmdef
  have hm : m = lastMatch t i := by rw [hmdef, matchOf_eq ht]
  have him : (i, m) ∈ inp.G.edges := hm ▸ hM i
  have hne : (inp.G.neighbors i).Nonempty := ⟨m, BipOpenGraph.mem_neighbors.mpr him⟩
  set l := lstar inp ext steps recut obs a i with hldef
  have hl := argmaxN_spec (obsEff inp ext a (heldOf (steps a)) (recut a) (obs a) i) hne
  have hil : (i, l) ∈ inp.G.edges := hl.1
  rw [heldOf_eq ht, tolOf_eq ht]
  rw [heldOf_eq ht] at hl
  set E := lastHeld t with hEdef
  set βt := lastTol K k inp.j t with hβdef
  set Wa := (st.layout a).child.W_slot with hWa
  set P := ext.debits a i m ++ recut a l with hPdef
  set Q := ext.debits a i l ++ recut a m with hQdef
  have hsubL : ∀ x, ∀ S ∈ recut a x, S.toSet ⊆ Wa.toSet :=
    fun x S hS => (subset_slotListSet hS).trans (hcgW x)
  have hP : ∀ S ∈ P, S.toSet ⊆ Wa.toSet := fun S hS => by
    rcases List.mem_append.mp hS with hS | hS
    · exact h.ext_valid.debits_sub a i m S hS
    · exact hsubL l S hS
  have hQ : ∀ S ∈ Q, S.toSet ⊆ Wa.toSet := fun S hS => by
    rcases List.mem_append.mp hS with hS | hS
    · exact h.ext_valid.debits_sub a i l S hS
    · exact hsubL m S hS
  have hmodel := child_signed hinp h.dense h.st_valid h.ext_valid a (h.record a) (h.recut_ok a)
    (h.no_lift a) (h.free a) ht hil
  rw [← hm] at hmodel
  have hW := rowWit_spec V (inp.reader (rch st a i)) (inp.reader i) (h.spare_disj a)
    (h.spare_fit a (rch st a i)) (depthS k) (cfOf βt m l) E hH.sub
    (fun e he => hH.cf_abs hk m l he) P Q hP hQ hmodel
  have hlenP : P.length ≤ 5 + (recut a l).length := by
    rw [hPdef, List.length_append]; have := h.ext_valid.debits_len a i m; omega
  have hlenQ : Q.length ≤ 5 + (recut a m).length := by
    rw [hQdef, List.length_append]; have := h.ext_valid.debits_len a i l; omega
  have hlenE : E.length ≤ divSlotCap K (inp.j + 1) := by
    have := h.held_len a; rwa [heldOf_eq ht] at this
  refine (hW.mono_budget (rowCost_mono hlenP hlenQ hlenE)).map fun XY hXY => ?_
  obtain ⟨hX, hY, heq, hcov⟩ := hXY
  refine ⟨by split_ifs <;> simp, fun h0 => absurd h0 hD, fun _ => ⟨_, rfl, rfl, hX, hY, heq,
    fun hunc => ?_, fun hfit => ?_⟩⟩
  · -- the witness covers the demand
    have hunc' := hunc t ht
    rw [← hm] at hunc'
    have hDe := Dof_pos_eq hDpos
    rw [← ha] at hDe
    have hsh : inp.G.rowShortfall (obsEff inp ext a (heldOf (steps a)) (recut a) (obs a))
        (matchOf (steps a)) i =
        effScoreOf V inp (intactGrants st a (recut a)) E i l -
          effScoreOf V inp (intactGrants st a (recut a)) E i m := by
      rw [rowShortfall_eq_argmax _ _ hne]
      have ho := hobs a
      rw [heldOf_eq ht] at ho
      show obsEff inp ext a (heldOf (steps a)) (recut a) (obs a) i
          (lstar inp ext steps recut obs a i) -
          obsEff inp ext a (heldOf (steps a)) (recut a) (obs a) i m = _
      rw [← hldef, heldOf_eq ht, obsEff_eq h.ext_valid a ho hpw hil,
        obsEff_eq h.ext_valid a ho hpw him]
    have hev : obsEV inp (heldOf (steps a)) (obs a) i = TK.wslotEffVal (V (inp.reader i)) E := by
      have ho := hobs a
      rw [heldOf_eq ht] at ho ⊢
      exact obsEV_eq ho i
    unfold obsExc at hDe
    rw [hsh, hev, tolOf_eq ht] at hDe
    have hcall := call_signed h.ext_valid a hpw E βt hil him hunc'
    have hξ := half_pow_depthS_le_xi hk
    have hsum := hH.sum_le_effVal (V (inp.reader i))
    have hsum0 : 0 ≤ (E.map fun e => (V (inp.reader i)).val e.slot.toSet).sum :=
      List.sum_nonneg fun y hy => by obtain ⟨e, -, rfl⟩ := List.mem_map.mp hy; exact (V _).val_nonneg _
    have hxi0 := (xiTol_pos hk).le
    have h2s : (1 / 2 : ℝ) ^ depthS k * (E.map fun e => (V (inp.reader i)).val e.slot.toSet).sum ≤
        xiTol k * TK.wslotEffVal (V (inp.reader i)) E := by
      calc (1 / 2 : ℝ) ^ depthS k * (E.map fun e => (V (inp.reader i)).val e.slot.toSet).sum
          ≤ xiTol k * ypow k 84 * (E.map fun e => (V (inp.reader i)).val e.slot.toSet).sum :=
            mul_le_mul_of_nonneg_right hξ hsum0
        _ = xiTol k * (ypow k 84 * (E.map fun e => (V (inp.reader i)).val e.slot.toSet).sum) := by
            ring
        _ ≤ xiTol k * TK.wslotEffVal (V (inp.reader i)) E := mul_le_mul_of_nonneg_left hsum hxi0
    have hmult : rowMult P.length Q.length E.length (depthS k) ≤ C_probe k := by
      refine rowMult_le_Cprobe hinp h.dense ?_ ?_ hlenE
      · have := h.recut_len a hil
        have : (P.length : ℝ) ≤ 5 + (recut a l).length := by exact_mod_cast hlenP
        linarith
      · have := h.recut_len a him
        have : (Q.length : ℝ) ≤ 5 + (recut a m).length := by exact_mod_cast hlenQ
        linarith
    have hg := abs_nonneg ((V (inp.reader i)).val XY.1.toSet - (V (inp.reader i)).val XY.2.toSet)
    have hmg := mul_le_mul_of_nonneg_right hmult hg
    show Dof inp st ext steps recut obs i ≤
      C_probe k * |inp.mval V i XY.1.toSet - inp.mval V i XY.2.toSet|
    unfold EnclosedLevelInput.mval
    rw [hDe]
    linarith
  · simp only [hfit, ↓reduceIte]
    exact ⟨List.mem_cons_self, List.mem_cons_of_mem _ List.mem_cons_self⟩

end RowSpec

/-! ## Part 7: The cost of the probe

The readings cost `O(A_{j-1})` under the extended fragmentation invariant, as in
`OracleDenseF1Complete`. The rows' witnesses read the rival and matched titles' recut grants,
`O(A_{j-1})` in total by `sum_rival_length_le` and `sum_matched_length_le`. The bisections cost
`O(s)` queries for each of the at most `divSlotCap K (j + 1)` held slots of each row, where
`s = O(log N)`. This is the only place where a logarithm enters. It fits the budget because
`k · divSlotCap K (j + 1) = O(K^{26/25})`, `s = O(K^{1/4})` and `K^{9/5} ≤ A_{j-1}`
(`k_held_depth_le`). -/

section Cost

variable {n K k : ℕ}

/-- `(L + 1)^4 ≤ 64 · 2^L`. -/
lemma succ_pow_four_le (L : ℕ) : (L + 1) ^ 4 ≤ 64 * 2 ^ L := by
  induction L with
  | zero => norm_num
  | succ L ih =>
      rcases lt_or_ge L 5 with hL | hL
      · interval_cases L <;> norm_num
      · have h2 : (L + 2) ^ 4 ≤ 2 * (L + 1) ^ 4 := by
          have h6 : 6 * (L + 2) ≤ 7 * (L + 1) := by omega
          have h7 : (6 * (L + 2)) ^ 4 ≤ (7 * (L + 1)) ^ 4 := Nat.pow_le_pow_left h6 4
          have : (6 : ℕ) ^ 4 * (L + 2) ^ 4 ≤ 7 ^ 4 * (L + 1) ^ 4 := by
            rw [← mul_pow, ← mul_pow]; exact h7
          norm_num at this
          generalize (L + 2) ^ 4 = X at this ⊢
          generalize (L + 1) ^ 4 = Y at this ⊢
          omega
        calc (L + 1 + 1) ^ 4 = (L + 2) ^ 4 := by ring
          _ ≤ 2 * (L + 1) ^ 4 := h2
          _ ≤ 2 * (64 * 2 ^ L) := Nat.mul_le_mul_left 2 ih
          _ = 64 * 2 ^ (L + 1) := by ring

/-- The bisection depth is at most `2000 K^{1/4}`. -/
lemma depthS_succ_le {K k : ℕ} (hk : 1 ≤ k) (hkK : k ≤ K) :
    ((depthS k + 1 : ℕ) : ℝ) ≤ 2000 * (K : ℝ) ^ ((1 : ℝ) / 4) := by
  set L := Nat.log 2 (1000 * k)
  have h2L : 2 ^ L ≤ 1000 * k := Nat.pow_log_le_self 2 (by omega)
  have h4 : (L + 1) ^ 4 ≤ 64000 * K := by
    have := succ_pow_four_le L
    have : 64 * 2 ^ L ≤ 64 * (1000 * k) := Nat.mul_le_mul_left 64 h2L
    have : 64 * (1000 * k) ≤ 64000 * K := by omega
    omega
  have hs : depthS k + 1 ≤ 125 * (L + 1) := by unfold depthS; omega
  have hs4 : (depthS k + 1) ^ 4 ≤ 125 ^ 4 * (64000 * K) := by
    calc (depthS k + 1) ^ 4 ≤ (125 * (L + 1)) ^ 4 := Nat.pow_le_pow_left hs 4
      _ = 125 ^ 4 * (L + 1) ^ 4 := by ring
      _ ≤ 125 ^ 4 * (64000 * K) := Nat.mul_le_mul_left _ h4
  have hs4' : (depthS k + 1) ^ 4 ≤ 15625000000000 * K := by
    have := hs4; norm_num at this; linarith
  have hK0 : (0 : ℝ) ≤ K := by positivity
  have hroot : ((K : ℝ) ^ ((1 : ℝ) / 4)) ^ (4 : ℕ) = K := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hK0]; norm_num
  have hR : (((depthS k + 1 : ℕ) : ℝ)) ^ 4 ≤ (2000 * (K : ℝ) ^ ((1 : ℝ) / 4)) ^ 4 := by
    rw [mul_pow, hroot]
    have : (((depthS k + 1 : ℕ) : ℝ)) ^ 4 ≤ 15625000000000 * (K : ℝ) := by
      exact_mod_cast hs4'
    push_cast at this ⊢
    norm_num
    linarith
  exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num)).mp hR

/-- **The bisections fit the budget**: `k (D + 1) (s + 1) ≤ 16384000 A_{j-1}` for the child's cap
`D = divSlotCap K (j + 1)`. -/
theorem k_held_depth_le {K k j : ℕ} (hK : K_0_cutoff TK.C_star_trial ≤ K) (hk : 1 ≤ k)
    (hkK : k ≤ K) (hj1 : 1 ≤ j) (hj : j ≤ GlobalComplexity.levelsH K) :
    (k : ℝ) * ((divSlotCap K (j + 1) + 1 : ℕ) : ℝ) * ((depthS k + 1 : ℕ) : ℝ) ≤
      16384000 * GlobalComplexity.budgetA K (j - 1) := by
  have h25 := k25_of_cutoff hK
  have hKp := K_pos_of h25
  have hK1 := one_le_K_of h25
  set H := GlobalComplexity.levelsH K
  have hdiv : divSlotCap K (j + 1) + 1 ≤ 128 ^ 2 * 128 ^ H := by
    unfold divSlotCap
    have hHH : H_levels K = H := rfl
    rw [hHH]
    have h1 : 100 ^ (H + 1 - (j + 1)) ≤ 128 * 128 ^ H := by
      calc 100 ^ (H + 1 - (j + 1)) ≤ 128 ^ (H + 1 - (j + 1)) :=
            Nat.pow_le_pow_left (by norm_num) _
        _ ≤ 128 ^ (H + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
        _ = 128 * 128 ^ H := by ring
    nlinarith [Nat.one_le_pow H 128 (by norm_num)]
  have hdivR : ((divSlotCap K (j + 1) + 1 : ℕ) : ℝ) ≤
      128 ^ 2 * ((1 / 2 : ℝ) * (K : ℝ) ^ ((1 : ℝ) / 25)) := by
    have := pow128_levelsH_le h25
    have h' : ((divSlotCap K (j + 1) + 1 : ℕ) : ℝ) ≤ 128 ^ 2 * (128 : ℝ) ^ H := by
      exact_mod_cast hdiv
    nlinarith
  have hkR : (k : ℝ) ≤ K := by exact_mod_cast hkK
  have hs := depthS_succ_le hk hkK
  have hexp : (K : ℝ) * (K : ℝ) ^ ((1 : ℝ) / 25) * (K : ℝ) ^ ((1 : ℝ) / 4) ≤
      (K : ℝ) ^ ((9 : ℝ) / 5) := by
    have e1 : (K : ℝ) ^ ((1 : ℝ) / 25) * (K : ℝ) ^ ((1 : ℝ) / 4) =
        (K : ℝ) ^ ((1 : ℝ) / 25 + 1 / 4) := (Real.rpow_add hKp _ _).symm
    have e2 : (K : ℝ) * (K : ℝ) ^ ((1 : ℝ) / 25 + 1 / 4) = (K : ℝ) ^ (1 + ((1 : ℝ) / 25 + 1 / 4)) := by
      rw [Real.rpow_add hKp 1, Real.rpow_one]
    rw [mul_assoc, e1, e2]
    exact Real.rpow_le_rpow_of_exponent_le hK1 (by norm_num)
  have hA := rpow_45_le_budgetA h25 (j := j) (by omega)
  have h0 : (0 : ℝ) ≤ (K : ℝ) ^ ((1 : ℝ) / 25) := by positivity
  have h0' : (0 : ℝ) ≤ (K : ℝ) ^ ((1 : ℝ) / 4) := by positivity
  have hk0 : (0 : ℝ) ≤ k := by positivity
  calc (k : ℝ) * ((divSlotCap K (j + 1) + 1 : ℕ) : ℝ) * ((depthS k + 1 : ℕ) : ℝ)
      ≤ (K : ℝ) * (128 ^ 2 * ((1 / 2 : ℝ) * (K : ℝ) ^ ((1 : ℝ) / 25))) *
          (2000 * (K : ℝ) ^ ((1 : ℝ) / 4)) := by
        apply mul_le_mul (mul_le_mul hkR hdivR (by positivity) hKp.le) hs (by positivity)
          (by positivity)
    _ = 16384000 * ((K : ℝ) * (K : ℝ) ^ ((1 : ℝ) / 25) * (K : ℝ) ^ ((1 : ℝ) / 4)) := by ring
    _ ≤ 16384000 * GlobalComplexity.budgetA K (j - 1) := by nlinarith

/-- The cost of a row's witness, unfolded. -/
lemma rowCost_eq (tP tQ e s : ℕ) :
    rowCost tP tQ e s = 10 * tP + 10 * tQ + e * (23 * s + 11) + 66 := by
  unfold rowCost rowLen OracleEncBotDebitLay.auditECost
  ring

end Cost

/-! ## Part 8: The guards of the kept outcome

The checks of a restoration also ask that every comparison the kept outcome pruned is guarded: a
title of the kept graph leads the pruned title by `leadCoef` times the held chart, in the call's
measures. In the child's model, the lead is `γ - u` times the held chart (`child_guard`): for a
continuation the guard is the matched title, for a tiny tail it is the entrance matching of the
last child, and for an account it is a title of the account's graph (`acct_guard`, from
`acct_model`). As for the open comparisons, the parent tables turn the guard's lead into a signed
comparison of pieces of `W_a` in the call's measures (`call_guard`). -/

section Guard

variable {n K k : ℕ}

/-- The graph that the account of the last child keeps. -/
def lastGraph (t : ChildStep n K k) : BipOpenGraph (Fin k) (Fin k) :=
  match t.out with
  | .continued _ _ G' _ _ => G'
  | .earlyDivision acct _ => acct.G_div
  | .discrepancy _ _ _ => t.input.G
  | .completed _ _ => t.input.G

/-- Whether the last child continued. -/
def contFlag (t : ChildStep n K k) : Bool :=
  match t.out with
  | .continued .. => true
  | _ => false

/-- The value of the slots of a held chart, with multiplicity. -/
noncomputable def heldSum (v : CakeValuation) (E : List (TK.WeightedSlot (Fin k))) : ℝ :=
  (E.map fun e => v.val e.slot.toSet).sum

/-- The margin `γ_{j+1} - u_{j+1}` of a guard in the child's model. -/
noncomputable def guardC (K k j : ℕ) : ℝ :=
  gamma_margin K (j + 1) - u_cont_tol TK.T_trial K k (j + 1)

variable {C_w : ℝ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {j₀ : ℕ}
  {st : DensePrelimState n K k} {ext : DenseAuditExtData n K k}

lemma heldSum_eq_wslotSet {W : Set ℝ} {E : List (TK.WeightedSlot (Fin k))} {β : ℝ}
    (h : HeldFacts W E β) (v : CakeValuation) : heldSum v E = v.val (TK.wslotSet E) := by
  unfold heldSum TK.wslotSet
  rw [val_slotListSet_of_pw v h.pw, List.map_map]
  rfl

/-- **An account's pruned comparisons are guarded in the child's model** (from `acct_model`). -/
theorem acct_guard (hinp : inp.Valid j₀ V) (hdense : inp.j ≤ GlobalComplexity.levelsH K)
    (hst : st.Valid j₀ V inp) (hext : DenseAuditExtValid j₀ V inp st ext) (a : Fin 2)
    {steps : List (ChildStep n K k)}
    (hrec : LayoutRecord.Valid C_w j₀ V inp (st.layout a).child steps) {t : ChildStep n K k}
    (ht : steps.getLast? = some t) {acct : EnclosedAccount k} {kind : EnclosedDivKind k}
    (hout : t.out = .earlyDivision acct kind)
    (hfree : ∀ i, ∃ x₀, (i, x₀) ∈ inp.G.edges ∧ ext.debits a i x₀ = [])
    (i : Fin k) :
    ∀ b, (i, b) ∈ inp.G.edges → (i, b) ∉ acct.G_div.edges → ∃ w, (i, w) ∈ acct.G_div.edges ∧
      guardC K k inp.j * (V ((st.layout a).child.reader i)).val (TK.wslotSet acct.E) ≤
        chainScore V (st.layout a).child.reader (st.layout a).child.A_mod steps i w -
          chainScore V (st.layout a).child.reader (st.layout a).child.A_mod steps i b := by
  have hlev := childLevel hinp hdense
  have hk := hlev.hk
  set c := (st.layout a).child with hcdef
  have hF := lastFacts hrec ht
  have hcj : c.j = inp.j + 1 := hst.child_j a
  have hGc : c.G = inp.G := (hst.child_frame a).2.2.2
  have hs := hF.sem
  rw [hout] at hs
  obtain ⟨hV, -⟩ := hs
  set E := acct.E with hEdef
  set G' := acct.G_div with hG'def
  set M := acct.M_acct with hMdef
  have hcovT : SetCover t.input.W_slot.toSet acct.grants (E.map TK.WeightedSlot.slot) :=
    SetCover.ofSlotCover hV.cover
  have hEpw : (E.map TK.WeightedSlot.slot).Pairwise
      fun (S T : CakeSlot) => Disjoint S.toSet T.toSet := hcovT.rest_pw
  have hlg : ∀ x, (acct.grants x).Pairwise fun S T => Disjoint S.toSet T.toSet := hcovT.grants_pw
  obtain ⟨pre, hsplit, htab, hclosed⟩ := last_chain hrec ht
  rw [hcj] at hclosed
  set γ := gamma_margin K (inp.j + 1) with hγdef
  set u := u_cont_tol TK.T_trial K k (inp.j + 1) with hudef
  set a' := a_tol TK.A_trial k (inp.j + 1) / k with ha'def
  have hγu : 1 ≤ γ - u := by have := hlev.γ_ge; have := hlev.u_le_a.trans hlev.a_le_one; linarith
  have hXsplit : ∀ i l, chainScore V c.reader c.A_mod steps i l =
      chainScore V c.reader c.A_mod pre i l +
        (V (c.reader i)).val (TK.slotListSet (acct.grants l)) := by
    intro i l
    unfold chainScore
    have e1 : listGrants steps l = listGrants pre l ++ acct.grants l := by
      rw [hsplit]; simp [listGrants, hout, outGrants]
    have e2 : (V (c.reader i)).val (TK.slotListSet (acct.grants l)) =
        listVal (V (c.reader i)) (acct.grants l) := val_slotListSet_of_pw _ (hlg l)
    rw [e1, listVal_append, e2]
    ring
  have hscore : ∀ i l, (i, l) ∈ t.input.G.edges →
      t.input.score V acct.grants i l = chainScore V c.reader c.A_mod steps i l := by
    intro i l hil
    unfold EnclosedLevelInput.score EnclosedLevelInput.mval
    rw [htab i l hil, hXsplit, hF.reader i]
  have hDT : G'.edges ⊆ t.input.G.edges := hV.G_div_sub
  have hMD : ∀ i, (i, M i) ∈ G'.edges := hV.matching
  have hM₀ : ∀ i, (i, t.input.M₀ i) ∈ t.input.G.edges := hF.valid.matching
  have hHeld : HeldOK K inp.j E := by
    refine ⟨hV.refund_nonneg, hV.residual_floor, hV.stat_mem, ?_⟩
    have := hV.refund_titles
    rw [refundTitles_eq, hF.level, hcj] at this
    exact this
  have hC1 : ∀ i l, (i, l) ∈ G'.edges →
      (chainScore V c.reader c.A_mod steps i l + TK.wslotRefundVal (V (c.reader i)) E l) -
        (chainScore V c.reader c.A_mod steps i (M i) +
          TK.wslotRefundVal (V (c.reader i)) E (M i)) ≤
        a' * TK.wslotEffVal (V (c.reader i)) E := by
    intro i l hl
    have h1 := BipOpenGraph.sub_le_rowShortfall (acct.effScore V t.input) M hl
    have h2 := hV.shortfall i
    unfold EnclosedAccount.effScore at h1
    unfold EnclosedAccount.effVal at h2
    rw [hscore i l (hDT hl), hscore i (M i) (hDT (hMD i)), hF.reader i] at h1
    rw [hF.reader i, hF.level, hcj] at h2
    exact h1.trans h2
  obtain ⟨x₀, hx₀, hdeb⟩ := hfree i
  refine (acct_model (X := fun l => chainScore V c.reader c.A_mod steps i l)
    (Xp := fun l => chainScore V c.reader c.A_mod pre i l)
    (g := fun l => (V (c.reader i)).val (TK.slotListSet (acct.grants l)))
    (rf := fun l => TK.wslotRefundVal (V (c.reader i)) E l)
    (ev := TK.wslotEffVal (V (c.reader i)) E) (μE := (V (c.reader i)).val (TK.wslotSet E))
    (μT := (V (c.reader i)).val t.input.W_slot.toSet) (a' := a') (γ := γ) (u := u)
    (inD := fun l => (i, l) ∈ G'.edges) (inT := fun l => (i, l) ∈ t.input.G.edges)
    (inG := fun l => (i, l) ∈ inp.G.edges) (m := M i) (m₀ := t.input.M₀ i) (x₀ := x₀)
    (fun l => hXsplit i l) (fun l => (V _).val_nonneg _)
    (fun l => held_refundVal_nonneg hHeld _ l) (held_effVal_nonneg hHeld hk _)
    (fun l => refund_add_effVal_le hHeld.refund_nonneg hEpw _ l)
    (fun l => setCover_val_le hcovT _ l) ((V _).val_nonneg _) hlev.a_le_one hγu hlev.u_nonneg
    (hM₀ i) (fun l hl => hC1 i l hl) (fun b hb hbD => ?_) (fun b hb hbT => ?_) hx₀ ?_).2
  · obtain ⟨w, hw, hlead⟩ := hV.guarded i b hb hbD
    refine ⟨w, hw, ?_⟩
    rw [hscore i w (hDT hw), hscore i b hb, hF.level, hcj] at hlead
    unfold EnclosedLevelInput.mval at hlead
    rw [hF.reader i] at hlead
    exact hlead
  · exact hclosed i b (by rw [hGc]; exact hb) hbT
  · show 0 ≤ chainScore V c.reader c.A_mod pre i x₀
    unfold chainScore
    rw [hext.child_table a i x₀ hx₀, hdeb]
    simp only [listVal, List.map_nil, List.sum_nil, neg_zero, zero_add]
    exact listVal_nonneg _ _

/-- **The guards of the last child's account in the child's model.** A comparison of the call's
graph that the account pruned trails a title of the kept graph by `γ - u` times the held chart.
After a continuation, this title is the matched title. -/
theorem child_guard (hinp : inp.Valid j₀ V) (hdense : inp.j ≤ GlobalComplexity.levelsH K)
    (hst : st.Valid j₀ V inp) (hext : DenseAuditExtValid j₀ V inp st ext) (a : Fin 2)
    {steps : List (ChildStep n K k)}
    (hrec : LayoutRecord.Valid C_w j₀ V inp (st.layout a).child steps)
    (hnl : NoLift V inp steps)
    (hfree : ∀ i, ∃ x₀, (i, x₀) ∈ inp.G.edges ∧ ext.debits a i x₀ = [])
    {t : ChildStep n K k} (ht : steps.getLast? = some t) {i b : Fin k}
    (hb : (i, b) ∈ inp.G.edges) (hbD : (i, b) ∉ (lastGraph t).edges) :
    (contFlag t = true → guardC K k inp.j * heldSum (V ((st.layout a).child.reader i)) (lastHeld t) ≤
        chainScore V (st.layout a).child.reader (st.layout a).child.A_mod steps i (lastMatch t i) -
          chainScore V (st.layout a).child.reader (st.layout a).child.A_mod steps i b) ∧
    ∃ w, (i, w) ∈ (lastGraph t).edges ∧
      guardC K k inp.j * heldSum (V ((st.layout a).child.reader i)) (lastHeld t) ≤
        chainScore V (st.layout a).child.reader (st.layout a).child.A_mod steps i w -
          chainScore V (st.layout a).child.reader (st.layout a).child.A_mod steps i b := by
  have hlev := childLevel hinp hdense
  have hHF := (lastHeld_facts hinp hdense hst a hrec ht).1
  set c := (st.layout a).child with hcdef
  have hF := lastFacts hrec ht
  have hcj : c.j = inp.j + 1 := hst.child_j a
  have hGc : c.G = inp.G := (hst.child_frame a).2.2.2
  rcases hto : t.out with ⟨g, M⟩ | ⟨g, T, G', M', newA⟩ | ⟨acct, kind⟩ | ⟨D, i₁, i₂⟩
  · -- a completion keeps nothing, and its matched title leads every title
    have hG : lastGraph t = t.input.G := by unfold lastGraph; rw [hto]
    have hcf : contFlag t = false := by unfold contFlag; rw [hto]
    obtain ⟨h1, h2, -⟩ := last_of_done (K := K) hto inp.j
    have hs := hF.sem
    rw [hto] at hs
    refine ⟨(fun h => by rw [hcf] at h; cases h), M i, ?_, ?_⟩
    · rw [hG]; exact hs.2.1 i
    · rw [h1]
      have := (last_done_bound hinp hdense hst hext a hrec ht hto hfree i).1 b hb
      simp only [heldSum, List.map_nil, List.sum_nil, mul_zero]
      linarith
  · -- a continuation: the matched title guards
    have hG : lastGraph t = G' := by unfold lastGraph; rw [hto]
    obtain ⟨h1, h2, -⟩ := last_of_cont (K := K) hto inp.j
    rw [hG] at hbD ⊢
    obtain ⟨s, rest, hsteps, hs0⟩ := hrec.head
    have hch : FeedsChain (s :: rest) := by subst hsteps; exact feedsChain_of_indexed _ hrec.chained
    have hsems : ∀ u ∈ s :: rest, u.out.Sem C_w V u.input := fun u hu => by
      subst hsteps; exact (hrec.valid u hu).2.2
    have htl : t = (s :: rest).getLast (List.cons_ne_nil _ _) := by
      rw [hsteps, List.getLast?_eq_some_getLast (List.cons_ne_nil _ _)] at ht
      exact (Option.some.inj ht).symm
    have hframe := chain_frame s rest hch
    have hrd : ∀ u ∈ s :: rest, ∀ i, u.input.reader i = c.reader i := fun u hu i => by
      rw [(hframe u hu).2.2.2.2 i, hs0]
    have hlevs : ∀ u ∈ s :: rest, gamma_margin K u.input.j = gamma_margin K (inp.j + 1) ∧
        u_cont_tol TK.T_trial K k u.input.j = u_cont_tol TK.T_trial K k (inp.j + 1) :=
      fun u hu => by rw [(hframe u hu).1, hs0, hcj]; exact ⟨rfl, rfl⟩
    have hγ1 : 1 ≤ gamma_margin K (inp.j + 1) := by linarith [hlev.γ_ge]
    have hlast' : ((s :: rest).getLast (List.cons_ne_nil _ _)).out = .continued g T G' M' newA := by
      rw [← htl]; exact hto
    obtain ⟨-, hL⟩ := chain_continuation_scores c.reader hγ1 hlev.u_nonneg s rest hch hsems hrd
      hlevs g T G' M' newA hlast'
    rw [hs0] at hL
    rw [hGc] at hL
    have hlead := hL i b hb hbD
    rw [← hsteps] at hlead
    have hsum : heldSum (V (c.reader i)) (lastHeld t) = (V (c.reader i)).val T.toSet := by
      rw [h1]; simp [heldSum, plainSlot]
    rw [hsum, h2]
    exact ⟨fun _ => hlead, M' i, by
      have hs := hF.sem; rw [hto] at hs; exact hs.2.2.2.2.1 i, hlead⟩
  · -- an account: a title of the account's graph guards
    have hG : lastGraph t = acct.G_div := by unfold lastGraph; rw [hto]
    have hcf : contFlag t = false := by unfold contFlag; rw [hto]
    obtain ⟨h1, -, -⟩ := last_of_div (K := K) hto inp.j
    rw [hG] at hbD ⊢
    refine ⟨(fun h => by rw [hcf] at h; cases h), ?_⟩
    rw [h1, heldSum_eq_wslotSet (h1 ▸ hHF)]
    exact acct_guard hinp hdense hst hext a hrec ht hto hfree i b hb hbD
  · -- a tiny tail: the entrance matching of the last child guards
    have hG : lastGraph t = t.input.G := by unfold lastGraph; rw [hto]
    have hcf : contFlag t = false := by unfold contFlag; rw [hto]
    obtain ⟨h1, h2, -⟩ := last_of_disc (K := K) hto inp.j
    rw [hG] at hbD ⊢
    refine ⟨(fun h => by rw [hcf] at h; cases h), t.input.M₀ i, hF.valid.matching i, ?_⟩
    obtain ⟨-, pre, s, g', G', M', newA, hsplit, -, -, -, -⟩ := (hnl t ht D i₁ i₂ hto).2
    have hch := entrance_chain hrec hsplit
    rw [hcj] at hch
    have hgr : ∀ x, listGrants steps x = listGrants (pre ++ [s]) x := by
      intro x
      rw [hsplit, show pre ++ [s, t] = (pre ++ [s]) ++ [t] by simp]
      exact listGrants_append_disc _ t hto x
    have hX : ∀ x, chainScore V c.reader c.A_mod steps i x =
        chainScore V c.reader c.A_mod (pre ++ [s]) i x := by
      intro x; unfold chainScore; rw [hgr]
    rw [hX, hX]
    have hcar := tail_carved hinp hrec ht hto
    have hsum : heldSum (V (c.reader i)) (lastHeld t) = (V (c.reader i)).val t.input.W_slot.toSet := by
      rw [h1, heldSum_eq_wslotSet (h1 ▸ hHF), wslotSet_carve hcar]
    rw [hsum]
    exact hch.closed i b (by rw [hGc]; exact hb) hbD

/-- **A guard in the call's measures.** If the guard's debit is not clipped, the call's lead of the
guard `w` over `b` is the row's value of the signed comparison, up to the compression error. -/
theorem call_guard (hext : DenseAuditExtValid j₀ V inp st ext) (a : Fin 2)
    {cg : Fin k → List CakeSlot}
    (hpw : ∀ x, (intactGrants st a cg x).Pairwise fun S T => Disjoint S.toSet T.toSet)
    {i w b : Fin k} (hiw : (i, w) ∈ inp.G.edges) (hib : (i, b) ∈ inp.G.edges)
    (hunc : listVal (V (inp.reader i)) (ext.debits a i w) <
      4 * inp.mval V i (st.layout a).child.W_slot.toSet) :
    listVal (V (inp.reader i)) (ext.debits a i b ++ cg w) -
        listVal (V (inp.reader i)) (ext.debits a i w ++ cg b) - st.bErr i ≤
      inp.score V (intactGrants st a cg) i w - inp.score V (intactGrants st a cg) i b := by
  rw [score_intact hext a hpw hiw, score_intact hext a hpw hib]
  have hU := hext.parent_table_le a i b hib
  have hL := hext.parent_table_ge a i w hiw hunc
  have hg : ∀ x, inp.mval V i (TK.slotListSet (cg x)) = listVal (V (inp.reader i)) (cg x) := by
    intro x
    have h := hpw x
    unfold intactGrants at h
    unfold EnclosedLevelInput.mval
    rw [val_slotListSet_of_pw _ (List.pairwise_append.mp h).2.1]
    rfl
  rw [hg, hg, listVal_append, listVal_append]
  linarith

end Guard

/-! ### The guard stage of the probe

For each layout `a`, the probe reads on its exact readings, row by row, how far the call's guards
fall short of the child's margin (`gExc`): the lead title (the matched title after a
continuation, otherwise the best title of the kept graph) against the best pruned title, beyond
`γ - u - ξ` times the held chart and the compression error. A restoration's guard check that
fails makes this excess significant. The probe picks the first row where it is significant
(`gRow`) and witnesses it there (`guardStage`). After a continuation it compares the matched title.
Otherwise it reads the child reader's scores of the kept graph's titles in that row and compares
the child reader's best one (`bestTitle`), which leads the pruned title in the child's model
because the child's guard does. A clipped lead title is a discrepancy (`clipTitle`). -/

section GuardStage

variable {n K k : ℕ}

/-- The pruned neighbors of row `i`. -/
noncomputable def prunedN (G : BipOpenGraph (Fin k) (Fin k)) (D : BipOpenGraph (Fin k) (Fin k))
    (i : Fin k) : Finset (Fin k) :=
  (G.neighbors i).filter fun b => (i, b) ∉ D.edges

open Classical in
/-- A pruned neighbor of row `i` with the largest value of `f`, or `i`. -/
noncomputable def argmaxP (G D : BipOpenGraph (Fin k) (Fin k)) (f : Fin k → ℝ) (i : Fin k) : Fin k :=
  if h : (prunedN G D i).Nonempty then (Finset.exists_max_image _ f h).choose else i

lemma argmaxP_spec {G D : BipOpenGraph (Fin k) (Fin k)} (f : Fin k → ℝ) {i : Fin k}
    (h : (prunedN G D i).Nonempty) :
    (i, argmaxP G D f i) ∈ G.edges ∧ (i, argmaxP G D f i) ∉ D.edges ∧
      ∀ b, (i, b) ∈ G.edges → (i, b) ∉ D.edges → f b ≤ f (argmaxP G D f i) := by
  classical
  unfold argmaxP
  rw [dite_eq_left h]
  obtain ⟨hmem, hmax⟩ := (Finset.exists_max_image _ f h).choose_spec
  have hm := Finset.mem_filter.mp hmem
  refine ⟨BipOpenGraph.mem_neighbors.mp hm.1, hm.2, fun b hb hbD => hmax b ?_⟩
  exact Finset.mem_filter.mpr ⟨BipOpenGraph.mem_neighbors.mpr hb, hbD⟩

/-- The call's score of title `x` in row `i` of layout `a`, on the readings `o`. -/
noncomputable def obsS (inp : EnclosedLevelInput n K k) (ext : DenseAuditExtData n K k) (a : Fin 2)
    (cg : Fin k → List CakeSlot) (o : RestoreObs n k) (i x : Fin k) : ℝ :=
  obsSC inp (ext.placedVal a) cg o i x

open Classical in
/-- The lead score of row `i`: the matched title after a continuation, otherwise the best title of
the kept graph. -/
noncomputable def leadObs (inp : EnclosedLevelInput n K k) (ext : DenseAuditExtData n K k)
    (a : Fin 2) (t : ChildStep n K k) (cg : Fin k → List CakeSlot) (o : RestoreObs n k)
    (i : Fin k) : ℝ :=
  if contFlag t then obsS inp ext a cg o i (lastMatch t i)
  else obsS inp ext a cg o i (argmaxN (lastGraph t) (obsS inp ext a cg o i) i)

open Classical in
/-- **The guard excess of row `i` in layout `a`** on the readings `o`. -/
noncomputable def gExc (inp : EnclosedLevelInput n K k) (st : DensePrelimState n K k)
    (ext : DenseAuditExtData n K k) (a : Fin 2) (t : ChildStep n K k)
    (cg : Fin k → List CakeSlot) (o : RestoreObs n k) (i : Fin k) : ℝ :=
  if (prunedN inp.G (lastGraph t) i).Nonempty then
    (guardC K k inp.j - xiTol k) * obsSE inp (lastHeld t) o i - st.bErr i -
      (leadObs inp ext a t cg o i -
        obsS inp ext a cg o i (argmaxP inp.G (lastGraph t) (obsS inp ext a cg o i) i))
  else 0

open Classical in
/-- The first row whose guard excess is significant. -/
noncomputable def gRow (inp : EnclosedLevelInput n K k) (st : DensePrelimState n K k)
    (ext : DenseAuditExtData n K k) (a : Fin 2) (t : ChildStep n K k)
    (cg : Fin k → List CakeSlot) (o : RestoreObs n k) : Option (Fin k) :=
  (List.finRange k).find? fun i =>
    decide ((prunedN inp.G (lastGraph t) i).Nonempty ∧
      ypow k 100 * obsEV inp (lastHeld t) o i < st.bErr i + gExc inp st ext a t cg o i)

/-- The held chart as plain slots. -/
def plainHeld (E : List (TK.WeightedSlot (Fin k))) : List (TK.WeightedSlot (Fin k)) :=
  E.map fun e => plainSlot e.slot

/-- Twelve copies of a list. -/
def rep12 (L : List CakeSlot) : List CakeSlot := (List.replicate 12 L).flatten

lemma listVal_rep12 (v : CakeValuation) (L : List CakeSlot) : listVal v (rep12 L) = 12 * listVal v L := by
  unfold rep12
  simp only [List.replicate, List.flatten_cons, List.flatten_nil, listVal_append]
  simp only [listVal, List.map_nil, List.sum_nil]
  ring

lemma mem_rep12 {L : List CakeSlot} {S : CakeSlot} (h : S ∈ rep12 L) : S ∈ L := by
  unfold rep12 at h
  obtain ⟨L', hL', hS⟩ := List.mem_flatten.mp h
  rw [List.eq_of_mem_replicate hL'] at hS
  exact hS

lemma length_rep12 (L : List CakeSlot) : (rep12 L).length = 12 * L.length := by
  unfold rep12
  simp
  omega

/-- The child reader's score of title `w` in row `i`: minus its debits plus its grants. -/
noncomputable def readChain (μb : Fin n) (deb cg : List CakeSlot) : RWTree n ℝ :=
  (readListV μb deb).bind fun x => (readListV μb cg).map fun y => -x + y

/-- The title of a list with the largest value. -/
noncomputable def bestTitle (f : Fin k → RWTree n ℝ) : List (Fin k) → RWTree n (Option (Fin k × ℝ))
  | [] => .pure none
  | w :: ws => (f w).bind fun x => (bestTitle f ws).map fun r =>
      match r with
      | none => some (w, x)
      | some (w', x') => if x' ≤ x then some (w, x) else some (w', x')

theorem bestTitle_spec (V : Fin n → CakeValuation) (f : Fin k → RWTree n ℝ) (F : Fin k → ℝ)
    (c : Fin k → ℕ) (hf : ∀ w, RWTree.Spec V (fun x => x = F w) (c w) (f w)) :
    ∀ ws : List (Fin k),
      RWTree.Spec V (fun r => (ws = [] → r = none) ∧
          (ws ≠ [] → ∃ w₀ x₀, r = some (w₀, x₀) ∧ w₀ ∈ ws ∧ x₀ = F w₀ ∧
          ∀ w' ∈ ws, F w' ≤ x₀))
        (ws.map c).sum (bestTitle f ws)
  | [] => .pure ⟨fun _ => rfl, fun h => absurd rfl h⟩
  | w :: ws => by
      unfold bestTitle
      simp only [List.map_cons, List.sum_cons]
      refine (hf w).bind fun x hx => (bestTitle_spec V f F c hf ws).map fun r ⟨hr0', hr⟩ => ?_
      refine ⟨(fun h => by cases h), fun _ => ?_⟩
      by_cases hws : ws = []
      · subst hws
        rw [hr0' rfl]
        exact ⟨w, x, rfl, List.mem_cons_self, hx, fun w'' hw'' => by
          rw [List.mem_singleton] at hw''; subst hw''; rw [hx]⟩
      · obtain ⟨w₀, x₀, hr0, hw₀, hx₀, hmax⟩ := hr hws
        rw [hr0]
        dsimp only
        split_ifs with hle
        · refine ⟨w, x, rfl, List.mem_cons_self, hx, fun w'' hw'' => ?_⟩
          rcases List.mem_cons.mp hw'' with rfl | hw''
          · rw [hx]
          · exact (hmax w'' hw'').trans hle
        · refine ⟨w₀, x₀, rfl, List.mem_cons_of_mem _ hw₀, hx₀, fun w'' hw'' => ?_⟩
          rcases List.mem_cons.mp hw'' with rfl | hw''
          · rw [← hx]; exact le_of_lt (lt_of_not_ge hle)
          · exact hmax w'' hw''

open Classical in
/-- **The clip test of title `w` in row `i` of layout `a`.** -/
noncomputable def clipTitle (inp : EnclosedLevelInput n K k) (st : DensePrelimState n K k)
    (ext : DenseAuditExtData n K k) (spareHost : Fin 2 → CakeSlot) (a : Fin 2) (i w : Fin k) :
    RWTree n (List (CakeSlot × Fin k × Fin k)) :=
  (readListV (inp.reader i) (ext.debits a i w)).bind fun vd =>
    (readSlot1 (inp.reader i) (st.layout a).child.W_slot).bind fun vw =>
      if 2 * vw < vd then
        (OracleEncBotDebitLay.auditE (inp.reader (rch st a i)) (inp.reader i)
            (st.layout a).child.W_slot (spareHost a)
            [(st.layout a).child.W_slot, (st.layout a).child.W_slot]
            (ext.debits a i w)).map fun XY =>
          [(XY.1, i, rch st a i), (XY.2, i, rch st a i)]
      else .pure []

/-- The candidates of the rows that are not checked by the guard stage. -/
def candsW (i : Fin k) (r : Fin k) (X Y : CakeSlot) : List (CakeSlot × Fin k × Fin k) :=
  [(X, i, r), (Y, i, r)]

open Classical in
/-- **The guard stage of layout `a`.** -/
noncomputable def guardStage (inp : EnclosedLevelInput n K k) (st : DensePrelimState n K k)
    (ext : DenseAuditExtData n K k) (spareHost : Fin 2 → CakeSlot)
    (steps : Fin 2 → List (ChildStep n K k)) (recut : Fin 2 → Fin k → List CakeSlot)
    (obs : Fin 2 → RestoreObs n k) (fW : Fin n → ℝ) (a : Fin 2) :
    RWTree n (Option (Fin k × SignedRecutWit k) × List (CakeSlot × Fin k × Fin k)) :=
  match (steps a).getLast? with
  | none => .pure (none, [])
  | some t =>
      match gRow inp st ext a t (recut a) (obs a) with
      | none => .pure (none, [])
      | some i₀ =>
          let μb := inp.reader (rch st a i₀)
          let bs := argmaxP inp.G (lastGraph t) (obsS inp ext a (recut a) (obs a) i₀) i₀
          (if contFlag t then .pure (some (lastMatch t i₀, 0))
            else bestTitle (fun w => readChain μb (ext.debits a i₀ w) (recut a w))
              ((List.finRange k).filter fun w => (i₀, w) ∈ (lastGraph t).edges)).bind fun r =>
            let w := match r with
              | some p => p.1
              | none => lastMatch t i₀
            (clipTitle inp st ext spareHost a i₀ w).bind fun cc =>
              (rowWit μb (inp.reader i₀) (st.layout a).child.W_slot (spareHost a) (depthS k)
                  (fun _ => 12 - guardC K k inp.j) (plainHeld (lastHeld t))
                  (ext.debits a i₀ w ++ recut a bs ++ rep12 ((lastHeld t).map TK.WeightedSlot.slot))
                  (ext.debits a i₀ bs ++ recut a w)).map fun XY =>
                (some (i₀, ⟨a, rch st a i₀, XY.1, XY.2⟩),
                  cc ++ if Fm k * fW (inp.reader i₀) / (200 * k) <
                      KtaxF k * gExc inp st ext a t (recut a) (obs a) i₀
                    then candsW i₀ (rch st a i₀) XY.1 XY.2 else [])

end GuardStage

/-! ### What the guard stage guarantees -/

section GuardSpec

variable {n K k : ℕ} {C_w : ℝ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k}
  {j₀ : ℕ} {st : DensePrelimState n K k} {ext : DenseAuditExtData n K k}
  {β : Type*} [DecidableEq β] {blk : Fin k → β} {spareHost : Fin 2 → CakeSlot}
  {steps : Fin 2 → List (ChildStep n K k)} {recut : Fin 2 → Fin k → List CakeSlot}

/-- The guard margin lies in `[11, 13]`. -/
lemma guardC_bounds (hinp : inp.Valid j₀ V) (hdense : inp.j ≤ GlobalComplexity.levelsH K) :
    11 ≤ guardC K k inp.j ∧ guardC K k inp.j ≤ 13 := by
  have hlev := childLevel hinp hdense
  have hu1 : u_cont_tol TK.T_trial K k (inp.j + 1) ≤ 1 := hlev.u_le_a.trans hlev.a_le_one
  have hγ : gamma_margin K (inp.j + 1) ≤ 13 := by
    unfold gamma_margin
    have hH : (GlobalComplexity.levelsH K : ℕ) = H_levels K := rfl
    have hj : ((inp.j + 1 : ℕ) : ℝ) ≤ ((H_levels K + 2 : ℕ) : ℝ) := by
      rw [← hH]; exact_mod_cast (show inp.j + 1 ≤ GlobalComplexity.levelsH K + 2 by omega)
    have hpos : (0 : ℝ) < ((H_levels K + 2 : ℕ) : ℝ) := by positivity
    have := (div_le_one hpos).mpr hj
    push_cast at this ⊢
    linarith
  unfold guardC
  constructor <;> linarith [hlev.γ_ge, hlev.u_nonneg]

/-- The slack `ξ + N^{-100}` fits five sixths of half the continuation error `ε_g`. -/
lemma slack_le (hk : 1 ≤ k) : xiTol k + ypow k 100 ≤ 5 / 6 * (eps_g_tol TK.T_trial k / 2) := by
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have he : eps_g_tol TK.T_trial k / 2 = 5 * ypow k 36 := by
    unfold eps_g_tol tau_0_tol
    rw [show TK.T_trial = 35 from rfl, ypow_def, ypow_add' k (rfl : 35 + 1 = 36), ypow_one]
    unfold N_prec
    field_simp
    ring
  rw [he]
  unfold xiTol
  have h1 := ypow_anti hk (show 37 ≤ 40 by norm_num)
  have h2 := ypow_anti hk (show 37 ≤ 100 by norm_num)
  have h3 := ypow_succ_le hk 36
  have h4 := ypow_pos hk 36
  linarith

/-- The physical value of the held chart on the readings. -/
lemma obsSE_heldSum {E : List (TK.WeightedSlot (Fin k))} {C : Option CakeSlot}
    {fresh : Fin k → List CakeSlot} {o : RestoreObs n k}
    (ho : RestoreObs.OK V inp (E.map TK.WeightedSlot.slot) C fresh o) (i : Fin k) :
    obsSE inp E o i = heldSum (V (inp.reader i)) E := by
  unfold obsSE heldSum
  exact congrArg List.sum (List.map_congr_left fun e he => hv_eq ho he i)

/-- The effective value is at most the physical value. -/
lemma HeldFacts.effVal_le_sum {W : Set ℝ} {E : List (TK.WeightedSlot (Fin k))} {β' : ℝ}
    (h : HeldFacts W E β') (v : CakeValuation) : TK.wslotEffVal v E ≤ heldSum v E := by
  unfold TK.wslotEffVal heldSum
  refine List.sum_le_sum fun e he => ?_
  have := residual_le_one (h.ref e he)
  exact mul_le_of_le_one_left (v.val_nonneg _) this

/-- **The matched title is worth at least minus the child's slot** in the child's model. -/
theorem child_matched_low (hinp : inp.Valid j₀ V) (hdense : inp.j ≤ GlobalComplexity.levelsH K)
    (hst : st.Valid j₀ V inp) (hext : DenseAuditExtValid j₀ V inp st ext) (a : Fin 2)
    {steps : List (ChildStep n K k)}
    (hrec : LayoutRecord.Valid C_w j₀ V inp (st.layout a).child steps)
    {recut : Fin k → List CakeSlot} (hok : RecutOK V st blk a steps recut)
    (hnl : NoLift V inp steps)
    (hfree : ∀ i, ∃ x₀, (i, x₀) ∈ inp.G.edges ∧ ext.debits a i x₀ = [])
    {t : ChildStep n K k} (ht : steps.getLast? = some t) (i : Fin k) :
    -(V (inp.reader (rch st a i))).val (st.layout a).child.W_slot.toSet ≤
      -listVal (V (inp.reader (rch st a i))) (ext.debits a i (lastMatch t i)) +
        listVal (V (inp.reader (rch st a i))) (recut (lastMatch t i)) := by
  have hk : 1 ≤ k := (childLevel hinp hdense).hk
  obtain ⟨hpw, -, hval⟩ := recut_transfer_facts hst hrec hok
  obtain ⟨x₀, hx₀, hdeb⟩ := hfree i
  obtain ⟨hH, hM⟩ := lastHeld_facts hinp hdense hst a hrec ht
  have hLB := last_full_graph hinp hdense hst hext a hrec hnl hfree t ht i x₀ hx₀
  have hr : V ((st.layout a).child.reader i) = V (inp.reader (rch st a i)) := by
    rw [reader_rch hst a i]
  rw [chain_list hst hext a steps hpw hval hx₀, chain_list hst hext a steps hpw hval (hM i)] at hLB
  rw [hr, hdeb] at hLB
  set μ := V (inp.reader (rch st a i))
  set E := lastHeld t
  set β' := lastTol K k inp.j t
  set m := lastMatch t i
  have hg0 : 0 ≤ listVal μ (recut x₀) := listVal_nonneg _ _
  have hrf0 : 0 ≤ TK.wslotRefundVal μ E x₀ := by
    unfold TK.wslotRefundVal
    exact List.sum_nonneg fun y hy => by
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hy
      exact mul_nonneg (hH.ref e he x₀) (μ.val_nonneg _)
  have hfit : β' * TK.wslotEffVal μ E + TK.wslotRefundVal μ E m ≤
      μ.val (st.layout a).child.W_slot.toSet := by
    have h1 : β' * TK.wslotEffVal μ E + TK.wslotRefundVal μ E m ≤
        (E.map fun e => μ.val e.slot.toSet).sum := by
      unfold TK.wslotEffVal TK.wslotRefundVal
      rw [← List.sum_map_mul_left, ← List.sum_map_add]
      refine List.sum_le_sum fun e he => ?_
      have hr0 := hH.res_nonneg hk he
      have hm' := refund_le_sub_res (hH.ref e he) m
      have hv := μ.val_nonneg e.slot.toSet
      have : β' * TK.wslotResidual e ≤ TK.wslotResidual e := mul_le_of_le_one_left hr0 hH.β1
      nlinarith
    exact h1.trans (hH.sum_le_W μ)
  simp only [listVal, List.map_nil, List.sum_nil, neg_zero, zero_add] at hLB
  unfold listVal at hg0 ⊢
  linarith

theorem clipTitle_spec (h : ProbeHyp C_w j₀ V inp st ext blk spareHost steps recut) (a : Fin 2)
    (i w : Fin k)
    (hμ : listVal (V (inp.reader (rch st a i))) (ext.debits a i w) ≤
      2 * (V (inp.reader (rch st a i))).val (st.layout a).child.W_slot.toSet) :
    RWTree.Spec V (fun cs => cs.length ≤ 2 ∧
        (4 * inp.mval V i (st.layout a).child.W_slot.toSet ≤
            listVal (V (inp.reader i)) (ext.debits a i w) → ∃ c ∈ cs, DiscExact V inp c))
      91 (clipTitle inp st ext spareHost a i w) := by
  classical
  have hk := h.hk
  have hinp := h.inp_valid
  set Wa := (st.layout a).child.W_slot with hWa
  set deb := ext.debits a i w with hdebdef
  have hlen : deb.length ≤ 5 := h.ext_valid.debits_len a i _
  have hdsub : ∀ S ∈ deb, S.toSet ⊆ Wa.toSet := fun S hS => h.ext_valid.debits_sub a i _ S hS
  have hwpos : 0 < inp.mval V i Wa.toSet := by
    have := h.slot_pos a i
    have := hinp.mval_pos i
    have := Fm_pos hk
    unfold Fm at this
    rw [← Fslot_eq] at this
    nlinarith
  unfold clipTitle
  refine RWTree.Spec.mono_budget (q₁ := deb.length + (1 +
    OracleEncBotDebitLay.auditECost ([Wa, Wa].length + deb.length))) ?_ (by
      unfold OracleEncBotDebitLay.auditECost; simp only [List.length_cons, List.length_nil]
      omega)
  refine (readListV_spec V (inp.reader i) deb).bind fun vd hvd => ?_
  refine (readSlot1_spec V (inp.reader i) Wa).bind fun vw hvw => ?_
  split_ifs with hlt
  · refine (OracleEncBotDebitLay.auditE_spec V (inp.reader (rch st a i)) (inp.reader i) Wa
      (spareHost a) (h.spare_disj a) (h.spare_fit a (rch st a i)) [Wa, Wa] deb
      (fun S hS => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hS
                      rcases hS with rfl | rfl <;> exact le_rfl)
      hdsub (by simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
                unfold listVal at hμ; linarith)
      (by simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
          rw [hvd, hvw] at hlt; unfold listVal at hlt; linarith)).map fun XY hXY => ?_
    obtain ⟨hX, hY, heq, hgap⟩ := hXY
    refine ⟨by simp, fun hclip => ?_⟩
    have hden : (2 * (6 * (([Wa, Wa].length + deb.length : ℕ) : ℝ) + 4)) ≤ 92 := by
      have : (([Wa, Wa].length + deb.length : ℕ) : ℝ) ≤ 7 := by
        simp only [List.length_cons, List.length_nil]
        exact_mod_cast (show 0 + 1 + 1 + deb.length ≤ 7 by omega)
      linarith
    have hnum : 2 * inp.mval V i Wa.toSet ≤ (deb.map fun S => (V (inp.reader i)).val S.toSet).sum -
        ([Wa, Wa].map fun S => (V (inp.reader i)).val S.toSet).sum := by
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
      unfold listVal at hclip
      unfold EnclosedLevelInput.mval at hclip ⊢
      linarith
    have hpos : (0 : ℝ) < 2 * (6 * (([Wa, Wa].length + deb.length : ℕ) : ℝ) + 4) := by positivity
    have hg1 := div_le_of_le_mul_aux hpos hgap
    have hFW := h.slot_pos a i
    have hw0 := hinp.mval_pos i
    have hbig := clip_gap_big hk
    have hgap2 : 2 * ypow k 18000 * inp.mval V i inp.W_slot.toSet <
        |inp.mval V i XY.1.toSet - inp.mval V i XY.2.toSet| := by
      have hab := abs_nonneg ((V (inp.reader i)).val XY.1.toSet - (V (inp.reader i)).val XY.2.toSet)
      have h92 : 2 * inp.mval V i Wa.toSet ≤
          92 * |(V (inp.reader i)).val XY.1.toSet - (V (inp.reader i)).val XY.2.toSet| := by
        nlinarith
      unfold EnclosedLevelInput.mval
      unfold EnclosedLevelInput.mval at hFW h92 hw0
      nlinarith
    have hXW : XY.1.toSet ⊆ inp.W_slot.toSet := hX.trans (childSlot_sub h.st_valid a)
    have hYW : XY.2.toSet ⊆ inp.W_slot.toSet := hY.trans (h.spare_sub a)
    have hμeq : inp.mval V (rch st a i) XY.1.toSet = inp.mval V (rch st a i) XY.2.toSet := heq
    rcases pair_disc hinp hXW hYW hμeq hgap2 with hd | hd
    · exact ⟨_, List.mem_cons_self, hd⟩
    · exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, hd⟩
  · refine .pure ⟨by simp, fun hclip => ?_⟩
    rw [hvd, hvw] at hlt
    unfold listVal at hclip hlt
    unfold EnclosedLevelInput.mval at hclip hwpos
    linarith

/-- The multiplier of a guard's witness is at most `N^4`. -/
lemma rowMult_le_Cprobe' (hinp : inp.Valid j₀ V) (hdense : inp.j ≤ GlobalComplexity.levelsH K)
    {tP tQ e : ℕ}
    (htP : (tP : ℝ) ≤ 5 + 21100 * GlobalComplexity.budgetA K (inp.j - 1) +
      12 * divSlotCap K (inp.j + 1))
    (htQ : (tQ : ℝ) ≤ 5 + 21100 * GlobalComplexity.budgetA K (inp.j - 1))
    (he : e ≤ divSlotCap K (inp.j + 1)) : rowMult tP tQ e (depthS k) ≤ C_probe k := by
  have hk1 : 1 ≤ k := le_trans (by norm_num) hinp.two_le_k
  have hk : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  have hA := budgetA_le_four_k_sq hinp (inp.j - 1)
  have hD := divSlotCap_le_two_k hinp hdense
  have he' : (e : ℝ) ≤ 2 * k := le_trans (by exact_mod_cast he) hD
  have hs : (depthS k : ℝ) ≤ 124 * (1000 * k + 1) := by
    unfold depthS
    have := Nat.log_le_self 2 (1000 * k)
    have h2 : (Nat.log 2 (1000 * k) : ℝ) ≤ 1000 * k := by exact_mod_cast this
    push_cast
    linarith
  have hC : C_probe k = (1000 * (k : ℝ)) ^ 4 := by
    unfold C_probe
    rw [← ypow_def, ← inv_pow, inv_inv]
    rfl
  rw [hC]
  unfold rowMult rowLen
  push_cast
  have he0 : (0 : ℝ) ≤ e := by positivity
  have hs0 : (0 : ℝ) ≤ depthS k := by positivity
  have hes : (e : ℝ) * (depthS k) ≤ 2 * k * (124 * (1000 * k + 1)) :=
    mul_le_mul he' hs hs0 (by positivity)
  have hk2 : (k : ℝ) ^ 2 ≤ (k : ℝ) ^ 4 := pow_le_pow_right₀ hk (by norm_num)
  have hk3 : (k : ℝ) ≤ (k : ℝ) ^ 4 := by nlinarith
  have hk4 : (1 : ℝ) ≤ (k : ℝ) ^ 4 := one_le_pow₀ hk
  nlinarith

/-- The grants of distinct titles of a row's neighborhood cost at most the audience readings. -/
lemma ProbeHyp.sum_nbr_len (h : ProbeHyp C_w j₀ V inp st ext blk spareHost steps recut) (a : Fin 2)
    (i : Fin k) (ws : List (Fin k)) (hnd : ws.Nodup) (hws : ∀ w ∈ ws, (i, w) ∈ inp.G.edges) :
    (((ws.map fun w => (recut a w).length).sum : ℕ) : ℝ) ≤
      21002 * GlobalComplexity.budgetA K (inp.j - 1) := by
  classical
  have hinp := h.inp_valid
  have hread := sum_titleReaders_le_of_frag2 hinp (h.frag a)
  have h1 : (ws.map fun w => (recut a w).length).sum ≤
      ∑ l, (intactGrants st a (recut a) l).length * (titleReaders inp l).card := by
    rw [← List.sum_toFinset _ hnd]
    refine le_trans (Finset.sum_le_sum fun w hw => ?_) (Finset.sum_le_sum_of_subset
      (Finset.subset_univ _))
    have hw' := hws w (List.mem_toFinset.mp hw)
    have hcard : 1 ≤ (titleReaders inp w).card := Finset.card_pos.mpr
      ⟨inp.reader i, Finset.mem_image_of_mem _ (BipOpenGraph.mem_readers.mpr hw')⟩
    have : (recut a w).length ≤ (intactGrants st a (recut a) w).length := by simp [intactGrants]
    nlinarith
  have : (Dcoef + 10002) * GlobalComplexity.budgetA K (inp.j - 1) =
      21002 * GlobalComplexity.budgetA K (inp.j - 1) := by unfold Dcoef; ring
  have h1R : (((ws.map fun w => (recut a w).length).sum : ℕ) : ℝ) ≤
      ((∑ l, (intactGrants st a (recut a) l).length * (titleReaders inp l).card : ℕ) : ℝ) := by
    exact_mod_cast h1
  linarith

/-- What the guard stage of layout `a` guarantees. -/
def GuardPost (V : Fin n → CakeValuation) (inp : EnclosedLevelInput n K k)
    (st : DensePrelimState n K k) (ext : DenseAuditExtData n K k) (spareHost : Fin 2 → CakeSlot)
    (steps : Fin 2 → List (ChildStep n K k)) (recut : Fin 2 → Fin k → List CakeSlot)
    (obs : Fin 2 → RestoreObs n k) (fW : Fin n → ℝ) (a : Fin 2)
    (res : Option (Fin k × SignedRecutWit k) × List (CakeSlot × Fin k × Fin k)) : Prop :=
  res.2.length ≤ 4 ∧
  (∀ i₀ w, res.1 = some (i₀, w) → ∃ t, (steps a).getLast? = some t ∧
      gRow inp st ext a t (recut a) (obs a) = some i₀) ∧
  (∀ t i₀, (steps a).getLast? = some t → gRow inp st ext a t (recut a) (obs a) = some i₀ →
    ∃ w : SignedRecutWit k, res.1 = some (i₀, w) ∧ w.lay = a ∧ w.r_other = rch st a i₀ ∧
      w.X.toSet ⊆ (st.layout a).child.W_slot.toSet ∧ w.Y.toSet ⊆ (spareHost a).toSet ∧
      inp.mval V w.r_other w.X.toSet = inp.mval V w.r_other w.Y.toSet ∧
      ((∀ c ∈ res.2, ¬ DiscExact V inp c) →
        gExc inp st ext a t (recut a) (obs a) i₀ ≤
          C_probe k * |inp.mval V i₀ w.X.toSet - inp.mval V i₀ w.Y.toSet|) ∧
      (Fm k * fW (inp.reader i₀) / (200 * k) < KtaxF k * gExc inp st ext a t (recut a) (obs a) i₀ →
        (w.X, i₀, w.r_other) ∈ res.2 ∧ (w.Y, i₀, w.r_other) ∈ res.2))

end GuardSpec

section GuardStageSpec

variable {n K k : ℕ} {C_w : ℝ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k}
  {j₀ : ℕ} {st : DensePrelimState n K k} {ext : DenseAuditExtData n K k}
  {β : Type*} [DecidableEq β] {blk : Fin k → β} {spareHost : Fin 2 → CakeSlot}
  {steps : Fin 2 → List (ChildStep n K k)} {recut : Fin 2 → Fin k → List CakeSlot}

/-- The kept graph lies in the call's graph and contains the matching. -/
lemma lastGraph_facts (hst : st.Valid j₀ V inp) (a : Fin 2) {steps : List (ChildStep n K k)}
    (hrec : LayoutRecord.Valid C_w j₀ V inp (st.layout a).child steps) {t : ChildStep n K k}
    (ht : steps.getLast? = some t) :
    (lastGraph t).edges ⊆ inp.G.edges ∧ ∀ i, (i, lastMatch t i) ∈ (lastGraph t).edges := by
  have hF := lastFacts hrec ht
  have hGc : (st.layout a).child.G = inp.G := (hst.child_frame a).2.2.2
  have hgr : t.input.G.edges ⊆ inp.G.edges := by have := hF.graph; rwa [hGc] at this
  have hs := hF.sem
  unfold lastGraph lastMatch
  rcases hto : t.out with ⟨g, M⟩ | ⟨g, T, G', M', newA⟩ | ⟨acct, kind⟩ | ⟨D, i₁, i₂⟩
  · rw [hto] at hs; exact ⟨hgr, hs.2.1⟩
  · rw [hto] at hs; exact ⟨hs.2.2.1.trans hgr, hs.2.2.2.2.1⟩
  · rw [hto] at hs; exact ⟨hs.1.G_div_sub.trans hgr, hs.1.matching⟩
  · exact ⟨hgr, hF.valid.matching⟩

lemma readChain_spec (V : Fin n → CakeValuation) (b : Fin n) (deb cg : List CakeSlot) :
    RWTree.Spec V (fun x => x = -listVal (V b) deb + listVal (V b) cg) (deb.length + cg.length)
      (readChain b deb cg) :=
  (readListV_spec V b deb).bind fun x hx => (readListV_spec V b cg).map fun y hy => by
    rw [hx, hy]

lemma listVal_slots (v : CakeValuation) (E : List (TK.WeightedSlot (Fin k))) :
    listVal v (E.map TK.WeightedSlot.slot) = heldSum v E := by
  unfold listVal heldSum; rw [List.map_map]; rfl

lemma sum_plainHeld (v : CakeValuation) (c : ℝ) (E : List (TK.WeightedSlot (Fin k))) :
    ((plainHeld E).map fun e => c * v.val e.slot.toSet).sum = c * heldSum v E := by
  unfold plainHeld heldSum
  rw [List.map_map, ← List.sum_map_mul_left]
  rfl

lemma sum_plainHeld_one (v : CakeValuation) (E : List (TK.WeightedSlot (Fin k))) :
    ((plainHeld E).map fun e => v.val e.slot.toSet).sum = heldSum v E := by
  unfold plainHeld heldSum; rw [List.map_map]; rfl

/-- **The guard stage of a layout** witnesses the guard excess of its first significant row,
unless the lead title is a clipped discrepancy. -/
theorem guardStage_spec (h : ProbeHyp C_w j₀ V inp st ext blk spareHost steps recut)
    {obs : Fin 2 → RestoreObs n k}
    (hobs : ∀ a, RestoreObs.OK V inp ((heldOf (steps a)).map TK.WeightedSlot.slot) none (recut a)
      (obs a))
    (fW : Fin n → ℝ) (a : Fin 2) :
    SpecDep V (fun res m => GuardPost V inp st ext spareHost steps recut obs fW a res ∧
        (m : ℝ) ≤ 5 * k + 443002 * GlobalComplexity.budgetA K (inp.j - 1) + 257 +
          (divSlotCap K (inp.j + 1) : ℝ) * (23 * depthS k + 131))
      (guardStage inp st ext spareHost steps recut obs fW a) := by
  classical
  have hk := h.hk
  have hinp := h.inp_valid
  set A := GlobalComplexity.budgetA K (inp.j - 1) with hAdef
  have hA0 : 0 ≤ A := le_trans zero_le_one (one_le_A hinp)
  have hk0 : (0 : ℝ) ≤ k := by positivity
  have hRHS0 : (0 : ℝ) ≤ 5 * k + 443002 * A + 257 +
      (divSlotCap K (inp.j + 1) : ℝ) * (23 * depthS k + 131) := by positivity
  obtain ⟨t, ht⟩ := h.last a
  unfold guardStage
  rw [ht]
  dsimp only
  rcases hg : gRow inp st ext a t (recut a) (obs a) with _ | i₀
  · refine .pure ⟨⟨by simp, (fun i₀ w hw => by cases hw), fun t' i₀ ht' hg' => ?_⟩, by
      push_cast; exact hRHS0⟩
    rw [ht] at ht'; cases ht'; rw [hg] at hg'; cases hg'
  -- the row and its pruned rival
  dsimp only
  have hcond := List.find?_some hg
  simp only [decide_eq_true_eq] at hcond
  obtain ⟨hne, -⟩ := hcond
  obtain ⟨hH, hM⟩ := lastHeld_facts hinp h.dense h.st_valid a (h.record a) ht
  obtain ⟨hLG, hML⟩ := lastGraph_facts h.st_valid a (h.record a) ht
  obtain ⟨hpw, hcgW, hval⟩ := recut_transfer_facts h.st_valid (h.record a) (h.recut_ok a)
  set Wa := (st.layout a).child.W_slot with hWa
  set μ := V (inp.reader (rch st a i₀)) with hμdef
  set m := lastMatch t i₀ with hmdef
  set E := lastHeld t with hEdef
  set fS := obsS inp ext a (recut a) (obs a) i₀ with hfS
  set bs := argmaxP inp.G (lastGraph t) fS i₀ with hbsdef
  obtain ⟨hbsG, hbsD, hbsmax⟩ := argmaxP_spec fS hne
  set F : Fin k → ℝ := fun w => -listVal μ (ext.debits a i₀ w) + listVal μ (recut a w) with hFdef
  set cands := (List.finRange k).filter fun w => (i₀, w) ∈ (lastGraph t).edges with hcands
  have hmc : m ∈ cands := by
    rw [hcands, List.mem_filter]; exact ⟨List.mem_finRange _, by simpa using hML i₀⟩
  have hcandsG : ∀ w ∈ cands, (i₀, w) ∈ (lastGraph t).edges := fun w hw => by
    rw [hcands, List.mem_filter] at hw; simpa using hw.2
  -- the first stage: the lead title
  have hS1 : SpecDep V (fun r m₁ => (∃ w x, r = some (w, x) ∧ (i₀, w) ∈ (lastGraph t).edges ∧
        (contFlag t = true → w = m) ∧ (contFlag t = false → ∀ w' ∈ cands, F w' ≤ F w)) ∧
        (m₁ : ℝ) ≤ 5 * k + 21002 * A)
      (if contFlag t = true then RWTree.pure (some (lastMatch t i₀, (0 : ℝ)))
        else bestTitle (fun w => readChain (inp.reader (rch st a i₀)) (ext.debits a i₀ w)
          (recut a w)) cands) := by
    split_ifs with hc
    · exact .pure ⟨⟨m, 0, rfl, hML i₀, fun _ => rfl, (fun h' => by rw [hc] at h'; cases h')⟩,
        by push_cast; positivity⟩
    · refine (SpecDep.of_spec (bestTitle_spec V _ F
        (fun w => (ext.debits a i₀ w).length + (recut a w).length)
        (fun w => readChain_spec V _ _ _) cands)).mono fun r m₁ ⟨⟨_, hr⟩, hm₁⟩ => ?_
      obtain ⟨w₀, x₀, hr0, hw₀, hx₀, hmax⟩ := hr (List.ne_nil_of_mem hmc)
      refine ⟨⟨w₀, x₀, hr0, hcandsG w₀ hw₀, fun h' => absurd h' hc,
        fun _ w' hw' => hx₀ ▸ hmax w' hw'⟩, ?_⟩
      have hnd : cands.Nodup := (List.nodup_finRange k).filter _
      have hsum := h.sum_nbr_len a i₀ cands hnd fun w hw => hLG (hcandsG w hw)
      have hdeb : (cands.map fun w => (ext.debits a i₀ w).length).sum ≤ cands.length * 5 :=
        List.sum_le_length_nsmul _ 5 (fun x hx => by
          obtain ⟨w, -, rfl⟩ := List.mem_map.mp hx; exact h.ext_valid.debits_len a i₀ w) |>.trans
          (by simp)
      have hcl : cands.length ≤ k := (List.length_filter_le _ _).trans (by simp)
      have hm₁' : (m₁ : ℝ) ≤ ((cands.map fun w => (ext.debits a i₀ w).length).sum : ℕ) +
          ((cands.map fun w => (recut a w).length).sum : ℕ) := by
        have : m₁ ≤ (cands.map fun w => (ext.debits a i₀ w).length).sum +
            (cands.map fun w => (recut a w).length).sum := by
          rw [← List.sum_map_add]; exact hm₁
        exact_mod_cast this
      have hdebR : (((cands.map fun w => (ext.debits a i₀ w).length).sum : ℕ) : ℝ) ≤ 5 * k := by
        have : (cands.map fun w => (ext.debits a i₀ w).length).sum ≤ 5 * k := by nlinarith
        exact_mod_cast this
      linarith
  refine hS1.bind fun r m₁ ⟨⟨w, x, hr, hwL, hwc, hwmax⟩, hm₁⟩ => ?_
  subst hr
  dsimp only
  have hwG : (i₀, w) ∈ inp.G.edges := hLG hwL
  -- the lead title leads the matched title in the child's model
  have hFw : F m ≤ F w := by
    by_cases hc : contFlag t = true
    · rw [hwc hc]
    · exact hwmax (Bool.eq_false_iff.mpr hc) m hmc
  have hlow := child_matched_low hinp h.dense h.st_valid h.ext_valid a (h.record a) (h.recut_ok a)
    (h.no_lift a) (h.free a) ht i₀
  have hgW : ∀ x, listVal μ (recut a x) ≤ μ.val Wa.toSet := by
    intro x
    have hp := hpw x
    unfold intactGrants at hp
    unfold listVal
    rw [← val_slotListSet_of_pw _ (List.pairwise_append.mp hp).2.1]
    exact μ.val_mono (hcgW x)
  have hμw : listVal μ (ext.debits a i₀ w) ≤ 2 * μ.val Wa.toSet := by
    have := hgW w
    simp only [hFdef] at hFw
    linarith
  refine (SpecDep.of_spec (clipTitle_spec h a i₀ w hμw)).bind fun cc m₂ ⟨⟨hcclen, hccclip⟩, hm₂⟩ => ?_
  -- the guard's witness
  set P := ext.debits a i₀ w ++ recut a bs ++ rep12 (E.map TK.WeightedSlot.slot) with hPdef
  set Q := ext.debits a i₀ bs ++ recut a w with hQdef
  have hsubL : ∀ x, ∀ S ∈ recut a x, S.toSet ⊆ Wa.toSet :=
    fun x S hS => (subset_slotListSet hS).trans (hcgW x)
  have hP : ∀ S ∈ P, S.toSet ⊆ Wa.toSet := fun S hS => by
    rcases List.mem_append.mp hS with hS | hS
    · rcases List.mem_append.mp hS with hS | hS
      · exact h.ext_valid.debits_sub a i₀ w S hS
      · exact hsubL bs S hS
    · obtain ⟨e, he, rfl⟩ := List.mem_map.mp (mem_rep12 hS)
      exact hH.sub e he
  have hQ : ∀ S ∈ Q, S.toSet ⊆ Wa.toSet := fun S hS => by
    rcases List.mem_append.mp hS with hS | hS
    · exact h.ext_valid.debits_sub a i₀ bs S hS
    · exact hsubL w S hS
  have hE' : ∀ e ∈ plainHeld E, e.slot.toSet ⊆ Wa.toSet := fun e he => by
    unfold plainHeld at he
    obtain ⟨e', he', rfl⟩ := List.mem_map.mp he
    exact hH.sub e' he'
  obtain ⟨hC11, hC13⟩ := guardC_bounds hinp h.dense
  have hcf : ∀ e ∈ plainHeld E, |(fun _ => 12 - guardC K k inp.j) e| ≤ 1 := fun _ _ => by
    rw [abs_le]; constructor <;> linarith
  -- the child's guard
  have hr : V ((st.layout a).child.reader i₀) = μ := by rw [hμdef, reader_rch h.st_valid a i₀]
  have hchain : ∀ x, (i₀, x) ∈ inp.G.edges →
      chainScore V (st.layout a).child.reader (st.layout a).child.A_mod (steps a) i₀ x = F x := by
    intro x hx
    rw [chain_list h.st_valid h.ext_valid a (steps a) hpw hval hx]
  have hguard : guardC K k inp.j * heldSum μ E ≤ F w - F bs := by
    have hcg := child_guard hinp h.dense h.st_valid h.ext_valid a (h.record a) (h.no_lift a)
      (h.free a) ht hbsG hbsD
    rw [hr] at hcg
    by_cases hc : contFlag t = true
    · have := hcg.1 hc
      rw [hchain _ (hM i₀), hchain _ hbsG] at this
      rw [hwc hc]; exact this
    · obtain ⟨wc, hwcL, hlead⟩ := hcg.2
      rw [hchain _ (hLG hwcL), hchain _ hbsG] at hlead
      have := hwmax (Bool.eq_false_iff.mpr hc) wc (by
        rw [hcands, List.mem_filter]; exact ⟨List.mem_finRange _, by simpa using hwcL⟩)
      linarith
  have hmodel : listVal μ P - listVal μ Q ≤
      ((plainHeld E).map fun e => (fun _ => 12 - guardC K k inp.j) e * μ.val e.slot.toSet).sum := by
    rw [sum_plainHeld, hPdef, hQdef, listVal_append, listVal_append, listVal_append, listVal_rep12,
      listVal_slots]
    simp only [hFdef] at hguard
    linarith
  have hW := rowWit_spec V (inp.reader (rch st a i₀)) (inp.reader i₀) (h.spare_disj a)
    (h.spare_fit a (rch st a i₀)) (depthS k) (fun _ => 12 - guardC K k inp.j) (plainHeld E) hE' hcf
    P Q hP hQ hmodel
  have hlenE : E.length ≤ divSlotCap K (inp.j + 1) := by
    have := h.held_len a; rwa [heldOf_eq ht] at this
  have hlenP : (P.length : ℝ) ≤ 5 + 21100 * A + 12 * divSlotCap K (inp.j + 1) := by
    have h1 : P.length ≤ 5 + (recut a bs).length + 12 * divSlotCap K (inp.j + 1) := by
      rw [hPdef, List.length_append, List.length_append, length_rep12, List.length_map]
      have := h.ext_valid.debits_len a i₀ w
      omega
    have h2 := h.recut_len a hbsG
    have : (P.length : ℝ) ≤ 5 + (recut a bs).length + 12 * divSlotCap K (inp.j + 1) := by
      exact_mod_cast h1
    linarith
  have hlenQ : (Q.length : ℝ) ≤ 5 + 21100 * A := by
    have h1 : Q.length ≤ 5 + (recut a w).length := by
      rw [hQdef, List.length_append]; have := h.ext_valid.debits_len a i₀ bs; omega
    have h2 := h.recut_len a hwG
    have : (Q.length : ℝ) ≤ 5 + (recut a w).length := by exact_mod_cast h1
    linarith
  have hlenE' : (plainHeld E).length ≤ divSlotCap K (inp.j + 1) := by
    unfold plainHeld; rw [List.length_map]; exact hlenE
  refine (SpecDep.of_spec hW).map fun XY m₃ ⟨⟨hX, hY, heq, hcov⟩, hm₃⟩ => ?_
  refine ⟨⟨?_, fun i₁ w₁ hw₁ => ⟨t, ht, ?_⟩, fun t' i₁ ht' hg' => ?_⟩, ?_⟩
  · simp only [List.length_append]
    split_ifs <;> simp [candsW] <;> omega
  · simp only [Option.some.injEq, Prod.mk.injEq] at hw₁
    rw [hg, hw₁.1]
  · rw [ht] at ht'; cases ht'; rw [hg] at hg'; cases hg'
    refine ⟨⟨a, rch st a i₀, XY.1, XY.2⟩, rfl, rfl, rfl, hX, hY, heq, fun hnone => ?_,
      fun hfit => ?_⟩
    · -- the witness covers the guard excess
      have hunc : listVal (V (inp.reader i₀)) (ext.debits a i₀ w) <
          4 * inp.mval V i₀ Wa.toSet := by
        by_contra hc
        obtain ⟨c, hc', hd⟩ := hccclip (le_of_not_gt hc)
        exact hnone c (List.mem_append_left _ hc') hd
      have hcall := call_guard h.ext_valid a hpw hwG hbsG hunc
      have ho := hobs a
      rw [heldOf_eq ht] at ho
      have hsv := obsSE_heldSum ho i₀
      have hsw : fS w = inp.score V (intactGrants st a (recut a)) i₀ w := by
        rw [hfS]; unfold obsS
        exact obsSC_eq ho (fg := intactGrants st a (recut a)) (old := (st.layout a).placed)
          (fun _ => rfl) hpw (fun i l hil => h.ext_valid.placedVal_eq a i l hil) hwG
      have hsb : fS bs = inp.score V (intactGrants st a (recut a)) i₀ bs := by
        rw [hfS]; unfold obsS
        exact obsSC_eq ho (fg := intactGrants st a (recut a)) (old := (st.layout a).placed)
          (fun _ => rfl) hpw (fun i l hil => h.ext_valid.placedVal_eq a i l hil) hbsG
      have hlead : fS w ≤ leadObs inp ext a t (recut a) (obs a) i₀ := by
        unfold leadObs
        split_ifs with hc
        · rw [hwc hc]
        · have hneL : ((lastGraph t).neighbors i₀).Nonempty :=
            ⟨m, BipOpenGraph.mem_neighbors.mpr (hML i₀)⟩
          exact (argmaxN_spec fS hneL).2 w hwL
      have hgx : gExc inp st ext a t (recut a) (obs a) i₀ =
          (guardC K k inp.j - xiTol k) * heldSum (V (inp.reader i₀)) E - st.bErr i₀ -
            (leadObs inp ext a t (recut a) (obs a) i₀ - fS bs) := by
        unfold gExc
        simp only [hne, ↓reduceIte]
        rw [hsv]
      have hξ : (1 / 2 : ℝ) ^ depthS k ≤ xiTol k :=
        (half_pow_depthS_le_xi hk).trans
          (mul_le_of_le_one_right (xiTol_pos hk).le (ypow_le_one hk 84))
      have hH0 : 0 ≤ heldSum (V (inp.reader i₀)) E := List.sum_nonneg fun y hy => by
        obtain ⟨e, -, rfl⟩ := List.mem_map.mp hy; exact (V _).val_nonneg _
      have hmult := rowMult_le_Cprobe' hinp h.dense hlenP hlenQ hlenE'
      have hg := abs_nonneg ((V (inp.reader i₀)).val XY.1.toSet - (V (inp.reader i₀)).val XY.2.toSet)
      have hmg := mul_le_mul_of_nonneg_right hmult hg
      rw [sum_plainHeld, sum_plainHeld_one, hPdef, hQdef, listVal_append, listVal_append,
        listVal_append, listVal_rep12, listVal_slots] at hcov
      rw [listVal_append, listVal_append] at hcall
      have hhξ := mul_le_mul_of_nonneg_right hξ hH0
      generalize (1 / 2 : ℝ) ^ depthS k = q at hcov hhξ
      show gExc inp st ext a t (recut a) (obs a) i₀ ≤
        C_probe k * |inp.mval V i₀ XY.1.toSet - inp.mval V i₀ XY.2.toSet|
      unfold EnclosedLevelInput.mval
      rw [hgx]
      rw [hsw] at hlead
      rw [hsb]
      linarith only [hlead, hcall, hcov, hhξ, hmg]
    · simp only [hfit, ↓reduceIte, candsW]
      exact ⟨List.mem_append_right _ List.mem_cons_self,
        List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self)⟩
  · -- the cost
    have hm₂R : (m₂ : ℝ) ≤ 91 := by exact_mod_cast hm₂
    have hm₃R : (m₃ : ℝ) ≤ rowCost P.length Q.length (plainHeld E).length (depthS k) := by
      exact_mod_cast hm₃
    rw [rowCost_eq] at hm₃R
    push_cast at hm₃R
    have hE0 : ((plainHeld E).length : ℝ) ≤ divSlotCap K (inp.j + 1) := by exact_mod_cast hlenE'
    have hs0 : (0 : ℝ) ≤ depthS k := by positivity
    have hEs := mul_le_mul_of_nonneg_right hE0 (show (0 : ℝ) ≤ 23 * depthS k + 11 by positivity)
    push_cast
    linarith only [hm₁, hm₂R, hm₃R, hlenP, hlenQ, hEs]

end GuardStageSpec

/-! ## Part 9: The fit of a demand, and the cost of the readings

A demand above the fit has a witness whose gap exceeds `2 N^{-18000}` of the row's slot
(`fit_gap`), so by `pair_disc` one of its pieces is a discrepancy, which the probe finds. We also
count the readings. Those of a layout cost at most `21004 A_{j-1}` (`ProbeHyp.restore_cost`), and
the rows' witnesses at most `844000 A_{j-1}` beyond `O(k)` and their bisections
(`ProbeHyp.rows_cost`). -/

section Main

variable {n K k : ℕ} {C_w : ℝ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k}
  {j₀ : ℕ} {st : DensePrelimState n K k} {ext : DenseAuditExtData n K k}
  {β : Type*} [DecidableEq β] {blk : Fin k → β} {spareHost : Fin 2 → CakeSlot}
  {steps : Fin 2 → List (ChildStep n K k)} {recut : Fin 2 → Fin k → List CakeSlot}

/-- A taxed demand above the fit has a witness gap above `2 N^{-18000}` of the row's slot. -/
lemma fit_gap (hk : 1 ≤ k) {w D g : ℝ} (hw : 0 < w) (hD : Fm k * w / (200 * k) < KtaxF k * D)
    (hc : D ≤ C_probe k * g) : 2 * ypow k 18000 * w < g := by
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have y1245 := ypow_pos hk 1245
  have y4 := ypow_pos hk 4
  have hKt : KtaxF k * ypow k 1245 = 1 := by unfold KtaxF; field_simp
  have hCp : C_probe k * ypow k 4 = 1 := by unfold C_probe; field_simp
  -- `D` is above `F w N^{-1245} / (200 k)`, and `g` above `D N^{-4}`
  have h1 : Fm k * w / (200 * k) * ypow k 1245 < D := by
    have := mul_lt_mul_of_pos_right hD y1245
    calc Fm k * w / (200 * k) * ypow k 1245 < KtaxF k * D * ypow k 1245 := this
      _ = D * (KtaxF k * ypow k 1245) := by ring
      _ = D := by rw [hKt, mul_one]
  have h2 : D * ypow k 4 ≤ g := by
    have := mul_le_mul_of_nonneg_right hc y4.le
    calc D * ypow k 4 ≤ C_probe k * g * ypow k 4 := this
      _ = g * (C_probe k * ypow k 4) := by ring
      _ = g := by rw [hCp, mul_one]
  have e1 : Fm k * ypow k 1245 * ypow k 4 = ypow k 1252 := by
    unfold Fm
    rw [← ypow_add' k (rfl : 3 + 1245 = 1248), ← ypow_add' k (rfl : 1248 + 4 = 1252)]
  have h3 : ypow k 1252 * w / (200 * k) < g := by
    have := mul_lt_mul_of_pos_right h1 y4
    rw [← e1]
    calc Fm k * ypow k 1245 * ypow k 4 * w / (200 * k)
        = Fm k * w / (200 * k) * ypow k 1245 * ypow k 4 := by ring
      _ < D * ypow k 4 := this
      _ ≤ g := h2
  have e2 : ypow k 1253 = ypow k 1252 * (1000 * (k : ℝ))⁻¹ := by
    rw [ypow_add' k (rfl : 1252 + 1 = 1253), ypow_one]; rfl
  have h4 : ypow k 18000 ≤ ypow k 1253 := ypow_anti hk (by norm_num)
  have y1252 := ypow_pos hk 1252
  have h5 : 2 * ypow k 18000 * w ≤ ypow k 1252 * w / (200 * k) := by
    have h6 : 2 * ypow k 1253 * w ≤ ypow k 1252 * w / (200 * k) := by
      rw [e2, le_div_iff₀ (by positivity)]
      have : (1000 * (k : ℝ))⁻¹ * (200 * k) = 1 / 5 := by field_simp; ring
      calc 2 * (ypow k 1252 * (1000 * (k : ℝ))⁻¹) * w * (200 * k)
          = 2 / 5 * (ypow k 1252 * w) := by rw [mul_comm (ypow k 1252)]; field_simp; ring
        _ ≤ ypow k 1252 * w := by nlinarith [mul_pos y1252 hw]
    nlinarith
  linarith

/-- The readings of one layout cost at most `21004 A_{j-1}`. -/
lemma ProbeHyp.restore_cost (h : ProbeHyp C_w j₀ V inp st ext blk spareHost steps recut)
    (a : Fin 2) :
    ((restoreReadSum inp ((heldOf (steps a)).map TK.WeightedSlot.slot).length (recut a) : ℕ) : ℝ) ≤
      21004 * GlobalComplexity.budgetA K (inp.j - 1) := by
  have hinp := h.inp_valid
  set A := GlobalComplexity.budgetA K (inp.j - 1)
  have hkA := k_le_A hinp
  have hread := sum_titleReaders_le_of_frag2 hinp (h.frag a)
  have hsum : ∑ l, (recut a l).length * (titleReaders inp l).card ≤
      ∑ l, (intactGrants st a (recut a) l).length * (titleReaders inp l).card :=
    Finset.sum_le_sum fun l _ => Nat.mul_le_mul_right _ (by simp [intactGrants])
  have hsumR : ((∑ l, (recut a l).length * (titleReaders inp l).card : ℕ) : ℝ) ≤ 21002 * A := by
    have h1 : ((∑ l, (recut a l).length * (titleReaders inp l).card : ℕ) : ℝ) ≤
        ((∑ l, (intactGrants st a (recut a) l).length * (titleReaders inp l).card : ℕ) : ℝ) := by
      exact_mod_cast hsum
    have : (Dcoef + 10002) * A = 21002 * A := by unfold Dcoef; ring
    linarith
  have hH : ((heldOf (steps a)).map TK.WeightedSlot.slot).length ≤ divSlotCap K inp.j := by
    rw [List.length_map]
    have := h.held_len a
    have := divSlotCap_step (K := K) (j := inp.j) h.dense
    omega
  have hHk : ((((heldOf (steps a)).map TK.WeightedSlot.slot).length * k + k : ℕ) : ℝ) ≤ A := by
    have h1 := k_mul_divSlotCap_le hinp.K_cutoff hinp.k_le (j := inp.j)
      (le_trans h.dense (Nat.le_succ _))
    have h3 : ((heldOf (steps a)).map TK.WeightedSlot.slot).length * k + k ≤
        2 * k * (divSlotCap K inp.j + 1) := by
      have := Nat.mul_le_mul_right k hH
      nlinarith
    have h3R : ((((heldOf (steps a)).map TK.WeightedSlot.slot).length * k + k : ℕ) : ℝ) ≤
        ((2 * k * (divSlotCap K inp.j + 1) : ℕ) : ℝ) := by exact_mod_cast h3
    linarith
  unfold restoreReadSum
  push_cast
  push_cast at hHk hsumR
  linarith

/-- The witnesses of the rows cost at most `166 k + 844000 A_{j-1} + 23 k (D + 1) (s + 1)`. -/
lemma ProbeHyp.rows_cost (h : ProbeHyp C_w j₀ V inp st ext blk spareHost steps recut)
    (obs : Fin 2 → RestoreObs n k) :
    ((∑ i, rowQ inp st ext steps recut obs i : ℕ) : ℝ) ≤
      166 * k + 844000 * GlobalComplexity.budgetA K (inp.j - 1) +
        23 * ((k : ℝ) * ((divSlotCap K (inp.j + 1) + 1 : ℕ) : ℝ) * ((depthS k + 1 : ℕ) : ℝ)) := by
  classical
  have hinp := h.inp_valid
  set A := GlobalComplexity.budgetA K (inp.j - 1)
  -- the rival titles
  have hedge : ∀ a i, (i, lstar inp ext steps recut obs a i) ∈ inp.G.edges := by
    intro a i
    have hne : (inp.G.neighbors i).Nonempty :=
      ⟨inp.M₀ i, BipOpenGraph.mem_neighbors.mpr (hinp.matching i)⟩
    exact (argmaxN_spec _ hne).1
  have hriv : ∀ a, ((∑ i, (recut a (lstar inp ext steps recut obs a i)).length : ℕ) : ℝ) ≤
      21100 * A := by
    intro a
    have hs := sum_rival_length_le hinp (h.frag a) (fun i => lstar inp ext steps recut obs a i)
      (hedge a)
    refine le_trans ?_ hs
    exact_mod_cast Finset.sum_le_sum fun i _ => by simp [intactGrants]
  have hmat : ∀ a, ((∑ i, (recut a (matchOf (steps a) i)).length : ℕ) : ℝ) ≤ 21100 * A := by
    intro a
    have hs := sum_matched_length_le hinp (h.frag a) (matchOf (steps a))
    refine le_trans ?_ hs
    exact_mod_cast Finset.sum_le_sum fun i _ => by simp [intactGrants]
  have hDs : divSlotCap K (inp.j + 1) * (23 * depthS k + 11) ≤
      23 * ((divSlotCap K (inp.j + 1) + 1) * (depthS k + 1)) := by nlinarith
  have hpt : ∀ i, rowQ inp st ext steps recut obs i ≤
      166 + 10 * ((recut 0 (lstar inp ext steps recut obs 0 i)).length +
        (recut 1 (lstar inp ext steps recut obs 1 i)).length) +
      10 * ((recut 0 (matchOf (steps 0) i)).length + (recut 1 (matchOf (steps 1) i)).length) +
      23 * ((divSlotCap K (inp.j + 1) + 1) * (depthS k + 1)) := by
    intro i
    unfold rowQ
    rw [rowCost_eq]
    rcases Fin.exists_fin_two.mp ⟨astar inp st ext steps recut obs i, rfl⟩ with h0 | h1
    · rw [h0]; omega
    · rw [h1]; omega
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hpt i
  have hsumR : ((∑ i, rowQ inp st ext steps recut obs i : ℕ) : ℝ) ≤
      ((∑ i, (166 + 10 * ((recut 0 (lstar inp ext steps recut obs 0 i)).length +
        (recut 1 (lstar inp ext steps recut obs 1 i)).length) +
      10 * ((recut 0 (matchOf (steps 0) i)).length + (recut 1 (matchOf (steps 1) i)).length) +
      23 * ((divSlotCap K (inp.j + 1) + 1) * (depthS k + 1))) : ℕ) : ℝ) := by
    exact_mod_cast hsum
  have e : ((∑ i, (166 + 10 * ((recut 0 (lstar inp ext steps recut obs 0 i)).length +
        (recut 1 (lstar inp ext steps recut obs 1 i)).length) +
      10 * ((recut 0 (matchOf (steps 0) i)).length + (recut 1 (matchOf (steps 1) i)).length) +
      23 * ((divSlotCap K (inp.j + 1) + 1) * (depthS k + 1))) : ℕ) : ℝ) =
      166 * k + 10 * (((∑ i, (recut 0 (lstar inp ext steps recut obs 0 i)).length : ℕ) : ℝ) +
        ((∑ i, (recut 1 (lstar inp ext steps recut obs 1 i)).length : ℕ) : ℝ)) +
      10 * (((∑ i, (recut 0 (matchOf (steps 0) i)).length : ℕ) : ℝ) +
        ((∑ i, (recut 1 (matchOf (steps 1) i)).length : ℕ) : ℝ)) +
      23 * ((k : ℝ) * ((divSlotCap K (inp.j + 1) + 1 : ℕ) : ℝ) * ((depthS k + 1 : ℕ) : ℝ)) := by
    push_cast
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    ring
  have := hriv 0; have := hriv 1; have := hmat 0; have := hmat 1
  linarith

end Main

/-! ## Part 10: The probe and its guarantee

The probe reads both layouts, runs the clip tests, the rows' witnesses and the guard stages, and
checks every candidate discrepancy (`runF5RecutProbe`). A row's demand is the largest of its
open excess and the guard excesses that a guard stage witnessed in this row (`DtrOf`), and its
witness is the one of the largest (`witOf`).

When no candidate is a discrepancy, the result is valid (`RecutProbeRes.Valid`). Besides the
fit, the witnesses and the shortfall bounds, a failed restoration now has a significant demand
(`no_sig_keepFails`): if the bank bound of the kept outcome holds and every row values its held
chart positively, then some row's demand and compression error exceed `N^{-100}` times the
effective value. Indeed, if they did not, the shortfall bound would give the open checks of the
restoration, the guard stage would give its guard checks (`guard_sig`), and the child's records
give the rest, so the restoration would have kept the outcome. -/

section Final

variable {n K k : ℕ}

/-- All candidate discrepancies: those of the clip tests, of the rows' witnesses and of the guard
stages. -/
def allCands (cl : Fin 2 → Fin k → List (CakeSlot × Fin k × Fin k))
    (rw : Fin k → Option (SignedRecutWit k) × List (CakeSlot × Fin k × Fin k))
    (g0 g1 : Option (Fin k × SignedRecutWit k) × List (CakeSlot × Fin k × Fin k)) :
    List (CakeSlot × Fin k × Fin k) :=
  ((List.finRange 2).flatMap fun a => (List.finRange k).flatMap (cl a)) ++
    ((List.finRange k).flatMap fun i => (rw i).2) ++ (g0.2 ++ g1.2)

/-- The results of the two guard stages, by layout. -/
def pick2 {α : Type*} (x y : α) : Fin 2 → α := fun a => if a = 0 then x else y

/-- The guard demand of row `i` from the guard stage of layout `a`. -/
noncomputable def gVal (inp : EnclosedLevelInput n K k) (st : DensePrelimState n K k)
    (ext : DenseAuditExtData n K k) (steps : Fin 2 → List (ChildStep n K k))
    (recut : Fin 2 → Fin k → List CakeSlot) (obs : Fin 2 → RestoreObs n k)
    (g : Option (Fin k × SignedRecutWit k) × List (CakeSlot × Fin k × Fin k)) (a : Fin 2)
    (i : Fin k) : ℝ :=
  match g.1, (steps a).getLast? with
  | some p, some t => if p.1 = i then max 0 (gExc inp st ext a t (recut a) (obs a) i) else 0
  | _, _ => 0

/-- The demand of row `i`: its open excess or a guard excess, whichever is larger. -/
noncomputable def DtrOf (inp : EnclosedLevelInput n K k) (st : DensePrelimState n K k)
    (ext : DenseAuditExtData n K k) (steps : Fin 2 → List (ChildStep n K k))
    (recut : Fin 2 → Fin k → List CakeSlot) (obs : Fin 2 → RestoreObs n k)
    (gs : Fin 2 → Option (Fin k × SignedRecutWit k) × List (CakeSlot × Fin k × Fin k))
    (i : Fin k) : ℝ :=
  max (Dof inp st ext steps recut obs i)
    (max (gVal inp st ext steps recut obs (gs 0) 0 i) (gVal inp st ext steps recut obs (gs 1) 1 i))

open Classical in
/-- The witness of row `i`: that of the largest of its demands. -/
noncomputable def witOf (inp : EnclosedLevelInput n K k) (st : DensePrelimState n K k)
    (ext : DenseAuditExtData n K k) (steps : Fin 2 → List (ChildStep n K k))
    (recut : Fin 2 → Fin k → List CakeSlot) (obs : Fin 2 → RestoreObs n k)
    (rw : Fin k → Option (SignedRecutWit k) × List (CakeSlot × Fin k × Fin k))
    (gs : Fin 2 → Option (Fin k × SignedRecutWit k) × List (CakeSlot × Fin k × Fin k))
    (i : Fin k) : Option (SignedRecutWit k) :=
  if max (gVal inp st ext steps recut obs (gs 0) 0 i) (gVal inp st ext steps recut obs (gs 1) 1 i) ≤
      Dof inp st ext steps recut obs i then (rw i).1
  else if gVal inp st ext steps recut obs (gs 1) 1 i ≤ gVal inp st ext steps recut obs (gs 0) 0 i
    then (gs 0).1.map Prod.snd else (gs 1).1.map Prod.snd

/-- **The probe of Section F.5 on recut grants** (Lemma F.1 with Lemma A.4). -/
noncomputable def runF5RecutProbe (inp : EnclosedLevelInput n K k) (st : DensePrelimState n K k)
    (ext : DenseAuditExtData n K k) (spareHost : Fin 2 → CakeSlot)
    (steps : Fin 2 → List (ChildStep n K k)) (recut : Fin 2 → Fin k → List CakeSlot) :
    RWTree n (EnclosedLevelOutcome k ⊕ RecutProbeRes k) :=
  (runFin 2 fun a => readRestore inp ((heldOf (steps a)).map TK.WeightedSlot.slot) none
      (recut a)).bind fun obs =>
    (TK.evalSlotListOnFinset [inp.W_slot] (readerSet inp)).bind fun fW =>
      (runFin 2 fun a => runFin k fun i => clipStep inp st ext spareHost steps a i).bind fun cl =>
        (runFin k fun i => rowStep inp st ext spareHost steps recut obs fW i).bind fun rw =>
          (guardStage inp st ext spareHost steps recut obs fW 0).bind fun g0 =>
            (guardStage inp st ext spareHost steps recut obs fW 1).bind fun g1 =>
              (firstDisc inp (allCands cl rw g0 g1)).map fun r =>
                match r with
                | some out => .inl out
                | none => .inr ⟨fun i => DtrOf inp st ext steps recut obs (pick2 g0 g1) i,
                    fun i => witOf inp st ext steps recut obs rw (pick2 g0 g1) i⟩

variable {C_w : ℝ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k}
  {j₀ : ℕ} {st : DensePrelimState n K k} {ext : DenseAuditExtData n K k}
  {β : Type*} [DecidableEq β] {blk : Fin k → β} {spareHost : Fin 2 → CakeSlot}
  {steps : Fin 2 → List (ChildStep n K k)} {recut : Fin 2 → Fin k → List CakeSlot}

/-- **The guarantee of the probe's result.** -/
structure RecutProbeRes.Valid (V : Fin n → CakeValuation) (inp : EnclosedLevelInput n K k)
    (st : DensePrelimState n K k) (ext : DenseAuditExtData n K k)
    (spareHost : Fin 2 → CakeSlot) (steps : Fin 2 → List (ChildStep n K k))
    (recut : Fin 2 → Fin k → List CakeSlot) (res : RecutProbeRes k) : Prop where
  D_nonneg : ∀ i, 0 ≤ res.D_tr i
  D_fit : ∀ i, KtaxF k * res.D_tr i ≤ Fm k * inp.mval V i inp.W_slot.toSet / (200 * k)
  wit_spec : ∀ i, 0 < res.D_tr i → ∃ w, res.wit i = some w ∧ w.r_other = rch st w.lay i ∧
    inp.reader w.r_other ≠ inp.reader i ∧
    w.X.toSet ⊆ (st.layout w.lay).child.W_slot.toSet ∧ w.Y.toSet ⊆ (spareHost w.lay).toSet ∧
    Disjoint w.X.toSet w.Y.toSet ∧
    inp.mval V w.r_other w.X.toSet = inp.mval V w.r_other w.Y.toSet ∧
    res.D_tr i ≤ C_probe k * |inp.mval V i w.X.toSet - inp.mval V i w.Y.toSet|
  short_bound : ∀ a t, (steps a).getLast? = some t → ∀ i,
    inp.G.rowShortfall (effScoreOf V inp (intactGrants st a (recut a)) (lastHeld t))
        (lastMatch t) i ≤
      (lastTol K k inp.j t + xiTol k) * TK.wslotEffVal (V (inp.reader i)) (lastHeld t) +
        st.bErr i + res.D_tr i
  unclipped : ∀ a t, (steps a).getLast? = some t → ∀ i,
    listVal (V (inp.reader i)) (ext.debits a i (lastMatch t i)) <
      4 * inp.mval V i (st.layout a).child.W_slot.toSet
  no_sig_keepFails : ∀ a t, (steps a).getLast? = some t → BankOK V inp st a t →
    (∀ i, 0 < TK.wslotEffVal (V (inp.reader i)) (lastHeld t)) →
    (∀ i, st.bErr i + res.D_tr i ≤ ypow k 100 * TK.wslotEffVal (V (inp.reader i)) (lastHeld t)) →
    False

/-- What the probe returns: a verified outcome, or a valid result. -/
def ProbePost (C_w : ℝ) (V : Fin n → CakeValuation) (inp : EnclosedLevelInput n K k)
    {β : Type*} [DecidableEq β] (blk : Fin k → β) (st : DensePrelimState n K k)
    (ext : DenseAuditExtData n K k) (spareHost : Fin 2 → CakeSlot)
    (steps : Fin 2 → List (ChildStep n K k)) (recut : Fin 2 → Fin k → List CakeSlot) :
    EnclosedLevelOutcome k ⊕ RecutProbeRes k → Prop
  | .inl out => AuditPost C_w V inp blk out
  | .inr res => res.Valid V inp st ext spareHost steps recut

lemma gVal_nonneg (obs : Fin 2 → RestoreObs n k)
    (g : Option (Fin k × SignedRecutWit k) × List (CakeSlot × Fin k × Fin k)) (a : Fin 2)
    (i : Fin k) : 0 ≤ gVal inp st ext steps recut obs g a i := by
  unfold gVal
  split
  · split_ifs
    · exact le_max_left _ _
    · exact le_rfl
  · exact le_rfl

lemma gVal_ge {obs : Fin 2 → RestoreObs n k}
    {g : Option (Fin k × SignedRecutWit k) × List (CakeSlot × Fin k × Fin k)} {a : Fin 2}
    {t : ChildStep n K k} (ht : (steps a).getLast? = some t) {i : Fin k} {w : SignedRecutWit k}
    (hg : g.1 = some (i, w)) :
    gExc inp st ext a t (recut a) (obs a) i ≤ gVal inp st ext steps recut obs g a i := by
  unfold gVal
  rw [hg, ht]
  simp only [ite_true]
  exact le_max_right _ _

lemma gVal_pos {obs : Fin 2 → RestoreObs n k}
    {g : Option (Fin k × SignedRecutWit k) × List (CakeSlot × Fin k × Fin k)} {a : Fin 2}
    {i : Fin k} (h : 0 < gVal inp st ext steps recut obs g a i) :
    ∃ t w, (steps a).getLast? = some t ∧ g.1 = some (i, w) ∧
      gVal inp st ext steps recut obs g a i = gExc inp st ext a t (recut a) (obs a) i := by
  revert h
  unfold gVal
  rcases hg : g.1 with _ | ⟨i₀, w⟩ <;> rcases ht : (steps a).getLast? with _ | t
  · intro h; exact absurd h (lt_irrefl 0)
  · intro h; exact absurd h (lt_irrefl 0)
  · intro h; exact absurd h (lt_irrefl 0)
  · dsimp only
    split_ifs with hi
    · intro h
      subst hi
      refine ⟨t, w, rfl, rfl, ?_⟩
      rcases lt_max_iff.mp h with h' | h'
      · exact absurd h' (lt_irrefl 0)
      · exact max_eq_right h'.le
    · intro h; exact absurd h (lt_irrefl 0)

/-- The obs-level call score is the exact score on the call's graph. -/
lemma obsS_eq (hext : DenseAuditExtValid j₀ V inp st ext) (a : Fin 2)
    {E : List (TK.WeightedSlot (Fin k))} {cg : Fin k → List CakeSlot} {o : RestoreObs n k}
    (ho : RestoreObs.OK V inp (E.map TK.WeightedSlot.slot) none cg o)
    (hpw : ∀ x, (intactGrants st a cg x).Pairwise fun S T => Disjoint S.toSet T.toSet)
    {i x : Fin k} (hix : (i, x) ∈ inp.G.edges) :
    obsS inp ext a cg o i x = inp.score V (intactGrants st a cg) i x :=
  obsSC_eq ho (fg := intactGrants st a cg) (old := (st.layout a).placed) (fun _ => rfl) hpw
    (fun i l hil => hext.placedVal_eq a i l hil) hix

/-- The guard margin beats the lead coefficient by half the continuation error. -/
lemma guardC_sub_lead (hinp : inp.Valid j₀ V) (hdense : inp.j ≤ GlobalComplexity.levelsH K) :
    eps_g_tol TK.T_trial k / 2 ≤ guardC K k inp.j - leadCoef K k inp.j := by
  have hlev := childLevel hinp hdense
  unfold guardC leadCoef
  linarith [hlev.u_le_a]

/-- **A failed guard makes a significant demand.** If the call's lead of some row against its
best pruned title falls short of `leadCoef` times the held chart, then some row's compression error
and demand exceed `N^{-100}` times its effective value. -/
theorem guard_sig (h : ProbeHyp C_w j₀ V inp st ext blk spareHost steps recut)
    {obs : Fin 2 → RestoreObs n k}
    (hobs : ∀ a, RestoreObs.OK V inp ((heldOf (steps a)).map TK.WeightedSlot.slot) none (recut a)
      (obs a))
    {fW : Fin n → ℝ}
    {gs : Fin 2 → Option (Fin k × SignedRecutWit k) × List (CakeSlot × Fin k × Fin k)}
    (hgs : ∀ a, GuardPost V inp st ext spareHost steps recut obs fW a (gs a)) (a : Fin 2)
    {t : ChildStep n K k} (ht : (steps a).getLast? = some t) {i : Fin k}
    (hpr : (prunedN inp.G (lastGraph t) i).Nonempty)
    (hfail : leadObs inp ext a t (recut a) (obs a) i -
        obsS inp ext a (recut a) (obs a) i
          (argmaxP inp.G (lastGraph t) (obsS inp ext a (recut a) (obs a) i) i) <
      leadCoef K k inp.j * obsSE inp (lastHeld t) (obs a) i) :
    ∃ i₀, ypow k 100 * TK.wslotEffVal (V (inp.reader i₀)) (lastHeld t) <
      st.bErr i₀ + DtrOf inp st ext steps recut obs gs i₀ := by
  classical
  have hk := h.hk
  have hinp := h.inp_valid
  obtain ⟨hH, -⟩ := lastHeld_facts hinp h.dense h.st_valid a (h.record a) ht
  have ho := hobs a
  rw [heldOf_eq ht] at ho
  have hev : ∀ i, obsEV inp (lastHeld t) (obs a) i = TK.wslotEffVal (V (inp.reader i)) (lastHeld t) :=
    fun i => obsEV_eq ho i
  have hsv : ∀ i, obsSE inp (lastHeld t) (obs a) i = heldSum (V (inp.reader i)) (lastHeld t) :=
    fun i => obsSE_heldSum ho i
  -- the guard excess of row `i` is significant
  have hsig : ypow k 100 * obsEV inp (lastHeld t) (obs a) i <
      st.bErr i + gExc inp st ext a t (recut a) (obs a) i := by
    have hgx : gExc inp st ext a t (recut a) (obs a) i =
        (guardC K k inp.j - xiTol k) * obsSE inp (lastHeld t) (obs a) i - st.bErr i -
          (leadObs inp ext a t (recut a) (obs a) i -
            obsS inp ext a (recut a) (obs a) i
              (argmaxP inp.G (lastGraph t) (obsS inp ext a (recut a) (obs a) i) i)) := by
      unfold gExc; simp only [hpr, ↓reduceIte]
    rw [hgx, hev]
    have hgl := guardC_sub_lead hinp h.dense
    have hsl := slack_le hk
    have heps : 0 ≤ eps_g_tol TK.T_trial k := (childLevel hinp h.dense).eps_nonneg
    have hle := hH.effVal_le_sum (V (inp.reader i))
    have hev0 : 0 ≤ TK.wslotEffVal (V (inp.reader i)) (lastHeld t) := by
      unfold TK.wslotEffVal
      exact List.sum_nonneg fun y hy => by
        obtain ⟨e, he, rfl⟩ := List.mem_map.mp hy
        exact mul_nonneg (hH.res_nonneg hk he) ((V _).val_nonneg _)
    rw [hsv] at hfail ⊢
    have hy0 := (ypow_pos hk 100).le
    have h1 : ypow k 100 * TK.wslotEffVal (V (inp.reader i)) (lastHeld t) ≤
        ypow k 100 * heldSum (V (inp.reader i)) (lastHeld t) := mul_le_mul_of_nonneg_left hle hy0
    have hS0 : 0 ≤ heldSum (V (inp.reader i)) (lastHeld t) := le_trans hev0 hle
    have h2 : ypow k 100 * heldSum (V (inp.reader i)) (lastHeld t) ≤
        (guardC K k inp.j - xiTol k - leadCoef K k inp.j) * heldSum (V (inp.reader i)) (lastHeld t) :=
      mul_le_mul_of_nonneg_right (by linarith) hS0
    nlinarith
  -- the first significant row
  have hfind : (List.finRange k).find? (fun i =>
      decide ((prunedN inp.G (lastGraph t) i).Nonempty ∧
        ypow k 100 * obsEV inp (lastHeld t) (obs a) i < st.bErr i +
          gExc inp st ext a t (recut a) (obs a) i)) ≠ none := by
    intro hnone
    have := List.find?_eq_none.mp hnone i (List.mem_finRange i)
    simp only [decide_eq_true_eq] at this
    exact this ⟨hpr, hsig⟩
  obtain ⟨i₀, hi₀⟩ := Option.ne_none_iff_exists'.mp hfind
  have hp₀ := List.find?_some hi₀
  simp only [decide_eq_true_eq] at hp₀
  have hg : gRow inp st ext a t (recut a) (obs a) = some i₀ := hi₀
  obtain ⟨w, hw, -⟩ := (hgs a).2.2 t i₀ ht hg
  have hge := gVal_ge (inp := inp) (st := st) (ext := ext) (recut := recut) (obs := obs)
    (g := gs a) ht hw
  refine ⟨i₀, ?_⟩
  rw [← hev]
  have : gVal inp st ext steps recut obs (gs a) a i₀ ≤ DtrOf inp st ext steps recut obs gs i₀ := by
    unfold DtrOf
    refine le_trans ?_ (le_max_right _ _)
    rcases Fin.exists_fin_two.mp ⟨a, rfl⟩ with rfl | rfl
    · exact le_max_left _ _
    · exact le_max_right _ _
  linarith [hp₀.2]

end Final

/-! ### A failed restoration has a significant demand -/

section NoSig

variable {n K k : ℕ} {C_w : ℝ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k}
  {j₀ : ℕ} {st : DensePrelimState n K k} {ext : DenseAuditExtData n K k}
  {β : Type*} [DecidableEq β] {blk : Fin k → β} {spareHost : Fin 2 → CakeSlot}
  {steps : Fin 2 → List (ChildStep n K k)} {recut : Fin 2 → Fin k → List CakeSlot}

/-- **The checks of the restoration hold when every demand is small.** If every row's shortfall
on the intact grants is at most the child's tolerance and the slack `ξ + N^{-100}` times the
effective value of the held chart, and every row's guard excess is below the threshold of the
guard stage, then the kept outcome meets `KeepOK`. -/
theorem keepOK_of_small (h : ProbeHyp C_w j₀ V inp st ext blk spareHost steps recut)
    {obs : Fin 2 → RestoreObs n k}
    (hobs : ∀ a, RestoreObs.OK V inp ((heldOf (steps a)).map TK.WeightedSlot.slot) none (recut a)
      (obs a))
    (a : Fin 2) {t : ChildStep n K k} (ht : (steps a).getLast? = some t)
    (hpos : ∀ i, 0 < TK.wslotEffVal (V (inp.reader i)) (lastHeld t))
    (hopen : ∀ i l, (i, l) ∈ inp.G.edges →
      effScoreOf V inp (intactGrants st a (recut a)) (lastHeld t) i l -
          effScoreOf V inp (intactGrants st a (recut a)) (lastHeld t) i (lastMatch t i) ≤
        (lastTol K k inp.j t + xiTol k + ypow k 100) *
          TK.wslotEffVal (V (inp.reader i)) (lastHeld t))
    (hguard : ∀ i, (prunedN inp.G (lastGraph t) i).Nonempty →
      leadCoef K k inp.j * obsSE inp (lastHeld t) (obs a) i ≤
        leadObs inp ext a t (recut a) (obs a) i -
          obsS inp ext a (recut a) (obs a) i
            (argmaxP inp.G (lastGraph t) (obsS inp ext a (recut a) (obs a) i) i))
    {p : Proposal k} (hp : keptProp t = some p) :
    KeepOK V inp (steps a).length (intactGrants st a (recut a)) p := by
  classical
  have hk := h.hk
  have hinp := h.inp_valid
  have hlev := childLevel hinp h.dense
  obtain ⟨hH, hM⟩ := lastHeld_facts hinp h.dense h.st_valid a (h.record a) ht
  obtain ⟨hLG, hML⟩ := lastGraph_facts h.st_valid a (h.record a) ht
  obtain ⟨hpw, -, -⟩ := recut_transfer_facts h.st_valid (h.record a) (h.recut_ok a)
  have ho := hobs a
  rw [heldOf_eq ht] at ho
  have hF := lastFacts (h.record a) ht
  have hGc : (st.layout a).child.G = inp.G := (h.st_valid.child_frame a).2.2.2
  have hsl := slack_le hk
  have heps := hlev.eps_nonneg
  have hev0 : ∀ i, 0 ≤ TK.wslotEffVal (V (inp.reader i)) (lastHeld t) := fun i => (hpos i).le
  have hadd := u_child_add_le hinp h.dense
  set fg := intactGrants st a (recut a) with hfg
  -- the lead of a guard, in exact values
  have hlead : ∀ i b, (i, b) ∈ inp.G.edges → (i, b) ∉ (lastGraph t).edges →
      leadCoef K k inp.j * heldSum (V (inp.reader i)) (lastHeld t) ≤
        (if contFlag t then inp.score V fg i (lastMatch t i)
          else inp.score V fg i (argmaxN (lastGraph t) (obsS inp ext a (recut a) (obs a) i) i)) -
          inp.score V fg i b := by
    intro i b hb hbD
    have hpr : (prunedN inp.G (lastGraph t) i).Nonempty :=
      ⟨b, Finset.mem_filter.mpr ⟨BipOpenGraph.mem_neighbors.mpr hb, hbD⟩⟩
    have hg := hguard i hpr
    obtain ⟨hbsG, -, hbsmax⟩ := argmaxP_spec (obsS inp ext a (recut a) (obs a) i) hpr
    have hbmax := hbsmax b hb hbD
    rw [obsS_eq h.ext_valid a ho hpw hb, obsS_eq h.ext_valid a ho hpw hbsG] at hbmax
    rw [obsSE_heldSum ho, obsS_eq h.ext_valid a ho hpw hbsG] at hg
    unfold leadObs at hg
    have hneL : ((lastGraph t).neighbors i).Nonempty :=
      ⟨lastMatch t i, BipOpenGraph.mem_neighbors.mpr (hML i)⟩
    split_ifs at hg ⊢ with hc
    · rw [obsS_eq h.ext_valid a ho hpw (hM i)] at hg
      linarith
    · rw [obsS_eq h.ext_valid a ho hpw (hLG (argmaxN_spec _ hneL).1)] at hg
      linarith
  rcases hto : t.out with ⟨g, M⟩ | ⟨g, T, G', M', newA⟩ | ⟨acct, kind⟩ | ⟨D, i₁, i₂⟩
  · -- a completion keeps nothing
    unfold keptProp at hp; rw [hto] at hp; cases hp
  · -- a continuation
    unfold keptProp at hp; rw [hto] at hp; cases hp
    obtain ⟨h1, h2, h3⟩ := last_of_cont (K := K) hto inp.j
    have hG : lastGraph t = G' := by unfold lastGraph; rw [hto]
    have hcf : contFlag t = true := by unfold contFlag; rw [hto]
    have hs := hF.sem
    rw [hto] at hs
    obtain ⟨-, -, hsubT, hltT, hMT, -, -, -, -⟩ := hs
    have hG'sub : G'.edges ⊆ inp.G.edges := by
      have := hF.graph; rw [hGc] at this; exact hsubT.trans this
    have hrf : ∀ i l, TK.wslotRefundVal (V (inp.reader i)) (lastHeld t) l = 0 := by
      intro i l; rw [h1]; simp [TK.wslotRefundVal, plainSlot]
    have hevT : ∀ i, TK.wslotEffVal (V (inp.reader i)) (lastHeld t) = inp.mval V i T.toSet := by
      intro i; rw [h1, OracleDenseG3Restore.effVal_plain]; rfl
    have hsumT : ∀ i, heldSum (V (inp.reader i)) (lastHeld t) = inp.mval V i T.toSet := by
      intro i; rw [h1]; simp [heldSum, plainSlot, EnclosedLevelInput.mval]
    refine ⟨?_, fun i l hil => ?_, fun i b hb hbD => ?_, ?_⟩
    · have h1' := continued_numEdges_lt hto hF.sem
      have h2' : t.input.G.numEdges ≤ inp.G.numEdges := by
        have := hF.graph; rw [hGc] at this
        exact Finset.card_le_card this
      omega
    · have := hopen i l (hG'sub hil)
      unfold effScoreOf at this
      rw [hrf, hrf, h2, h3, hevT] at this
      have hT0 := mval_nonneg (V := V) (inp := inp) i T.toSet
      have : (xiTol k + ypow k 100) * inp.mval V i T.toSet ≤
          eps_g_tol TK.T_trial k / 2 * inp.mval V i T.toSet :=
        mul_le_mul_of_nonneg_right (by linarith) hT0
      show inp.score V fg i l - inp.score V fg i (M' i) ≤
        (u_cont_tol TK.T_trial K k (inp.j + 1) + eps_g_tol TK.T_trial k / 2) * inp.mval V i T.toSet
      nlinarith
    · have := hlead i b hb (by rw [hG]; exact hbD)
      simp only [hcf, ↓reduceIte] at this
      rw [h2, hsumT] at this
      exact this
    · -- the charge of the stop
      have hret : t.retGraph = G' := by unfold ChildStep.retGraph; rw [hto]
      rcases (h.record a).stopped with hlen | ⟨t', ht', hrea⟩
      · exact Or.inr (Or.inl hlen)
      · have htt : t' = t := by rw [ht] at ht'; exact (Option.some_inj.mp ht').symm
        subst htt
        rw [hret] at hrea
        rcases hrea with hnc | hne | hls | hcl
        · exact absurd (isContinued_iff.mpr ⟨g, T, G', M', newA, hto⟩) hnc
        · exact Or.inl hne
        · exact Or.inr (Or.inr (Or.inl hls))
        · exact Or.inr (Or.inr (Or.inr hcl))
  · -- an unspent account
    unfold keptProp at hp; rw [hto] at hp; cases hp
    obtain ⟨h1, h2, h3⟩ := last_of_div (K := K) hto inp.j
    have hG : lastGraph t = acct.G_div := by unfold lastGraph; rw [hto]
    have hcf : contFlag t = false := by unfold contFlag; rw [hto]
    have hs := hF.sem
    rw [hto] at hs
    obtain ⟨hV, -⟩ := hs
    have ha := a_tol_succ_eq hinp
    refine ⟨⟨fun i l hil => ?_, fun i b hb hbD => ?_⟩, ?_⟩
    · have := hopen i l (hLG (hG ▸ hil))
      unfold effScoreOf at this
      rw [h1, h2, h3] at this
      have hev := hev0 i
      rw [h1] at hev
      have haj : 0 ≤ a_tol TK.A_trial k inp.j / k := by
        have := a_tol_nonneg hk TK.A_trial inp.j; positivity
      have hk0 : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
      have hcoef : a_tol TK.A_trial k (inp.j + 1) / k + xiTol k + ypow k 100 ≤
          3 / 4 * (a_tol TK.A_trial k inp.j / k) := by
        rw [ha]
        have : a_tol TK.A_trial k inp.j / 8 / k = a_tol TK.A_trial k inp.j / k / 8 := by ring
        rw [this]
        linarith [hlev.u_nonneg]
      have := mul_le_mul_of_nonneg_right hcoef hev
      show (inp.score V fg i l + TK.wslotRefundVal (V (inp.reader i)) acct.E l) -
          (inp.score V fg i (acct.M_acct i) + TK.wslotRefundVal (V (inp.reader i)) acct.E
            (acct.M_acct i)) ≤ 3 / 4 * (a_tol TK.A_trial k inp.j / k) *
              TK.wslotEffVal (V (inp.reader i)) acct.E
      linarith
    · have hneL : ((lastGraph t).neighbors i).Nonempty :=
        ⟨lastMatch t i, BipOpenGraph.mem_neighbors.mpr (hML i)⟩
      have hw := (argmaxN_spec (obsS inp ext a (recut a) (obs a) i) hneL).1
      refine ⟨argmaxN (lastGraph t) (obsS inp ext a (recut a) (obs a) i) i, by rw [← hG]; exact hw, ?_⟩
      have := hlead i b hb (by rw [hG]; exact hbD)
      rw [hcf] at this
      simp only [Bool.false_eq_true, ↓reduceIte] at this
      rw [heldSum_eq_wslotSet hH, h1] at this
      exact this
    · have hpos' : ∀ i, 0 < TK.wslotEffVal (V (inp.reader i)) acct.E := fun i => h1 ▸ hpos i
      exact chooseKind_of_child_pos h.st_valid a (h.record a) ht hto hpos'
  · -- a tiny tail
    unfold keptProp at hp; rw [hto] at hp; cases hp
    obtain ⟨h1, h2, h3⟩ := last_of_disc (K := K) hto inp.j
    have hG : lastGraph t = t.input.G := by unfold lastGraph; rw [hto]
    have hcf : contFlag t = false := by unfold contFlag; rw [hto]
    have hcar := tail_carved hinp (h.record a) ht hto
    refine ⟨⟨fun i l hil => ?_, fun i b hb hbD => ?_⟩, ?_⟩
    · have := hopen i l (hLG (hG ▸ hil))
      unfold effScoreOf at this
      rw [h1, h2, h3] at this
      have hev := hev0 i
      rw [h1] at hev
      have hcoef : u_cont_tol TK.T_trial K k (inp.j + 1) + xiTol k + ypow k 100 ≤
          3 / 4 * (a_tol TK.A_trial k inp.j / k) := by linarith
      have := mul_le_mul_of_nonneg_right hcoef hev
      show (inp.score V fg i l + TK.wslotRefundVal (V (inp.reader i)) (carveE t.input.W_slot D) l) -
          (inp.score V fg i (t.input.M₀ i) + TK.wslotRefundVal (V (inp.reader i))
            (carveE t.input.W_slot D) (t.input.M₀ i)) ≤ 3 / 4 * (a_tol TK.A_trial k inp.j / k) *
              TK.wslotEffVal (V (inp.reader i)) (carveE t.input.W_slot D)
      linarith
    · have hneL : ((lastGraph t).neighbors i).Nonempty :=
        ⟨lastMatch t i, BipOpenGraph.mem_neighbors.mpr (hML i)⟩
      have hw := (argmaxN_spec (obsS inp ext a (recut a) (obs a) i) hneL).1
      refine ⟨argmaxN (lastGraph t) (obsS inp ext a (recut a) (obs a) i) i, by rw [← hG]; exact hw, ?_⟩
      have := hlead i b hb (by rw [hG]; exact hbD)
      rw [hcf] at this
      simp only [Bool.false_eq_true, ↓reduceIte] at this
      rw [heldSum_eq_wslotSet hH, h1] at this
      exact this
    · exact chooseKind_carve_isSome h.st_valid a (h.record a) ht hto hcar t.input.G

end NoSig

/-! ### The guarantee of the probe -/

section MainSpec

variable {n K k : ℕ} {C_w : ℝ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k}
  {j₀ : ℕ} {st : DensePrelimState n K k} {ext : DenseAuditExtData n K k}
  {β : Type*} [DecidableEq β] {blk : Fin k → β} {spareHost : Fin 2 → CakeSlot}
  {steps : Fin 2 → List (ChildStep n K k)} {recut : Fin 2 → Fin k → List CakeSlot}

lemma keptProp_held {t : ChildStep n K k} {p : Proposal k} (hp : keptProp t = some p) :
    p.held = lastHeld t := by
  unfold keptProp at hp
  unfold lastHeld
  rcases hto : t.out with ⟨g, M⟩ | ⟨g, T, G', M', newA⟩ | ⟨acct, kind⟩ | ⟨D, i₁, i₂⟩ <;>
    rw [hto] at hp <;> cases hp <;> rfl

lemma keptProp_isSome {t : ChildStep n K k} (h : lastHeld t ≠ []) : ∃ p, keptProp t = some p := by
  unfold keptProp
  unfold lastHeld at h
  rcases hto : t.out with ⟨g, M⟩ | ⟨g, T, G', M', newA⟩ | ⟨acct, kind⟩ | ⟨D, i₁, i₂⟩
  · rw [hto] at h; exact absurd rfl h
  all_goals exact ⟨_, rfl⟩

/-- The extras of a witness: the two readers differ, and the pieces are disjoint. -/
lemma wit_extra (h : ProbeHyp C_w j₀ V inp st ext blk spareHost steps recut) {w : SignedRecutWit k}
    {i : Fin k} {D : ℝ} (hD : 0 < D)
    (hX : w.X.toSet ⊆ (st.layout w.lay).child.W_slot.toSet) (hY : w.Y.toSet ⊆ (spareHost w.lay).toSet)
    (heq : inp.mval V w.r_other w.X.toSet = inp.mval V w.r_other w.Y.toSet)
    (hcov : D ≤ C_probe k * |inp.mval V i w.X.toSet - inp.mval V i w.Y.toSet|) :
    inp.reader w.r_other ≠ inp.reader i ∧ Disjoint w.X.toSet w.Y.toSet := by
  refine ⟨fun hreq => ?_, Set.disjoint_of_subset hX hY (h.spare_disj w.lay)⟩
  unfold EnclosedLevelInput.mval at heq hcov
  rw [hreq] at heq
  rw [heq, sub_self, abs_zero, mul_zero] at hcov
  exact absurd hD (not_lt.mpr hcov)

/-- **The result is valid** once no candidate is a discrepancy. -/
theorem probe_valid (h : ProbeHyp C_w j₀ V inp st ext blk spareHost steps recut)
    {obs : Fin 2 → RestoreObs n k}
    (hobs : ∀ a, RestoreObs.OK V inp ((heldOf (steps a)).map TK.WeightedSlot.slot) none (recut a)
      (obs a))
    {fW : Fin n → ℝ} (hfW : ∀ i, fW (inp.reader i) = inp.mval V i inp.W_slot.toSet)
    {cl : Fin 2 → Fin k → List (CakeSlot × Fin k × Fin k)}
    (hcl : ∀ a i, (cl a i).length ≤ 2 ∧ (∀ t, (steps a).getLast? = some t →
      4 * inp.mval V i (st.layout a).child.W_slot.toSet ≤
        listVal (V (inp.reader i)) (ext.debits a i (lastMatch t i)) →
      ∃ c ∈ cl a i, DiscExact V inp c))
    {rw : Fin k → Option (SignedRecutWit k) × List (CakeSlot × Fin k × Fin k)}
    (hrw : ∀ i, RowPost V inp st ext spareHost steps recut obs fW i (rw i))
    {g0 g1 : Option (Fin k × SignedRecutWit k) × List (CakeSlot × Fin k × Fin k)}
    (hg0 : GuardPost V inp st ext spareHost steps recut obs fW 0 g0)
    (hg1 : GuardPost V inp st ext spareHost steps recut obs fW 1 g1)
    (hnone : ∀ c ∈ allCands cl rw g0 g1, ¬ DiscExact V inp c) :
    RecutProbeRes.Valid V inp st ext spareHost steps recut
      ⟨fun i => DtrOf inp st ext steps recut obs (pick2 g0 g1) i,
        fun i => witOf inp st ext steps recut obs rw (pick2 g0 g1) i⟩ := by
  classical
  have hk := h.hk
  have hinp := h.inp_valid
  set gs := pick2 g0 g1 with hgsdef
  have hgs : ∀ a, GuardPost V inp st ext spareHost steps recut obs fW a (gs a) := by
    intro a
    rcases Fin.exists_fin_two.mp ⟨a, rfl⟩ with rfl | rfl
    · simpa [hgsdef, pick2] using hg0
    · simpa [hgsdef, pick2] using hg1
  have hnone_cl : ∀ a i, ∀ c ∈ cl a i, ¬ DiscExact V inp c := fun a i c hc =>
    hnone c (List.mem_append_left _ (List.mem_append_left _ (List.mem_flatMap.mpr
      ⟨a, List.mem_finRange a, List.mem_flatMap.mpr ⟨i, List.mem_finRange i, hc⟩⟩)))
  have hnone_rw : ∀ i, ∀ c ∈ (rw i).2, ¬ DiscExact V inp c := fun i c hc =>
    hnone c (List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr
      ⟨i, List.mem_finRange i, hc⟩)))
  have hnone_g : ∀ a, ∀ c ∈ (gs a).2, ¬ DiscExact V inp c := by
    intro a c hc
    rcases Fin.exists_fin_two.mp ⟨a, rfl⟩ with rfl | rfl
    · exact hnone c (List.mem_append_right _ (List.mem_append_left _ (by simpa [hgsdef, pick2] using hc)))
    · exact hnone c (List.mem_append_right _ (List.mem_append_right _ (by simpa [hgsdef, pick2] using hc)))
  have hunc : ∀ a t, (steps a).getLast? = some t → ∀ i,
      listVal (V (inp.reader i)) (ext.debits a i (lastMatch t i)) <
        4 * inp.mval V i (st.layout a).child.W_slot.toSet := by
    intro a t ht i
    by_contra hc
    obtain ⟨c, hc', hd⟩ := (hcl a i).2 t ht (le_of_not_gt hc)
    exact hnone_cl a i c hc' hd
  -- the open witnesses
  have hwitO : ∀ i, 0 < Dof inp st ext steps recut obs i → ∃ w : SignedRecutWit k,
      (rw i).1 = some w ∧ w.r_other = rch st w.lay i ∧
      w.X.toSet ⊆ (st.layout w.lay).child.W_slot.toSet ∧ w.Y.toSet ⊆ (spareHost w.lay).toSet ∧
      inp.mval V w.r_other w.X.toSet = inp.mval V w.r_other w.Y.toSet ∧
      Dof inp st ext steps recut obs i ≤
        C_probe k * |inp.mval V i w.X.toSet - inp.mval V i w.Y.toSet| ∧
      (Fm k * inp.mval V i inp.W_slot.toSet / (200 * k) <
          KtaxF k * Dof inp st ext steps recut obs i →
        (w.X, i, w.r_other) ∈ (rw i).2 ∧ (w.Y, i, w.r_other) ∈ (rw i).2) := by
    intro i hD
    obtain ⟨w, hw1, hr, hX, hY, heq, hcov, hcand⟩ := (hrw i).2.2 hD
    refine ⟨w, hw1, hr, hX, hY, heq, hcov (fun t ht => hunc w.lay t ht i), fun hfit => hcand ?_⟩
    rw [hfW]; exact hfit
  -- the guard witnesses
  have hwitG : ∀ a i, 0 < gVal inp st ext steps recut obs (gs a) a i → ∃ w : SignedRecutWit k,
      (gs a).1 = some (i, w) ∧ w.lay = a ∧ w.r_other = rch st a i ∧
      w.X.toSet ⊆ (st.layout a).child.W_slot.toSet ∧ w.Y.toSet ⊆ (spareHost a).toSet ∧
      inp.mval V w.r_other w.X.toSet = inp.mval V w.r_other w.Y.toSet ∧
      gVal inp st ext steps recut obs (gs a) a i ≤
        C_probe k * |inp.mval V i w.X.toSet - inp.mval V i w.Y.toSet| ∧
      (Fm k * inp.mval V i inp.W_slot.toSet / (200 * k) <
          KtaxF k * gVal inp st ext steps recut obs (gs a) a i →
        (w.X, i, w.r_other) ∈ (gs a).2 ∧ (w.Y, i, w.r_other) ∈ (gs a).2) := by
    intro a i hpos
    obtain ⟨t, w, ht, hgw, hval⟩ := gVal_pos hpos
    obtain ⟨t', ht', hgr⟩ := (hgs a).2.1 i w hgw
    rw [ht] at ht'; cases ht'
    obtain ⟨w', hw', hlay, hr, hX, hY, heq, hcov, hcand⟩ := (hgs a).2.2 t i ht hgr
    rw [hgw] at hw'
    simp only [Option.some.injEq, Prod.mk.injEq, true_and] at hw'
    subst hw'
    refine ⟨w, hgw, hlay, hr, hX, hY, heq, ?_, fun hfit => hcand ?_⟩
    · rw [hval]; exact hcov (hnone_g a)
    · rw [hfW, ← hval]; exact hfit
  have hDge : ∀ i, Dof inp st ext steps recut obs i ≤ DtrOf inp st ext steps recut obs gs i :=
    fun i => le_max_left _ _
  have hshort : ∀ a t, (steps a).getLast? = some t → ∀ i,
      inp.G.rowShortfall (effScoreOf V inp (intactGrants st a (recut a)) (lastHeld t))
          (lastMatch t) i ≤
        (lastTol K k inp.j t + xiTol k) * TK.wslotEffVal (V (inp.reader i)) (lastHeld t) +
          st.bErr i + DtrOf inp st ext steps recut obs gs i := by
    intro a t ht i
    have hexc := obsExc_le_Dof (inp := inp) (st := st) (ext := ext) (steps := steps)
      (recut := recut) obs a i
    obtain ⟨hH, hM⟩ := lastHeld_facts hinp h.dense h.st_valid a (h.record a) ht
    obtain ⟨hpw, -, -⟩ := recut_transfer_facts h.st_valid (h.record a) (h.recut_ok a)
    have ho := hobs a
    rw [heldOf_eq ht] at ho
    have hsh : inp.G.rowShortfall (obsEff inp ext a (heldOf (steps a)) (recut a) (obs a))
        (matchOf (steps a)) i =
        inp.G.rowShortfall (effScoreOf V inp (intactGrants st a (recut a)) (lastHeld t))
          (lastMatch t) i := by
      rw [heldOf_eq ht, matchOf_eq ht]
      exact rowShortfall_congr _ (fun l hil => obsEff_eq h.ext_valid a ho hpw hil) (hM i)
    have hev : obsEV inp (heldOf (steps a)) (obs a) i = TK.wslotEffVal (V (inp.reader i))
        (lastHeld t) := by
      rw [heldOf_eq ht]; exact obsEV_eq ho i
    unfold obsExc at hexc
    rw [hsh, hev, tolOf_eq ht] at hexc
    linarith [hDge i]
  have hthr0 : ∀ i, 0 ≤ Fm k * inp.mval V i inp.W_slot.toSet / (200 * k) := fun i => by
    have := Fm_pos hk; have := hinp.mval_pos i; positivity
  -- the fit of each demand
  have hfitO : ∀ i, KtaxF k * Dof inp st ext steps recut obs i ≤
      Fm k * inp.mval V i inp.W_slot.toSet / (200 * k) := by
    intro i
    by_contra hfit
    rw [not_le] at hfit
    have hDpos : 0 < Dof inp st ext steps recut obs i := by
      by_contra hle
      rw [not_lt] at hle
      have := mul_nonpos_of_nonneg_of_nonpos (KtaxF_pos hk).le hle
      linarith [hthr0 i]
    obtain ⟨w, -, -, hX, hY, heq, hcov, hcand⟩ := hwitO i hDpos
    obtain ⟨hcX, hcY⟩ := hcand hfit
    have hgap := fit_gap hk (hinp.mval_pos i) hfit hcov
    rcases pair_disc hinp (hX.trans (childSlot_sub h.st_valid w.lay))
      (hY.trans (h.spare_sub w.lay)) heq hgap with hd | hd
    · exact hnone_rw i _ hcX hd
    · exact hnone_rw i _ hcY hd
  have hfitG : ∀ a i, KtaxF k * gVal inp st ext steps recut obs (gs a) a i ≤
      Fm k * inp.mval V i inp.W_slot.toSet / (200 * k) := by
    intro a i
    rcases (gVal_nonneg (inp := inp) (st := st) (ext := ext) (steps := steps) (recut := recut)
      obs (gs a) a i).lt_or_eq with hpos | hz
    · by_contra hfit
      rw [not_le] at hfit
      obtain ⟨w, -, hlay, -, hX, hY, heq, hcov, hcand⟩ := hwitG a i hpos
      obtain ⟨hcX, hcY⟩ := hcand hfit
      have hgap := fit_gap hk (hinp.mval_pos i) hfit hcov
      rcases pair_disc hinp (hX.trans (childSlot_sub h.st_valid a))
        (hY.trans (h.spare_sub a)) heq hgap with hd | hd
      · exact hnone_g a _ hcX hd
      · exact hnone_g a _ hcY hd
    · rw [← hz, mul_zero]; exact hthr0 i
  refine ⟨fun i => le_trans (Dof_nonneg obs i) (hDge i), fun i => ?_, fun i hD => ?_,
    hshort, hunc, fun a t ht hbank hpos hsmall => ?_⟩
  · -- the fit
    show KtaxF k * DtrOf inp st ext steps recut obs gs i ≤ _
    unfold DtrOf
    have hK := (KtaxF_pos hk).le
    rw [mul_max_of_nonneg _ _ hK, mul_max_of_nonneg _ _ hK]
    exact max_le (hfitO i) (max_le (hfitG 0 i) (hfitG 1 i))
  · -- the witness
    show ∃ w, witOf inp st ext steps recut obs rw gs i = some w ∧ _
    have hD' : 0 < DtrOf inp st ext steps recut obs gs i := hD
    unfold witOf
    unfold DtrOf at hD'
    split_ifs with hle h10
    · rw [max_eq_left hle] at hD'
      obtain ⟨w, hw1, hr, hX, hY, heq, hcov, -⟩ := hwitO i hD'
      obtain ⟨hne, hdj⟩ := wit_extra h hD' hX hY heq hcov
      refine ⟨w, hw1, hr, hne, hX, hY, hdj, heq, ?_⟩
      show DtrOf inp st ext steps recut obs gs i ≤ _
      unfold DtrOf; rw [max_eq_left hle]; exact hcov
    · have hm : max (Dof inp st ext steps recut obs i)
          (max (gVal inp st ext steps recut obs (gs 0) 0 i) (gVal inp st ext steps recut obs (gs 1) 1 i)) =
          gVal inp st ext steps recut obs (gs 0) 0 i := by
        rw [max_eq_left h10, max_eq_right (le_of_lt (lt_of_not_ge (by rwa [max_eq_left h10] at hle)))]
      rw [hm] at hD'
      obtain ⟨w, hw1, hlay, hr, hX, hY, heq, hcov, -⟩ := hwitG 0 i hD'
      have hr' : w.r_other = rch st w.lay i := by rw [hlay]; exact hr
      have hX' : w.X.toSet ⊆ (st.layout w.lay).child.W_slot.toSet := by rw [hlay]; exact hX
      have hY' : w.Y.toSet ⊆ (spareHost w.lay).toSet := by rw [hlay]; exact hY
      obtain ⟨hne, hdj⟩ := wit_extra h hD' hX' hY' heq hcov
      refine ⟨w, by rw [hw1]; rfl, hr', hne, hX', hY', hdj, heq, ?_⟩
      show DtrOf inp st ext steps recut obs gs i ≤ _
      unfold DtrOf; rw [hm]; exact hcov
    · have h01 : gVal inp st ext steps recut obs (gs 0) 0 i ≤
          gVal inp st ext steps recut obs (gs 1) 1 i := le_of_lt (lt_of_not_ge h10)
      have hm : max (Dof inp st ext steps recut obs i)
          (max (gVal inp st ext steps recut obs (gs 0) 0 i) (gVal inp st ext steps recut obs (gs 1) 1 i)) =
          gVal inp st ext steps recut obs (gs 1) 1 i := by
        rw [max_eq_right h01, max_eq_right (le_of_lt (lt_of_not_ge (by rwa [max_eq_right h01] at hle)))]
      rw [hm] at hD'
      obtain ⟨w, hw1, hlay, hr, hX, hY, heq, hcov, -⟩ := hwitG 1 i hD'
      have hr' : w.r_other = rch st w.lay i := by rw [hlay]; exact hr
      have hX' : w.X.toSet ⊆ (st.layout w.lay).child.W_slot.toSet := by rw [hlay]; exact hX
      have hY' : w.Y.toSet ⊆ (spareHost w.lay).toSet := by rw [hlay]; exact hY
      obtain ⟨hne, hdj⟩ := wit_extra h hD' hX' hY' heq hcov
      refine ⟨w, by rw [hw1]; rfl, hr', hne, hX', hY', hdj, heq, ?_⟩
      show DtrOf inp st ext steps recut obs gs i ≤ _
      unfold DtrOf; rw [hm]; exact hcov
  · -- a failed restoration has a significant demand
    have hne : lastHeld t ≠ [] := by
      intro he
      have := hpos ⟨0, by omega⟩
      rw [he] at this
      simp [TK.wslotEffVal] at this
    obtain ⟨p, hp⟩ := keptProp_isSome hne
    have hopen : ∀ i l, (i, l) ∈ inp.G.edges →
        effScoreOf V inp (intactGrants st a (recut a)) (lastHeld t) i l -
            effScoreOf V inp (intactGrants st a (recut a)) (lastHeld t) i (lastMatch t i) ≤
          (lastTol K k inp.j t + xiTol k + ypow k 100) *
            TK.wslotEffVal (V (inp.reader i)) (lastHeld t) := by
      intro i l hil
      have h1 := BipOpenGraph.sub_le_rowShortfall
        (effScoreOf V inp (intactGrants st a (recut a)) (lastHeld t)) (lastMatch t) hil
      have h2 := hshort a t ht i
      have h3 := hsmall i
      show _ ≤ _
      linarith
    have hguard : ∀ i, (prunedN inp.G (lastGraph t) i).Nonempty →
        leadCoef K k inp.j * obsSE inp (lastHeld t) (obs a) i ≤
          leadObs inp ext a t (recut a) (obs a) i -
            obsS inp ext a (recut a) (obs a) i
              (argmaxP inp.G (lastGraph t) (obsS inp ext a (recut a) (obs a) i) i) := by
      intro i hpr
      by_contra hc
      obtain ⟨i₀, hi₀⟩ := guard_sig h hobs hgs a ht hpr (lt_of_not_ge hc)
      have := hsmall i₀
      exact absurd hi₀ (not_lt.mpr this)
    have hkeep := keepOK_of_small h hobs a ht hpos hopen hguard hp
    refine h.keep_fails a t p ht hp ⟨fun i => ?_, hkeep⟩
    rw [keptProp_held hp]
    exact hbank i

/-- Query constant of the probe: `(5/64) C_w_f5_probe` covers `4.672 · 10^9 A_{j-1}` queries. -/
noncomputable def C_w_f5_probe : ℝ := 60000000000

lemma C_w_f5_probe_pos : 0 < C_w_f5_probe := by unfold C_w_f5_probe; norm_num

/-- **The probe of Section F.5 on recut grants** (Lemma F.1 with Lemma A.4). For
`C_w ≥ C_w_f5_probe`, the probe asks at most `(5/64) levelWorkBudget C_w K j` queries, and returns
a verified discrepancy with `AuditPost`, or the rows' demands and witnesses with
`RecutProbeRes.Valid`. -/
theorem runF5RecutProbe_spec (hCw : C_w_f5_probe ≤ C_w)
    (h : ProbeHyp C_w j₀ V inp st ext blk spareHost steps recut) :
    SpecDep V (fun out q => (q : ℝ) ≤ (5 / 64 : ℝ) * levelWorkBudget C_w K inp.j ∧
        ProbePost C_w V inp blk st ext spareHost steps recut out)
      (runF5RecutProbe inp st ext spareHost steps recut) := by
  classical
  have hk := h.hk
  have hinp := h.inp_valid
  set A := GlobalComplexity.budgetA K (inp.j - 1) with hAdef
  have hA1 := one_le_A hinp
  have hkA := k_le_A hinp
  have hX := k_held_depth_le hinp.K_cutoff hk hinp.k_le (hinp.j₀_pos.trans hinp.j₀_le) h.dense
  set X := (k : ℝ) * ((divSlotCap K (inp.j + 1) + 1 : ℕ) : ℝ) * ((depthS k + 1 : ℕ) : ℝ) with hXdef
  have hDX : (divSlotCap K (inp.j + 1) : ℝ) * (23 * depthS k + 131) ≤ 131 * X := by
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have hD0 : (0 : ℝ) ≤ divSlotCap K (inp.j + 1) := by positivity
    have hs0 : (0 : ℝ) ≤ depthS k := by positivity
    have h1 : (divSlotCap K (inp.j + 1) : ℝ) * (23 * depthS k + 131) ≤
        131 * (((divSlotCap K (inp.j + 1) : ℝ) + 1) * ((depthS k : ℝ) + 1)) := by nlinarith
    have h2 : ((divSlotCap K (inp.j + 1) : ℝ) + 1) * ((depthS k : ℝ) + 1) ≤ X := by
      rw [hXdef]; push_cast
      have : (0 : ℝ) ≤ ((divSlotCap K (inp.j + 1) : ℝ) + 1) * ((depthS k : ℝ) + 1) := by positivity
      nlinarith
    linarith
  -- the budget
  have hbud : 4672000000 * A ≤ (5 / 64 : ℝ) * levelWorkBudget C_w K inp.j := by
    rw [levelWorkBudget_eq_budgetA]
    have h128 : (1 : ℝ) ≤ (128 : ℝ) ^ (inp.j - 1) := one_le_pow₀ (by norm_num)
    have hA0 : 0 ≤ A := le_trans zero_le_one hA1
    unfold C_w_f5_probe at hCw
    have : (60000000000 : ℝ) ≤ C_w * (128 : ℝ) ^ (inp.j - 1) := by nlinarith
    have := mul_le_mul_of_nonneg_right this hA0
    rw [← hAdef]
    nlinarith
  have hRA := spec_runFin (V := V) 2
    (fun a o => RestoreObs.OK V inp ((heldOf (steps a)).map TK.WeightedSlot.slot) none (recut a) o)
    (fun a => restoreReadSum inp ((heldOf (steps a)).map TK.WeightedSlot.slot).length (recut a))
    _ (fun a => readRestore_spec_sum V inp _ none (recut a))
  unfold runF5RecutProbe
  refine (SpecDep.of_spec hRA).bind fun obs m₁ ⟨hobs, hm₁⟩ => ?_
  have hm₁R : (m₁ : ℝ) ≤ 42008 * A := by
    have h1 : (m₁ : ℝ) ≤ ((∑ a : Fin 2, restoreReadSum inp
        ((heldOf (steps a)).map TK.WeightedSlot.slot).length (recut a) : ℕ) : ℝ) := by
      exact_mod_cast hm₁
    rw [Fin.sum_univ_two] at h1
    push_cast at h1
    have := h.restore_cost 0; have := h.restore_cost 1
    linarith
  refine (SpecDep.of_spec (readSlot_spec V inp inp.W_slot)).bind fun fW m₂ ⟨hfW, hm₂⟩ => ?_
  have hm₂R : (m₂ : ℝ) ≤ k := by exact_mod_cast hm₂
  have hCL := spec_runFin (V := V) 2
    (fun a (cla : Fin k → List (CakeSlot × Fin k × Fin k)) => ∀ i, (cla i).length ≤ 2 ∧
      (∀ t, (steps a).getLast? = some t →
        4 * inp.mval V i (st.layout a).child.W_slot.toSet ≤
          listVal (V (inp.reader i)) (ext.debits a i (lastMatch t i)) →
        ∃ c ∈ cla i, DiscExact V inp c))
    (fun _ => ∑ _i : Fin k, 91) _
    (fun a => spec_runFin k _ (fun _ => 91) _ (fun i => clipStep_spec h a i))
  refine (SpecDep.of_spec hCL).bind fun cl m₃ ⟨hcl, hm₃⟩ => ?_
  have hm₃R : (m₃ : ℝ) ≤ 182 * k := by
    have : m₃ ≤ 182 * k := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hm₃
      omega
    exact_mod_cast this
  have hRW := spec_runFin (V := V) k (fun i => RowPost V inp st ext spareHost steps recut obs fW i)
    (fun i => rowQ inp st ext steps recut obs i) _ (fun i => rowStep_spec h hobs fW i)
  refine (SpecDep.of_spec hRW).bind fun rw m₄ ⟨hrw, hm₄⟩ => ?_
  have hm₄R : (m₄ : ℝ) ≤ 166 * k + 844000 * A + 23 * X := by
    have h1 : (m₄ : ℝ) ≤ ((∑ i, rowQ inp st ext steps recut obs i : ℕ) : ℝ) := by
      exact_mod_cast hm₄
    have := h.rows_cost obs
    linarith
  refine (guardStage_spec h hobs fW 0).bind fun g0 m₅ ⟨hg0, hm₅⟩ => ?_
  refine (guardStage_spec h hobs fW 1).bind fun g1 m₆ ⟨hg1, hm₆⟩ => ?_
  have hlen : (allCands cl rw g0 g1).length ≤ 6 * k + 8 := by
    unfold allCands
    simp only [List.length_append]
    have h1 := length_flatMap_le (fun a => (List.finRange k).flatMap (cl a)) (k * 2)
      (fun a => by simpa using length_flatMap_le (cl a) 2 (fun i => (hcl a i).1) (List.finRange k))
      (List.finRange 2)
    have h2 := length_flatMap_le (fun i => (rw i).2) 2 (fun i => (hrw i).1) (List.finRange k)
    simp only [List.length_finRange] at h1 h2
    have := hg0.1; have := hg1.1
    omega
  refine (SpecDep.of_spec (firstDisc_spec C_w V inp (allCands cl rw g0 g1))).map
    fun r m₇ ⟨⟨hsome, hnone⟩, hm₇⟩ => ?_
  have hm₇R : (m₇ : ℝ) ≤ 24 * k + 32 := by
    have : m₇ ≤ 24 * k + 32 := by omega
    exact_mod_cast this
  refine ⟨?_, ?_⟩
  · push_cast
    nlinarith
  · rcases r with _ | out
    · exact probe_valid h hobs (fun i => hfW i) hcl hrw hg0 hg1 (hnone rfl)
    · obtain ⟨⟨D, i₁, i₂, rfl⟩, hsem⟩ := hsome _ rfl
      exact ⟨hsem, denseOutFrag2_discrepancy K inp.j inp.G inp.reader blk D i₁ i₂,
        fun acct kind h => by cases h⟩

end MainSpec

end LeanCubic.UpperBound.OracleDenseF5Probe
