import CakeCutting.WIP.DetLB.Adversary

/-!
# Single adversary steps: specifications

* `Good pr` — the parameter conditions.
* `choosePos_spec`, `chooseCoef_spec` — rules 1 and 2 can be followed (paper: Lemma
  `detlb:digit-choice`, first part).
* `groupStep_ev`, `groupStep_inv` — a member's prefix query either touches an existing grid point
  or performs one well-formed split (`TrOK`) with the ratio bound `4(A+η)`
  (paper: Lemma `detlb:smooth-realization`); inversions return a point with the requested value.
-/

namespace CakeCutting.DetLB

open CakeCutting.Model Finset Classical

namespace Par

variable (pr : Par) {n : ℕ}

/-- Conditions on the parameters. -/
structure Good : Prop where
  k1 : 1 ≤ pr.k
  hn : 10 * pr.k ≤ pr.n
  hQ : pr.Q = pr.k ^ 3
  hη0 : 0 < pr.η
  hηQ : pr.η * 4 ^ (pr.Q + 2) ≤ 1
  hD : pr.D = 2 * 2 ^ ((pr.Q + 2) ^ 2) + 1
  hB : 2 * pr.D < pr.B
  /-- paper eq. `detlb:lower-base` -/
  hBbig : 100 * (pr.n : ℝ) * (pr.Q + 1) * pr.D / pr.η < pr.B
  /-- used for the geometric tail (`2 n t < w/8`) -/
  hBtail : 16 * (pr.n : ℝ) * pr.D < (pr.B : ℝ) - 1

/-- Static well-formedness of a logged split. -/
def TrOK (τ : Tr) : Prop :=
  τ.before.WF ∧ τ.src < τ.before.N ∧ τ.before.lo τ.src < τ.y ∧ τ.y < τ.before.hi τ.src ∧
  0 < τ.s ∧ (1 - pr.η) * τ.s ≤ jlen τ ∧ jlen τ ≤ (1 + pr.η) * τ.s ∧
  pr.ValidPos τ.usedAt τ.grp τ.s τ.pos ∧
  (∀ p', p' < τ.pos → pr.GrpPos τ.grp p' → p' ∉ τ.usedAt → pr.η * τ.s ≤ pr.D * pr.unit p') ∧
  pr.GoodCoef τ.pset τ.pos τ.coef

/-- Apply a split. -/
noncomputable def splitSt (st : St n) (τ : Tr) : St n :=
  { st with grid := Function.update st.grid τ.grp (pr.after τ), log := st.log ++ [τ] }

/-- A split performed in state `st` on group `g`. -/
def SplitOK (st : St n) (g : ℕ) (A : ℝ) (τ : Tr) : Prop :=
  τ.grp = g ∧ τ.before = st.grid g ∧ τ.usedAt = used st ∧ τ.pset = PsetOf st.pub g ∧
  pr.TrOK τ ∧ (pr.after τ).RatioLe (4 * (A + pr.η))

variable {pr}

lemma Good.D1 (hg : pr.Good) : 1 ≤ pr.D := by rw [hg.hD]; omega

lemma Good.B2 (hg : pr.Good) : 2 ≤ pr.B := by have := hg.hB; have := hg.D1; omega

lemma Good.η5 (hg : pr.Good) : pr.η < 1 / 5 := by
  have h1 := hg.hηQ
  have : (16 : ℝ) ≤ 4 ^ (pr.Q + 2) := by
    calc (16 : ℝ) = 4 ^ 2 := by norm_num
      _ ≤ 4 ^ (pr.Q + 2) := pow_le_pow_right₀ (by norm_num) (by omega)
  nlinarith [hg.hη0]

lemma unit_pos (hg : pr.Good) (p : ℕ) : 0 < pr.unit p := by
  unfold unit; apply zpow_pos; have := hg.B2; positivity

lemma unit_eq (p : ℕ) : pr.unit p = 1 / (pr.B : ℝ) ^ p := by
  unfold unit; rw [zpow_neg, zpow_natCast, one_div]

/-! ### Rule 1: positions -/

lemma exists_validPos (hg : pr.Good) (used : Finset ℕ) (g : ℕ) {s : ℝ} (hs : 0 < s) :
    ∃ p, pr.ValidPos used g s p := by
  set m := (pr.Q + 2) ^ (pr.k - g)
  have hm : 1 ≤ m := Nat.one_le_pow _ _ (by omega)
  set N := used.sup id + ⌈(pr.D : ℝ) / (pr.η * s)⌉₊ + 1
  refine ⟨m * N, ⟨?_, dvd_mul_right _ _⟩, ?_, ?_⟩
  · have : 0 < m * N := Nat.mul_pos (by omega) (by omega)
    omega
  · intro hmem
    have h1 : m * N ≤ used.sup id := le_sup (f := id) hmem
    have : N ≤ m * N := Nat.le_mul_of_pos_left N hm
    omega
  · have hηs : 0 < pr.η * s := mul_pos hg.hη0 hs
    have hp : (N : ℝ) ≤ (m * N : ℕ) := by
      exact_mod_cast Nat.le_mul_of_pos_left N hm
    have hN : (pr.D : ℝ) / (pr.η * s) < N := by
      have := Nat.le_ceil ((pr.D : ℝ) / (pr.η * s))
      have : (⌈(pr.D : ℝ) / (pr.η * s)⌉₊ : ℝ) + 1 ≤ N := by
        simp only [N]; push_cast; linarith [(Nat.cast_nonneg (used.sup id) : (0:ℝ) ≤ _)]
      linarith
    have hpow : ((m * N : ℕ) : ℝ) < (pr.B : ℝ) ^ (m * N) := by
      have h2 : (2 : ℝ) ≤ pr.B := by exact_mod_cast hg.B2
      calc ((m * N : ℕ) : ℝ) < (2 : ℝ) ^ (m * N) := by
            exact_mod_cast Nat.lt_two_pow_self
        _ ≤ (pr.B : ℝ) ^ (m * N) := pow_le_pow_left₀ (by norm_num) h2 _
    have hB0 : (0 : ℝ) < pr.B := by exact_mod_cast (by have := hg.B2; omega : 0 < pr.B)
    rw [unit_eq, mul_one_div, div_lt_iff₀ (pow_pos hB0 _)]
    rw [div_lt_iff₀ hηs] at hN
    nlinarith

lemma choosePos_spec (hg : pr.Good) (used : Finset ℕ) (g : ℕ) {s : ℝ} (hs : 0 < s) :
    pr.ValidPos used g s (pr.choosePos used g s) ∧
    ∀ p', p' < pr.choosePos used g s → pr.GrpPos g p' → p' ∉ used →
      pr.η * s ≤ pr.D * pr.unit p' := by
  have hex := exists_validPos hg used g hs
  unfold choosePos
  rw [dite_eq_left hex]
  refine ⟨Nat.find_spec hex, fun p' hp' hgp hnu => ?_⟩
  have := Nat.find_min hex hp'
  unfold ValidPos at this
  push Not at this
  exact this hgp hnu

/-! ### Rule 2: coefficients -/

lemma Pred_card (P : Finset ℝ) : (pr.Pred P).card ≤ 2 ^ (P.card ^ 2) := by
  unfold Pred
  calc _ ≤ (P ×ˢ P).powerset.card := card_image_le
    _ = 2 ^ (P.card ^ 2) := by rw [card_powerset, card_product, sq]

lemma round_eq {w y : ℝ} (hw : 0 < w) {m : ℤ} (hm : |y - m * w| < w / 2) :
    ⌊y / w + 1 / 2⌋ = m := by
  rw [Int.floor_eq_iff]
  rw [abs_lt] at hm
  constructor
  · have : (m : ℝ) - 1 / 2 < y / w := by rw [lt_div_iff₀ hw]; linarith
    linarith
  · have : y / w < (m : ℝ) + 1 / 2 := by rw [div_lt_iff₀ hw]; linarith
    linarith

lemma exists_goodCoef (hg : pr.Good) {P : Finset ℝ} (hP : P.card ≤ pr.Q + 2) (p : ℕ) :
    ∃ c, pr.GoodCoef P p c := by
  set w := pr.unit p
  have hw := unit_pos hg p
  set R : Finset ℤ := (pr.Pred P).image (fun y => ⌊y / w + 1 / 2⌋ % (pr.B : ℤ))
  have hR : R.card ≤ 2 ^ ((pr.Q + 2) ^ 2) := by
    calc R.card ≤ (pr.Pred P).card := card_image_le
      _ ≤ 2 ^ (P.card ^ 2) := Pred_card P
      _ ≤ 2 ^ ((pr.Q + 2) ^ 2) := Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_left hP 2)
  obtain ⟨c, hodd, hc1, hcD, hcR, h2cR⟩ := LowerBoundDet.digit_choice _ R hR
  refine ⟨c, hodd, hc1, by rw [hg.hD]; exact hcD, fun y hy m hm => ⟨?_, ?_⟩⟩
  · intro h
    apply hcR
    rw [← h, ← round_eq hw hm]
    exact mem_image_of_mem _ hy
  · intro h
    apply h2cR
    rw [← h, ← round_eq hw hm]
    exact mem_image_of_mem _ hy

lemma chooseCoef_spec (hg : pr.Good) {P : Finset ℝ} (hP : P.card ≤ pr.Q + 2) (p : ℕ) :
    pr.GoodCoef P p (pr.chooseCoef P p) := by
  have hex := exists_goodCoef hg hP p
  unfold chooseCoef; rw [dite_eq_left hex]; exact Classical.choose_spec hex

/-- The transferred amount: `0 < h ≤ D B^{-p} < η s`. -/
lemma amount_bounds (hg : pr.Good) {used : Finset ℕ} {g : ℕ} {s : ℝ} {p c : ℕ} {P : Finset ℝ}
    (hp : pr.ValidPos used g s p) (hc : pr.GoodCoef P p c) :
    0 < (c : ℝ) * pr.unit p ∧ (c : ℝ) * pr.unit p ≤ pr.D * pr.unit p ∧
      (c : ℝ) * pr.unit p < pr.η * s := by
  have hw := unit_pos hg p
  have hc1 : (1 : ℝ) ≤ c := by exact_mod_cast hc.2.1
  have hcD : (c : ℝ) ≤ pr.D := by exact_mod_cast hc.2.2.1
  refine ⟨by positivity, mul_le_mul_of_nonneg_right hcD hw.le, ?_⟩
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hcD hw.le) hp.2.2

/-! ### The two kinds of member queries -/

lemma clamp01_mem' (x : ℝ) : 0 ≤ clamp01 x ∧ clamp01 x ≤ 1 := clamp01_mem x

lemma isGP_of_not_inside {G : GGrid} {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1)
    (h : ¬ ∃ i, i < G.N ∧ G.lo i < x ∧ x < G.hi i) : G.IsGP x := by
  refine ⟨h0, h1, fun i hi => ?_⟩
  by_contra hc; push Not at hc
  exact h ⟨i, hi, hc.1, hc.2⟩

theorem groupStep_ev (hg : pr.Good) (st : St n) (g : ℕ) (σ : ℝ) (x0 : ℝ)
    (hwf : (st.grid g).WF) {A : ℝ} (hA0 : 0 ≤ A) (hA : A < 1 / 4)
    (hR : (st.grid g).RatioLe A) (hP : (PsetOf st.pub g).card ≤ pr.Q + 2) :
    (pr.groupStep st g σ (.ev x0)).2 = clamp01 x0 ∧
    (((pr.groupStep st g σ (.ev x0)).1 = st ∧ (st.grid g).IsGP (clamp01 x0)) ∨
     ∃ τ, (pr.groupStep st g σ (.ev x0)).1 = pr.splitSt st τ ∧ pr.SplitOK st g A τ ∧
       (pr.after τ).IsGP (clamp01 x0)) := by
  obtain ⟨hx0, hx1⟩ := clamp01_mem x0
  set x := clamp01 x0 with hxdef
  set G := st.grid g with hG
  by_cases hx : ∃ i, i < G.N ∧ G.lo i < x ∧ x < G.hi i
  · have e : pr.groupStep st g σ (.ev x0) =
        (let i := Classical.choose hx
         let s := min (x - G.lo i) (G.hi i - x)
         let right := decide (G.hi i - x ≤ x - G.lo i)
         let p := pr.choosePos (used st) g s
         let c := pr.chooseCoef (PsetOf st.pub g) p
         (pr.doSplit st g i s x right p c, x)) := by
      simp only [groupStep]; rw [dite_eq_left hx]
    rw [e]
    obtain ⟨hi, hlo, hhi⟩ := Classical.choose_spec hx
    set i := Classical.choose hx
    set s := min (x - G.lo i) (G.hi i - x) with hs
    have hs0 : 0 < s := lt_min (by linarith) (by linarith)
    obtain ⟨hpv, hpmin⟩ := choosePos_spec hg (used st) g hs0
    set p := pr.choosePos (used st) g s
    have hc := chooseCoef_spec hg hP p
    set c := pr.chooseCoef (PsetOf st.pub g) p
    obtain ⟨hh0, -, hhs⟩ := amount_bounds hg hpv hc
    refine ⟨rfl, Or.inr ⟨⟨g, p, c, i, s, x, decide (G.hi i - x ≤ x - G.lo i), G, used st,
      PsetOf st.pub g⟩, rfl, ?_, ?_⟩⟩
    · have hjl : jlen ⟨g, p, c, i, s, x, decide (G.hi i - x ≤ x - G.lo i), G, used st,
          PsetOf st.pub g⟩ = s := by
        unfold jlen
        by_cases hr : G.hi i - x ≤ x - G.lo i
        · simp only [hr, decide_true, ite_true]; rw [hs, min_eq_right hr]
        · simp only [hr, decide_false, Bool.false_eq_true, ite_false]
          rw [hs, min_eq_left (by linarith)]
      refine ⟨rfl, rfl, rfl, rfl, ⟨hwf, hi, hlo, hhi, hs0, ?_, ?_, hpv, hpmin, hc⟩, ?_⟩
      · rw [hjl]; nlinarith [hg.hη0]
      · rw [hjl]; nlinarith [hg.hη0]
      · have hlen : s ≤ (1 + A) * G.len i / 2 := by
          have : s ≤ (x - G.lo i + (G.hi i - x)) / 2 := by
            rw [hs]; rcases min_choice (x - G.lo i) (G.hi i - x) with h | h <;> rw [h] <;>
              [linarith [min_le_right (x - G.lo i) (G.hi i - x)];
               linarith [min_le_left (x - G.lo i) (G.hi i - x)]]
          unfold GGrid.len; nlinarith
        have hη5 : pr.η < 1 / 5 := by
          have h1 := hg.hηQ
          have : (16 : ℝ) ≤ 4 ^ (pr.Q + 2) := by
            calc (16 : ℝ) = 4 ^ 2 := by norm_num
              _ ≤ 4 ^ (pr.Q + 2) := pow_le_pow_right₀ (by norm_num) (by omega)
          nlinarith [hg.hη0]
        exact GGrid.cut_ratio (ℓ := s) hwf hi hA0 hA hg.hη0 hη5 hR hs0 hlen
          (by nlinarith [hg.hη0]) (by nlinarith [hg.hη0]) hjl.symm hh0.le hhs.le
    · exact GGrid.cut_GP_new hwf hi hlo hhi
  · have e : pr.groupStep st g σ (.ev x0) = (st, x) := by
      simp only [groupStep]; rw [dite_eq_right hx]
    rw [e]
    exact ⟨rfl, Or.inl ⟨rfl, isGP_of_not_inside hx0 hx1 hx⟩⟩

theorem groupStep_inv (hg : pr.Good) (st : St n) (g : ℕ) (σ : ℝ) (hσ : |σ| ≤ 1) (t0 : ℝ)
    (hwf : (st.grid g).WF) {A : ℝ} (hA0 : 0 ≤ A) (hA : A < 1 / 4)
    (hR : (st.grid g).RatioLe A) (hP : (PsetOf st.pub g).card ≤ pr.Q + 2) :
    let r := pr.groupStep st g σ (.inv t0)
    (0 ≤ r.2 ∧ r.2 ≤ 1) ∧
    ((r.1 = st ∧ (st.grid g).IsGP r.2 ∧ (st.grid g).Vσ σ r.2 = clamp01 t0) ∨
     ∃ τ, r.1 = pr.splitSt st τ ∧ pr.SplitOK st g A τ ∧ τ.y = r.2 ∧
       (pr.after τ).Vσ σ r.2 = clamp01 t0) := by
  intro r
  obtain ⟨ht0, ht1⟩ := clamp01_mem t0
  set t := clamp01 t0 with htdef
  set G := st.grid g with hG
  have hA1 : A < 1 := by linarith
  have hmono := GGrid.Vσ_strictMono hwf hR hA1 hσ
  have hex : ∃ y, (0 ≤ y ∧ y ≤ 1) ∧ G.Vσ σ y = t := by
    have hc : ContinuousOn (G.Vσ σ) (Set.Icc 0 1) :=
      (GGrid.clamp01_continuous.add (continuous_const.mul GGrid.Ψ_continuous)).continuousOn
    have h0 : G.Vσ σ 0 = 0 := by
      unfold GGrid.Vσ; rw [GGrid.Ψ_zero hwf, clamp01_of_mem le_rfl zero_le_one]; ring
    have h1 : G.Vσ σ 1 = 1 := by
      unfold GGrid.Vσ; rw [GGrid.Ψ_one hwf, clamp01_of_mem zero_le_one le_rfl]; ring
    obtain ⟨y, hy, hyv⟩ := intermediate_value_Icc zero_le_one hc (by rw [h0, h1]; exact ⟨ht0, ht1⟩)
    exact ⟨y, hy, hyv⟩
  have hy0e : (if hy : ∃ y, (0 ≤ y ∧ y ≤ 1) ∧ G.Vσ σ y = t then Classical.choose hy else 0) =
      Classical.choose hex := by rw [dite_eq_left hex]
  obtain ⟨⟨hy00, hy01⟩, hy0v⟩ := Classical.choose_spec hex
  set y0 := Classical.choose hex
  by_cases hy : ∃ i, i < G.N ∧ G.lo i < y0 ∧ y0 < G.hi i
  · obtain ⟨hi, hlo, hhi⟩ := Classical.choose_spec hy
    set i := Classical.choose hy
    have hb := hwf.bounds i hi
    set L := t - G.Vσ σ (G.lo i) with hL
    set R := G.Vσ σ (G.hi i) - t with hRdef
    have hL0 : 0 < L := by
      have := hmono ⟨hb.1, by linarith⟩ ⟨hy00, hy01⟩ hlo; rw [hy0v] at this; linarith
    have hR0 : 0 < R := by
      have := hmono ⟨hy00, hy01⟩ ⟨by linarith, hb.2.2⟩ hhi; rw [hy0v] at this; linarith
    have hLR : L + R = G.len i + σ * G.bal i := by
      have := GGrid.Vσ_cell hwf hi σ; linarith
    set s := min L R with hs
    have hs0 : 0 < s := lt_min hL0 hR0
    have hsb : s ≤ (1 + A) * G.len i / 2 := by
      have h1 : s ≤ L := min_le_left _ _
      have h2 : s ≤ R := min_le_right _ _
      have h3 : σ * G.bal i ≤ A * G.len i := by
        have := hR i hi
        calc σ * G.bal i ≤ |σ * G.bal i| := le_abs_self _
          _ = |σ| * |G.bal i| := abs_mul _ _
          _ ≤ 1 * |G.bal i| := mul_le_mul_of_nonneg_right hσ (abs_nonneg _)
          _ ≤ A * G.len i := by linarith
      nlinarith
    obtain ⟨hpv, hpmin⟩ := choosePos_spec hg (used st) g hs0
    set p := pr.choosePos (used st) g s
    have hc := chooseCoef_spec hg hP p
    set c := pr.chooseCoef (PsetOf st.pub g) p
    obtain ⟨hh0, -, hhs⟩ := amount_bounds hg hpv hc
    set hh := (c : ℝ) * pr.unit p
    set jl := s - σ * hh with hjl
    have hσh : |σ * hh| ≤ hh := by
      rw [abs_mul, abs_of_pos hh0]
      calc |σ| * hh ≤ 1 * hh := mul_le_mul_of_nonneg_right hσ hh0.le
        _ = hh := one_mul _
    have hjl1 : (1 - pr.η) * s ≤ jl := by
      have := (abs_le.mp hσh).2; rw [hjl]; nlinarith
    have hjl2 : jl ≤ (1 + pr.η) * s := by
      have := (abs_le.mp hσh).1; rw [hjl]; nlinarith
    have hη5 := hg.η5
    have hdummy : |(0:ℝ)| ≤ A * G.len i + pr.η * G.len i := by
      have := hwf.len_pos hi; simp; nlinarith [hg.hη0]
    have hβ : |G.bal i| ≤ A * G.len i := hR i hi
    obtain ⟨hjl3, -, -⟩ := LowerBoundDet.cell_split_bounds (hwf.len_pos hi) hβ hA hg.hη0 hη5 hs0
      hsb hjl1 hjl2 hdummy
    have hjl0 : 0 < jl := by nlinarith [hg.hη0]
    have hlen : G.len i = G.hi i - G.lo i := rfl
    set right := decide (R ≤ L) with hright
    set y := if right then G.hi i - jl else G.lo i + jl with hydef
    have hy1 : G.lo i < y := by
      rw [hydef]; split_ifs <;> linarith
    have hy2 : y < G.hi i := by
      rw [hydef]; split_ifs <;> linarith
    have e : pr.groupStep st g σ (.inv t0) =
        (pr.doSplit st g i s y right p c, y) := by
      simp only [groupStep]
      rw [hy0e, dite_eq_left hy]
    have hτjl : jlen ⟨g, p, c, i, s, y, right, G, used st, PsetOf st.pub g⟩ = jl := by
      unfold jlen; simp only
      by_cases hr : right = true
      · rw [ite_eq_left hr, hydef, ite_eq_left hr]; ring
      · rw [ite_eq_right hr, hydef, ite_eq_right hr]; ring
    have hr2 : r.2 = y := by simp only [r]; rw [e]
    have hr1 : r.1 = pr.doSplit st g i s y right p c := by simp only [r]; rw [e]
    refine ⟨by rw [hr2]; constructor <;> linarith, Or.inr ⟨⟨g, p, c, i, s, y, right, G,
      used st, PsetOf st.pub g⟩, hr1, ⟨rfl, rfl, rfl, rfl, ⟨hwf, hi, hy1, hy2, hs0,
      by rw [hτjl]; exact hjl1, by rw [hτjl]; exact hjl2, hpv, hpmin, hc⟩, ?_⟩, hr2.symm, ?_⟩⟩
    · exact GGrid.cut_ratio (ℓ := jl) hwf hi hA0 hA hg.hη0 hη5 hR hs0 hsb hjl1 hjl2
        hτjl.symm hh0.le hhs.le
    · rw [hr2]
      show (G.cut i y right hh).Vσ σ y = t
      have hyc : clamp01 y = y := clamp01_of_mem (by linarith) (by linarith)
      have hhc : clamp01 (G.hi i) = G.hi i := clamp01_of_mem (by linarith) hb.2.2
      have hlc : clamp01 (G.lo i) = G.lo i := clamp01_of_mem hb.1 (by linarith)
      unfold GGrid.Vσ at hL hRdef ⊢
      rw [hyc]
      by_cases hr : R ≤ L
      · have hrt : right = true := by rw [hright]; exact decide_eq_true hr
        rw [hrt] at hydef ⊢
        rw [GGrid.cut_Ψ_right hwf hi hy1 hy2]
        have hsR : s = R := by rw [hs]; exact min_eq_right hr
        simp only [ite_true] at hydef
        rw [hydef]; rw [hhc] at hRdef
        linarith
      · have hrf : right = false := by rw [hright]; exact decide_eq_false hr
        rw [hrf] at hydef ⊢
        rw [GGrid.cut_Ψ_left hwf hi hy1 hy2]
        have hsL : s = L := by rw [hs]; exact min_eq_left (by linarith)
        simp only [Bool.false_eq_true, ite_false] at hydef
        rw [hydef]; rw [hlc] at hL
        linarith
  · have e : pr.groupStep st g σ (.inv t0) = (st, y0) := by
      simp only [groupStep]; rw [hy0e, dite_eq_right hy]
    have hr2 : r.2 = y0 := by simp only [r]; rw [e]
    have hr1 : r.1 = st := by simp only [r]; rw [e]
    rw [hr2]
    exact ⟨⟨hy00, hy01⟩, Or.inl ⟨hr1, isGP_of_not_inside hy00 hy01 hy, hy0v⟩⟩

end Par

end CakeCutting.DetLB
