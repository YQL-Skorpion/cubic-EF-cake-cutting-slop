import Mathlib.Algebra.BigOperators.Fin
import CakeCutting.WIP.Model.RW

/-!
# Deterministic lower bound: basic tools

* `ov a b x` — length of `[a,b] ∩ (-∞,x]` (for `a ≤ b`): the cumulative function of `1_{[a,b)}`.
* `StepVal v` — `v.V x = clamp01 x + Σ c_j ov(a_j,b_j,x)` with boxes in `[0,1]`: the cumulative
  function of the step density `1 + Σ c_j 1_{[a_j,b_j)}`.
* `Band ε v` — slopes of `V` in `[1-ε+δ, 1+ε-δ]` on `[0,1]` for some `δ > 0` (for a step density:
  the density lies strictly between `1-ε` and `1+ε`).
* `HardClass n ε` — profiles of such valuations.
* `perturb` — `V + θ(ov I₂ - ov I₁)` (moves mass `θ|I|` from `I₁` to `I₂`) stays in the class.
* `shareVal A f j` — the value of the share of `j` under a cumulative function `f` (linear in `f`).
* `QPin P O a T` — every query point of agent `a` along the run of `P` against `O` lies in `T`.
-/

namespace CakeCutting.DetLB

open CakeCutting.Model Finset

/-! ### `ov` -/

/-- Length of `[a,b] ∩ (-∞,x]` (meaningful for `a ≤ b`). -/
def ov (a b x : ℝ) : ℝ := min b (max a x) - a

lemma ov_of_le {a b x : ℝ} (hab : a ≤ b) (h : x ≤ a) : ov a b x = 0 := by
  unfold ov; rw [max_eq_left h, min_eq_right hab]; ring

lemma ov_of_ge {a b x : ℝ} (hab : a ≤ b) (h : b ≤ x) : ov a b x = b - a := by
  unfold ov; rw [max_eq_right (hab.trans h), min_eq_left h]

lemma ov_of_mem {a b x : ℝ} (h1 : a ≤ x) (h2 : x ≤ b) : ov a b x = x - a := by
  unfold ov; rw [max_eq_right h1, min_eq_right h2]

lemma ov_nonneg {a b x : ℝ} (hab : a ≤ b) : 0 ≤ ov a b x := by
  unfold ov; have := le_max_left a x; have := le_min hab this; linarith

lemma ov_le {a b x : ℝ} : ov a b x ≤ b - a := by
  unfold ov; linarith [min_le_left b (max a x)]

lemma ov_mono {a b : ℝ} : Monotone (ov a b) := by
  intro x y h; unfold ov
  have := min_le_min_left b (max_le_max_left a h); linarith

lemma ov_sub_le {a b x y : ℝ} (h : x ≤ y) : ov a b y - ov a b x ≤ y - x := by
  unfold ov
  rcases le_total y a with h1 | h1
  · rw [max_eq_left h1, max_eq_left (h.trans h1)]; linarith
  · rw [max_eq_right h1]
    rcases le_total x a with h2 | h2
    · rw [max_eq_left h2]
      have := min_le_right b y
      rcases le_total a b with h3 | h3
      · rw [min_eq_right h3]; linarith
      · have := min_le_left b y; have := min_le_left b a; have := min_le_right b a
        have : min b y ≤ b := min_le_left b y
        rw [min_eq_left h3]; linarith
    · rw [max_eq_right h2]
      rcases le_total y b with h3 | h3
      · rw [min_eq_right h3, min_eq_right (h.trans h3)]; linarith
      · rw [min_eq_left h3]; have := min_le_right b x
        rcases le_total x b with h4 | h4
        · rw [min_eq_right h4]; linarith
        · rw [min_eq_left h4]; linarith

lemma ov_sub_nonneg {a b x y : ℝ} (h : x ≤ y) : 0 ≤ ov a b y - ov a b x :=
  sub_nonneg.mpr (ov_mono h)

lemma ov_continuous (a b : ℝ) : Continuous (ov a b) := by
  unfold ov; fun_prop

lemma ov_clamp {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) (x : ℝ) :
    ov a b (clamp01 x) = ov a b x := by
  rcases le_total x 0 with h | h
  · have hc : clamp01 x = 0 := by
      unfold clamp01; exact max_eq_left ((min_le_left _ _).trans h)
    rw [hc, ov_of_le hab ha, ov_of_le hab (h.trans ha)]
  · rcases le_total x 1 with h' | h'
    · rw [clamp01_of_mem h h']
    · have hc : clamp01 x = 1 := by
        unfold clamp01; rw [min_eq_right h']; norm_num
      rw [hc, ov_of_ge hab hb, ov_of_ge hab (hb.trans h')]

lemma ov_split {a z b x : ℝ} (h1 : a ≤ z) (h2 : z ≤ b) : ov a b x = ov a z x + ov z b x := by
  rcases le_total x z with h | h
  · rw [ov_of_le h2 h]
    rcases le_total x a with h' | h'
    · rw [ov_of_le (h1.trans h2) h', ov_of_le h1 h']; ring
    · rw [ov_of_mem h' (h.trans h2), ov_of_mem h' h]; ring
  · rw [ov_of_ge h1 h]
    rcases le_total x b with h' | h'
    · rw [ov_of_mem (h1.trans h) h', ov_of_mem h h']; ring
    · rw [ov_of_ge (h1.trans h2) h', ov_of_ge h2 h']; ring

/-! ### Step valuations and the hard class -/

/-- Sum of boxes `(a,b,c)`: `Σ c * ov a b x`. -/
def boxSum (l : List (ℝ × ℝ × ℝ)) (x : ℝ) : ℝ := (l.map fun t => t.2.2 * ov t.1 t.2.1 x).sum

/-- Boxes inside `[0,1]`. -/
def BoxesOK (l : List (ℝ × ℝ × ℝ)) : Prop := ∀ t ∈ l, 0 ≤ t.1 ∧ t.1 ≤ t.2.1 ∧ t.2.1 ≤ 1

lemma boxSum_append (l l' : List (ℝ × ℝ × ℝ)) (x : ℝ) :
    boxSum (l ++ l') x = boxSum l x + boxSum l' x := by
  unfold boxSum; rw [List.map_append, List.sum_append]

lemma boxSum_cons (t : ℝ × ℝ × ℝ) (l : List (ℝ × ℝ × ℝ)) (x : ℝ) :
    boxSum (t :: l) x = t.2.2 * ov t.1 t.2.1 x + boxSum l x := by
  unfold boxSum; simp

lemma boxSum_nil (x : ℝ) : boxSum [] x = 0 := by simp [boxSum]

lemma boxSum_clamp {l : List (ℝ × ℝ × ℝ)} (hl : BoxesOK l) (x : ℝ) :
    boxSum l (clamp01 x) = boxSum l x := by
  unfold boxSum; congr 1
  apply List.map_congr_left
  intro t ht
  obtain ⟨h1, h2, h3⟩ := hl t ht
  rw [ov_clamp h1 h2 h3]

lemma boxSum_continuous (l : List (ℝ × ℝ × ℝ)) : Continuous (boxSum l) := by
  induction l with
  | nil =>
    have : boxSum [] = fun _ => 0 := by funext x; simp [boxSum]
    rw [this]; exact continuous_const
  | cons t l ih =>
    have : boxSum (t :: l) = fun x => t.2.2 * ov t.1 t.2.1 x + boxSum l x := by
      funext x; exact boxSum_cons t l x
    rw [this]
    exact (continuous_const.mul (ov_continuous _ _)).add ih

/-- The valuation is the cumulative function of a step density `1 + Σ c_j 1_{[a_j,b_j)}`
(boxes in `[0,1]`). -/
def StepVal (v : Valuation) : Prop :=
  ∃ l : List (ℝ × ℝ × ℝ), BoxesOK l ∧ ∀ x, v.V x = clamp01 x + boxSum l x

/-- Slope band with margin `δ`. -/
def BandWith (ε δ : ℝ) (v : Valuation) : Prop :=
  ∀ x y : ℝ, 0 ≤ x → x ≤ y → y ≤ 1 →
    (1 - ε + δ) * (y - x) ≤ v.V y - v.V x ∧ v.V y - v.V x ≤ (1 + ε - δ) * (y - x)

/-- Slope band on `[0,1]`: for a step density, the density lies in `[1-ε+δ, 1+ε-δ]`. -/
def Band (ε : ℝ) (v : Valuation) : Prop := ∃ δ > 0, BandWith ε δ v

/-- The hard class: profiles of step-density valuations with densities strictly inside
`(1-ε, 1+ε)`. The manuscript gives a smooth-density construction for the same range of ε. -/
def HardClass (n : ℕ) (ε : ℝ) : Set (Profile n) :=
  {prof | ∀ i, StepVal (prof i) ∧ Band ε (prof i)}

lemma band_mono {ε ε' : ℝ} (h : ε ≤ ε') {v : Valuation} (hv : Band ε v) : Band ε' v := by
  obtain ⟨δ, hδ, hb⟩ := hv
  refine ⟨δ, hδ, fun x y hx hxy hy => ?_⟩
  obtain ⟨h1, h2⟩ := hb x y hx hxy hy
  have : 0 ≤ y - x := by linarith
  constructor <;> nlinarith

lemma hardClass_mono {n : ℕ} {ε ε' : ℝ} (h : ε ≤ ε') : HardClass n ε ⊆ HardClass n ε' :=
  fun _ hp i => ⟨(hp i).1, band_mono h (hp i).2⟩

/-- With `ε ≤ 1`, a band valuation is strictly increasing on `[0,1]`. -/
lemma strictMonoOn_of_band {ε : ℝ} (hε : ε ≤ 1) {v : Valuation} (hv : Band ε v) :
    v.StrictMonoOn01 := by
  obtain ⟨δ, hδ, hb⟩ := hv
  intro x hx y hy hxy
  have := (hb x y hx.1 hxy.le hy.2).1
  have : 0 < (1 - ε + δ) * (y - x) := mul_pos (by linarith) (by linarith)
  linarith

/-- Build a valuation from a function that is clamp-invariant, has band slopes with positive lower
bound on `[0,1]`, vanishes at `0` and is `1` at `1`. -/
noncomputable def mkVal (f : ℝ → ℝ) (hc : Continuous f) (hcl : ∀ x, f (clamp01 x) = f x)
    (h0 : f 0 = 0) (h1 : f 1 = 1)
    (hmono : ∀ x y, 0 ≤ x → x ≤ y → y ≤ 1 → f x ≤ f y) : Valuation where
  V := f
  mono := by
    intro x y hxy
    rw [← hcl x, ← hcl y]
    have hx := clamp01_mem x; have hy := clamp01_mem y
    refine hmono _ _ hx.1 ?_ hy.2
    unfold clamp01; exact max_le_max le_rfl (min_le_min hxy le_rfl)
  cont := hc
  zero_of_le := by
    intro x hx
    rw [← hcl x]
    have : clamp01 x = 0 := by unfold clamp01; exact max_eq_left ((min_le_left _ _).trans hx)
    rw [this, h0]
  one_of_ge := by
    intro x hx
    rw [← hcl x]
    have : clamp01 x = 1 := by unfold clamp01; rw [min_eq_right hx]; norm_num
    rw [this, h1]

/-- Perturbation: move mass `θ ℓ` from `[a₁, a₁+ℓ]` to `[a₂, a₂+ℓ]` (both inside `[0,1]`). -/
noncomputable def perturb (v : Valuation) {ε : ℝ} (hε : ε ≤ 1) (δ : ℝ) (hδ : 0 < δ)
    (hbd : BandWith ε δ v)
    (a₁ a₂ ℓ θ : ℝ) (h₁ : 0 ≤ a₁) (h₁' : a₁ + ℓ ≤ 1) (h₂ : 0 ≤ a₂) (h₂' : a₂ + ℓ ≤ 1)
    (hℓ : 0 ≤ ℓ) (hθ : 0 ≤ θ) (hθδ : θ ≤ δ / 2) : Valuation :=
  mkVal (fun x => v.V x + θ * (ov a₂ (a₂ + ℓ) x - ov a₁ (a₁ + ℓ) x))
    (by
      have := v.cont
      exact this.add (continuous_const.mul ((ov_continuous _ _).sub (ov_continuous _ _))))
    (by
      intro x
      rw [v.V_clamp01, ov_clamp h₂ (by linarith) h₂', ov_clamp h₁ (by linarith) h₁'])
    (by
      rw [v.V_zero, ov_of_le (by linarith) h₂, ov_of_le (by linarith) h₁]; ring)
    (by
      rw [v.V_one, ov_of_ge (by linarith) h₂', ov_of_ge (by linarith) h₁']; ring)
    (by
      intro x y hx hxy hy
      have h1 := (hbd x y hx hxy hy).1
      have e1 := ov_sub_le (a := a₂) (b := a₂ + ℓ) hxy
      have e2 := ov_sub_nonneg (a := a₁) (b := a₁ + ℓ) hxy
      have e3 := ov_sub_nonneg (a := a₂) (b := a₂ + ℓ) hxy
      have e4 := ov_sub_le (a := a₁) (b := a₁ + ℓ) hxy
      have : 0 ≤ y - x := by linarith
      show v.V x + θ * (ov a₂ (a₂ + ℓ) x - ov a₁ (a₁ + ℓ) x) ≤
        v.V y + θ * (ov a₂ (a₂ + ℓ) y - ov a₁ (a₁ + ℓ) y)
      nlinarith)

section Perturb
variable (v : Valuation) {ε : ℝ} (hε : ε ≤ 1) (δ : ℝ) (hδ : 0 < δ) (hbd : BandWith ε δ v)
    (a₁ a₂ ℓ θ : ℝ) (h₁ : 0 ≤ a₁) (h₁' : a₁ + ℓ ≤ 1) (h₂ : 0 ≤ a₂) (h₂' : a₂ + ℓ ≤ 1)
    (hℓ : 0 ≤ ℓ) (hθ : 0 ≤ θ) (hθδ : θ ≤ δ / 2)

lemma perturb_V (x : ℝ) :
    (perturb v hε δ hδ hbd a₁ a₂ ℓ θ h₁ h₁' h₂ h₂' hℓ hθ hθδ).V x =
      v.V x + θ * (ov a₂ (a₂ + ℓ) x - ov a₁ (a₁ + ℓ) x) := rfl

lemma perturb_stepVal (hv : StepVal v) :
    StepVal (perturb v hε δ hδ hbd a₁ a₂ ℓ θ h₁ h₁' h₂ h₂' hℓ hθ hθδ) := by
  obtain ⟨l, hl, hV⟩ := id hv
  refine ⟨(a₂, a₂ + ℓ, θ) :: (a₁, a₁ + ℓ, -θ) :: l, ?_, ?_⟩
  · intro t ht
    simp only [List.mem_cons] at ht
    rcases ht with rfl | rfl | ht
    · exact ⟨h₂, by simp; linarith, h₂'⟩
    · exact ⟨h₁, by simp; linarith, h₁'⟩
    · exact hl t ht
  · intro x
    rw [perturb_V, hV x, boxSum_cons, boxSum_cons]
    simp only; ring

lemma perturb_band :
    Band ε (perturb v hε δ hδ hbd a₁ a₂ ℓ θ h₁ h₁' h₂ h₂' hℓ hθ hθδ) := by
  refine ⟨δ / 2, by linarith, fun x y hx hxy hy => ?_⟩
  rw [perturb_V, perturb_V]
  obtain ⟨h1, h2⟩ := hbd x y hx hxy hy
  have e1 := ov_sub_le (a := a₂) (b := a₂ + ℓ) hxy
  have e2 := ov_sub_nonneg (a := a₁) (b := a₁ + ℓ) hxy
  have e3 := ov_sub_nonneg (a := a₂) (b := a₂ + ℓ) hxy
  have e4 := ov_sub_le (a := a₁) (b := a₁ + ℓ) hxy
  have : 0 ≤ y - x := by linarith
  constructor <;> nlinarith

end Perturb

/-! ### Values of shares under cumulative functions -/

/-- Telescoping over a `Fin`-indexed chain. -/
lemma fin_telescope {m : ℕ} (g : Fin (m + 1) → ℝ) :
    ∑ c : Fin m, (g c.succ - g c.castSucc) = g (Fin.last m) - g 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    have := ih (fun c => g c.castSucc)
    simp only [Fin.succ_castSucc] at this ⊢
    rw [this]
    simp [Fin.succ_last]

/-- Value of the share of `j` under a cumulative function `f`. -/
def shareVal {n : ℕ} (A : Allocation n) (f : ℝ → ℝ) (j : Fin n) : ℝ :=
  ∑ c : Fin A.m, if A.owner c = j then f (A.pts c.succ) - f (A.pts c.castSucc) else 0

lemma value_eq_shareVal {n : ℕ} (A : Allocation n) (v : Valuation) (j : Fin n) :
    A.value v j = shareVal A v.V j := rfl

lemma shareVal_add {n : ℕ} (A : Allocation n) (f g : ℝ → ℝ) (j : Fin n) :
    shareVal A (fun x => f x + g x) j = shareVal A f j + shareVal A g j := by
  unfold shareVal; rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro c _; split_ifs <;> ring

lemma shareVal_smul {n : ℕ} (A : Allocation n) (r : ℝ) (f : ℝ → ℝ) (j : Fin n) :
    shareVal A (fun x => r * f x) j = r * shareVal A f j := by
  unfold shareVal; rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro c _; split_ifs <;> ring

lemma shareVal_sub {n : ℕ} (A : Allocation n) (f g : ℝ → ℝ) (j : Fin n) :
    shareVal A (fun x => f x - g x) j = shareVal A f j - shareVal A g j := by
  unfold shareVal; rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl; intro c _; split_ifs <;> ring

lemma shareVal_sum {n : ℕ} (A : Allocation n) {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (j : Fin n) : shareVal A (fun x => ∑ i ∈ s, f i x) j = ∑ i ∈ s, shareVal A (f i) j := by
  unfold shareVal; rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro c _; split_ifs
  · rw [Finset.sum_sub_distrib]
  · simp

lemma shareVal_congr {n : ℕ} (A : Allocation n) {f g : ℝ → ℝ}
    (h : ∀ x, 0 ≤ x → x ≤ 1 → f x = g x) (j : Fin n) : shareVal A f j = shareVal A g j := by
  have hp : ∀ c, 0 ≤ A.pts c ∧ A.pts c ≤ 1 := by
    intro c; constructor
    · rw [← A.first]; exact A.mono (Fin.zero_le c)
    · rw [← A.last]; exact A.mono (Fin.le_last c)
  unfold shareVal
  apply Finset.sum_congr rfl; intro c _
  rw [h _ (hp _).1 (hp _).2, h _ (hp _).1 (hp _).2]

lemma Allocation.pts_mem {n : ℕ} (A : Allocation n) (c : Fin (A.m + 1)) :
    0 ≤ A.pts c ∧ A.pts c ≤ 1 := by
  constructor
  · rw [← A.first]; exact A.mono (Fin.zero_le c)
  · rw [← A.last]; exact A.mono (Fin.le_last c)

/-- The overlap of `[a,b]` with allocation cell `c`. -/
def ovd {n : ℕ} (A : Allocation n) (a b : ℝ) (c : Fin A.m) : ℝ :=
  ov a b (A.pts c.succ) - ov a b (A.pts c.castSucc)

lemma ovd_nonneg {n : ℕ} (A : Allocation n) (a b : ℝ) (c : Fin A.m) : 0 ≤ ovd A a b c :=
  ov_sub_nonneg (A.mono (Fin.castSucc_le_succ c))

lemma sum_ovd {n : ℕ} (A : Allocation n) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    ∑ c, ovd A a b c = b - a := by
  unfold ovd
  rw [fin_telescope (fun c => ov a b (A.pts c)), A.last, A.first, ov_of_le hab ha,
    ov_of_ge hab hb]; ring

lemma shareVal_ov {n : ℕ} (A : Allocation n) (a b : ℝ) (j : Fin n) :
    shareVal A (ov a b) j = ∑ c, if A.owner c = j then ovd A a b c else 0 := rfl

/-- An interval inside allocation cell `c₀` contributes only to `c₀`. -/
lemma ovd_of_sub {n : ℕ} (A : Allocation n) {a b : ℝ} (hab : a ≤ b) (c₀ : Fin A.m)
    (h1 : A.pts c₀.castSucc ≤ a) (h2 : b ≤ A.pts c₀.succ) (c : Fin A.m) :
    ovd A a b c = if c = c₀ then b - a else 0 := by
  unfold ovd
  split_ifs with h
  · subst h; rw [ov_of_ge hab h2, ov_of_le hab h1]; ring
  · rcases lt_or_gt_of_ne h with h' | h'
    · have : A.pts c.succ ≤ A.pts c₀.castSucc := A.mono (by
        rw [Fin.le_def]; simp; omega)
      rw [ov_of_le hab (this.trans h1), ov_of_le hab ((A.mono (Fin.castSucc_le_succ c)).trans
        (this.trans h1))]; ring
    · have : A.pts c₀.succ ≤ A.pts c.castSucc := A.mono (by
        rw [Fin.le_def]; simp; omega)
      rw [ov_of_ge hab (h2.trans this), ov_of_ge hab (h2.trans (this.trans
        (A.mono (Fin.castSucc_le_succ c))))]; ring

lemma shareVal_ov_of_sub {n : ℕ} (A : Allocation n) {a b : ℝ} (hab : a ≤ b) (c₀ : Fin A.m)
    (h1 : A.pts c₀.castSucc ≤ a) (h2 : b ≤ A.pts c₀.succ) (j : Fin n) :
    shareVal A (ov a b) j = if A.owner c₀ = j then b - a else 0 := by
  rw [shareVal_ov]
  simp_rw [ovd_of_sub A hab c₀ h1 h2]
  rw [Finset.sum_eq_single c₀]
  · simp
  · intro c _ hc; simp [hc]
  · simp

/-! ### Query points along a run -/

/-- Points touched by a query with answer `r` (clamped arguments; the cut point). -/
def qPoints : Query → ℝ → Set ℝ
  | .eval a b, _ => {clamp01 a, clamp01 b}
  | .cut a _, y => {clamp01 a, y}

/-- Every query point of agent `a` along the run of `P` against `O` lies in `T`. -/
def QPin {n : ℕ} : Protocol n → Oracle n → Fin n → Set ℝ → Prop
  | .output _, _, _, _ => True
  | .query i q k, O, a, T => (i = a → qPoints q (O i q) ⊆ T) ∧ QPin (k (O i q)) O a T

/-- If `v'` agrees with `v` on `T`, a legal answer of `v` touching only `T` is legal for `v'`. -/
lemma legal_transfer {v v' : Valuation} {T : Set ℝ} (hT : ∀ x ∈ T, v'.V x = v.V x)
    {q : Query} {r : ℝ} (hr : LegalAnswer v q r) (hq : qPoints q r ⊆ T) : LegalAnswer v' q r := by
  cases q with
  | eval a b =>
    simp only [qPoints] at hq
    have ha : v'.V a = v.V a := by
      rw [← v'.V_clamp01, ← v.V_clamp01]; exact hT _ (hq (by simp))
    have hb : v'.V b = v.V b := by
      rw [← v'.V_clamp01, ← v.V_clamp01]; exact hT _ (hq (by simp))
    simp only [LegalAnswer] at hr ⊢; rw [ha, hb]; exact hr
  | cut a x =>
    simp only [qPoints] at hq
    have ha : v'.V a = v.V a := by
      rw [← v'.V_clamp01, ← v.V_clamp01]; exact hT _ (hq (by simp))
    have hy : v'.V r = v.V r := hT _ (hq (by simp))
    obtain ⟨h1, h2, h3⟩ := hr
    exact ⟨h1, h2, by rw [hy, ha]; exact h3⟩

/-- Patch an oracle: keep `O`'s answer when it is legal for the new profile. -/
noncomputable def patchOracle {n : ℕ} (prof : Profile n) (O : Oracle n) : Oracle n :=
  fun i q => by
    classical
    exact if LegalAnswer (prof i) q (O i q) then O i q else canonicalOracle prof i q

lemma patchOracle_legal {n : ℕ} (prof : Profile n) (O : Oracle n) :
    Legal prof (patchOracle prof O) := by
  intro i q
  unfold patchOracle
  split_ifs with h
  · exact h
  · exact canonicalOracle_legal prof i q

/-- Changing only agent `a`'s valuation to one agreeing on `a`'s query points does not change
the run. -/
theorem run_update {n : ℕ} (prof : Profile n) (O : Oracle n) (hO : Legal prof O) (a : Fin n)
    (v' : Valuation) (T : Set ℝ) (hT : ∀ x ∈ T, v'.V x = (prof a).V x) (P : Protocol n)
    (hP : QPin P O a T) :
    Protocol.AgreesOn P O (patchOracle (Function.update prof a v') O) := by
  induction P with
  | output A => trivial
  | query i q k ih =>
    obtain ⟨h1, h2⟩ := hP
    have hleg : LegalAnswer ((Function.update prof a v') i) q (O i q) := by
      by_cases hia : i = a
      · subst hia
        rw [Function.update_self]
        exact legal_transfer hT (hO i q) (h1 rfl)
      · rw [Function.update_of_ne hia]; exact hO i q
    refine ⟨?_, ih _ h2⟩
    unfold patchOracle
    rw [ite_eq_left hleg]

end CakeCutting.DetLB
