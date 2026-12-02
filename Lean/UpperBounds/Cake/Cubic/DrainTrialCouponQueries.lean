import Cake.Cubic.DrainTrialPayments

/-! The drain coupon starts in a named group and finishes in another named
group. The protocol splits only these two groups, retaining their endpoints
for the training tests and keeping the intervening group identities. -/

namespace Cake.Cubic

open NearCubic NearCubic.Physical
open scoped Classical

noncomputable section

variable {n : ℕ}

structure EndGroup (X : Type*) where
  whole : List X
  group : X
  residual : ℝ
  trailing : List X

def endGroup {X : Type*} (price : X → ℝ) : ℝ → List X → Option (EndGroup X)
  | _, [] => none
  | rem, g :: rest =>
    if rem ≤ price g then some ⟨[], g, rem, rest⟩
    else (endGroup price (rem - price g) rest).map fun out => {out with whole := g :: out.whole}

structure SegmentedCoupon (n : ℕ) where
  startPrefix : PricedGroup n
  startSuffix : PricedGroup n
  whole : List (PricedGroup n)
  lastPrefix : PricedGroup n
  lastSuffix : PricedGroup n
  trailing : List (PricedGroup n)

/-- First split the wholly contained start group. The last group and its
within-group target are then determined entirely by the cached values. -/
def segmentedCoupon (owner : Fin n) (first : PricedGroup n) (rest : List (PricedGroup n))
    (seed : UnitPoint) (target : ℝ) : Dialogue (Fin n) (Option (SegmentedCoupon n)) :=
  (split owner (seed.val * total owner first) first).bind fun start =>
    match endGroup (total owner) (target - total owner start.2) rest with
    | none => .ret none
    | some hit =>
      (split owner hit.residual hit.group).bind fun last =>
        .ret (some ⟨start.1, start.2, hit.whole, last.1, last.2, hit.trailing⟩)

theorem endGroup_spec {X : Type*} (price : X → ℝ) (items : List X) (rem : ℝ)
    {out : EndGroup X} (hit : endGroup price rem items = some out) (positive : 0 < rem) :
    out.whole ++ out.group :: out.trailing = items ∧
      signedTotal price out.whole + out.residual = rem ∧ 0 < out.residual ∧ out.residual ≤ price out.group := by
  induction items generalizing rem out with
  | nil => simp [endGroup] at hit
  | cons g gs ih =>
    by_cases fits : rem ≤ price g
    · simp [endGroup, fits] at hit
      subst out
      simp [signedTotal, positive, fits]
    · cases last : endGroup price (rem - price g) gs with
      | none => simp [endGroup, fits, last] at hit
      | some other =>
        simp [endGroup, fits, last] at hit
        subst out
        have eq := ih (rem - price g) last (by linarith)
        refine ⟨by simp [eq.1], ?_, eq.2.2⟩
        change price g + signedTotal price other.whole + other.residual = rem
        linarith [eq.2.1]

theorem endGroup_exists {X : Type*} (price : X → ℝ) (items : List X) {rem : ℝ}
    (positive : 0 < rem) (supply : rem ≤ signedTotal price items) :
    ∃ out, endGroup price rem items = some out := by
  induction items generalizing rem with
  | nil => simp [signedTotal] at supply; linarith
  | cons g gs ih =>
    by_cases fits : rem ≤ price g
    · exact ⟨⟨[], g, rem, gs⟩, by simp [endGroup, fits]⟩
    · have available : rem - price g ≤ signedTotal price gs := by
        change rem ≤ price g + signedTotal price gs at supply
        linarith
      obtain ⟨tail, eq⟩ := ih (by linarith) available
      exact ⟨{tail with whole := g :: tail.whole}, by simp [endGroup, fits, eq]⟩

namespace SegmentedCoupon

def taken (out : SegmentedCoupon n) : PricedGroup n :=
  out.startSuffix ++ out.whole.flatten ++ out.lastPrefix

def left (out : SegmentedCoupon n) : PricedGroup n :=
  out.startPrefix ++ out.lastSuffix ++ out.trailing.flatten

/-- These comparisons use just the endpoint portions already priced by
the two splits. The intervening groups will be handled by domination. -/
def passes (out : SegmentedCoupon n) (scale : Fin n → ℝ) (h : Fin n) (threshold : Fin n → ℝ) : Prop :=
  ∀ i, pricedRowValue scale i out.startSuffix - pricedRowValue scale h out.startSuffix ≤ threshold i ∧
    pricedRowValue scale i out.lastPrefix - pricedRowValue scale h out.lastPrefix ≤ threshold i


def Correct (out : SegmentedCoupon n) (v : Fin n → Valuation) (owner : Fin n)
    (first : PricedGroup n) (rest : List (PricedGroup n)) (seed : UnitPoint) (target : ℝ) : Prop :=
  spec v owner (seed.val * total owner first) first (out.startPrefix, out.startSuffix) ∧
    ∃ hit, endGroup (total owner) (target - total owner out.startSuffix) rest = some hit ∧
      0 < target - total owner out.startSuffix ∧ out.whole = hit.whole ∧ out.trailing = hit.trailing ∧
      spec v owner hit.residual hit.group (out.lastPrefix, out.lastSuffix)

theorem Correct.chart_decomp {out : SegmentedCoupon n} {v : Fin n → Valuation} {owner : Fin n}
    {first : PricedGroup n} {rest : List (PricedGroup n)} {seed : UnitPoint} {target : ℝ}
    (valid : out.Correct v owner first rest seed target) :
    ∃ last, out.whole ++ last :: out.trailing = rest := by
  obtain ⟨hit, yes, pos, whole, post, _⟩ := valid.2
  exact ⟨hit.group, by rw [whole, post]; exact (endGroup_spec _ _ _ yes pos).1⟩

theorem Correct.conserves {out : SegmentedCoupon n} {v : Fin n → Valuation} {owner : Fin n}
    {first : PricedGroup n} {rest : List (PricedGroup n)} {seed : UnitPoint} {target : ℝ}
    (valid : out.Correct v owner first rest seed target) {B : Type*} [AddCommMonoid B] (w : Content B) :
    w.cells out.taken + w.cells out.left = w.cells (first ++ rest.flatten) := by
  obtain ⟨hit, yes, pos, whole, post, last⟩ := valid.2
  have splitStart := valid.1.2.2.1.conserves w
  have splitEnd := last.2.2.1.conserves w
  change w.cells out.startPrefix + w.cells out.startSuffix = w.cells first at splitStart
  change w.cells out.lastPrefix + w.cells out.lastSuffix = w.cells hit.group at splitEnd
  have seq := congrArg List.flatten (endGroup_spec _ _ _ yes pos).1
  rw [← seq, ← whole, ← post]
  simp only [List.flatten_append, List.flatten_cons, taken, left, Content.cells_append]
  rw [← splitStart, ← splitEnd]
  abel

theorem Correct.sound {out : SegmentedCoupon n} {v : Fin n → Valuation} {owner : Fin n}
    {first : PricedGroup n} {rest : List (PricedGroup n)} {seed : UnitPoint} {target : ℝ}
    (valid : out.Correct v owner first rest seed target)
    (sound : ∀ g ∈ rest, Sound v g) : Sound v out.taken ∧ Sound v out.left := by
  obtain ⟨hit, yes, pos, whole, post, last⟩ := valid.2
  have seq := (endGroup_spec _ _ _ yes pos).1
  constructor
  · intro c hc i
    rcases List.mem_append.mp hc with hs | hp
    · rcases List.mem_append.mp hs with hs | hm
      · exact valid.1.2.1 c hs i
      · obtain ⟨g, hg, hc⟩ := List.mem_flatten.mp hm
        rw [whole] at hg
        exact sound g (seq ▸ List.mem_append_left _ hg) c hc i
    · exact last.1 c hp i
  · intro c hc i
    rcases List.mem_append.mp hc with hs | hp
    · rcases List.mem_append.mp hs with hs | hm
      · exact valid.1.1 c hs i
      · exact last.2.1 c hm i
    · obtain ⟨g, hg, hc⟩ := List.mem_flatten.mp hp
      rw [post] at hg
      exact sound g (seq ▸ List.mem_append_right _
        (List.mem_cons_of_mem _ hg)) c hc i

private theorem total_bundle (i : Fin n) (items : List (PricedGroup n)) :
    total i items.flatten = signedTotal (total i) items := by
  induction items with
  | nil => rfl
  | cons g gs ih => simp [signedTotal, ih]

theorem Correct.faceValue {out : SegmentedCoupon n} {v : Fin n → Valuation} {owner : Fin n}
    {first : PricedGroup n} {rest : List (PricedGroup n)} {seed : UnitPoint} {target : ℝ}
    (valid : out.Correct v owner first rest seed target) : total owner out.taken = target := by
  obtain ⟨hit, yes, pos, whole, _, last⟩ := valid.2
  have eq := (endGroup_spec _ _ _ yes pos).2.1
  have face := last.2.2.2.1
  simp only [taken, total_append, total_bundle, whole, face]
  linarith

theorem Correct.rivals {out : SegmentedCoupon n} {v : Fin n → Valuation} {owner : Fin n}
    {first : PricedGroup n} {rest : List (PricedGroup n)} {seed : UnitPoint} {target : ℝ}
    (valid : out.Correct v owner first rest seed target) (scale threshold : Fin n → ℝ)
    (pass : out.passes scale owner threshold)
    (domination : ∀ i g, g ∈ rest → pricedRowValue scale i g ≤ pricedRowValue scale owner g)
    (i : Fin n) : pricedRowValue scale i out.taken ≤ pricedRowValue scale owner out.taken + 2 * threshold i := by
  obtain ⟨last, order⟩ := valid.chart_decomp
  have whole : pricedRowValue scale i out.whole.flatten ≤ pricedRowValue scale owner out.whole.flatten := by
    simp only [pricedRowValue_flatten]
    exact signedTotal_mono _ fun g hg => domination i g (order ▸ List.mem_append_left _ hg)
  have p := pass i
  simp only [taken, pricedRowValue_append]
  linarith [p.1, p.2]

end SegmentedCoupon

/-- Two ordinary chart splits price both tested endpoints. The target is
larger than the whole start group and at most the guaranteed forward room. -/
theorem segmentedCoupon_checked (v : Fin n → Valuation) (owner : Fin n)
    (first : PricedGroup n) (rest : List (PricedGroup n)) (seed : UnitPoint) (target : ℝ)
    (firstSound : Sound v first) (restSound : ∀ g ∈ rest, Sound v g)
    (pastFirst : total owner first < target)
    (room : total owner first + target ≤ total owner (first ++ rest.flatten)) :
    Dialogue.Checked v (fun result => ∃ out, result = some out ∧ out.Correct v owner first rest seed target)
      (2 * (n + 1)) (segmentedCoupon owner first rest seed target) := by
  have firstNonnegative := total_nonneg v first firstSound owner
  have startNonnegative := mul_nonneg seed.property.1 firstNonnegative
  have startUpper := mul_le_of_le_one_left firstNonnegative seed.property.2
  unfold segmentedCoupon
  rw [two_mul]
  apply (split_checked v owner _ _ firstSound startNonnegative startUpper).bind (n := n + 1)
  rintro ⟨L, R⟩ startOK
  have splitBalance := startOK.2.2.2.2 owner
  have suffixValue := total_nonneg v R startOK.2.1 owner
  have prefixValue := total_nonneg v L startOK.1 owner
  have positive : 0 < target - total owner R := by dsimp at splitBalance; linarith
  have available : target - total owner R ≤ signedTotal (total owner) rest := by
    rw [← SegmentedCoupon.total_bundle]
    simp only [total_append] at room
    linarith
  obtain ⟨hit, eq⟩ := endGroup_exists _ rest positive available
  have cert := endGroup_spec _ rest _ eq positive
  have sound : Sound v hit.group :=
    restSound hit.group (cert.1 ▸ List.mem_append_right _ (List.mem_cons_self ..))
  rw [eq]
  have second := split_checked v owner hit.residual hit.group sound cert.2.2.1.le cert.2.2.2
  simpa only [Nat.add_zero] using second.bind (n := 0)
    (p' := fun result => ∃ out : SegmentedCoupon n, result = some out ∧ out.Correct v owner first rest seed target)
    (fun pieces => .ret (some ⟨L, R, hit.whole, pieces.1, pieces.2, hit.trailing⟩))
    (fun pieces endOK => .ret ⟨_, rfl, startOK, hit, eq, positive, rfl, rfl, endOK⟩)

end

end Cake.Cubic
