import Cake.Cubic.SplitTrialSlices
import Cake.Cubic.ScanSchedule

/-! Greedy selection of retained endpoints for a forcing scan. Work in
cumulative signed coordinates so the chosen pieces need only one cut mark
each, including when a terminal piece ends at the whole cell. -/

namespace Cake.Cubic

open NearCubic NearCubic.Physical
noncomputable section

variable {A : Type*}

def stepChain (R : A → A → Prop) (start : A) : List A → Prop
  | [] => True
  | x :: xs => R start x ∧ stepChain R x xs

def terminalAfter (start : A) : List A → A
  | [] => start
  | x :: xs => terminalAfter x xs

theorem terminalAfter_append (start : A) (xs ys : List A) :
    terminalAfter start (xs ++ ys) = terminalAfter (terminalAfter start xs) ys := by
  induction xs generalizing start with
  | nil => rfl
  | cons x xs ih => exact ih x

theorem stepChain_take (R : A → A → Prop) (start : A) (xs : List A) (m : ℕ)
    (h : stepChain R start xs) : stepChain R start (xs.take m) := by
  induction xs generalizing start m with
  | nil => simp [stepChain]
  | cons x xs ih =>
    cases m with
    | zero => simp [stepChain]
    | succ m => exact ⟨h.1, ih x m h.2⟩

theorem stepChain_mono {R S : A → A → Prop} (H : ∀ x y, R x y → S x y)
    {a : A} {xs : List A} (h : stepChain R a xs) : stepChain S a xs := by
  induction xs generalizing a with
  | nil => trivial
  | cons x xs ih => exact ⟨H a x h.1, ih h.2⟩

theorem stepChain_map {B : Type*} (f : A → B) (R : B → B → Prop) (a : A) (xs : List A) :
    stepChain (fun x y => R (f x) (f y)) a xs ↔ stepChain R (f a) (xs.map f) := by
  induction xs generalizing a with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, stepChain, ih]

theorem stepChain_pairwise {R : A → A → Prop} (trans : ∀ {x y z}, R x y → R y z → R x z)
    {a : A} {xs : List A} (h : stepChain R a xs) : (a :: xs).Pairwise R := by
  induction xs generalizing a with
  | nil => simp
  | cons x xs ih =>
    have htail := ih h.2
    apply List.pairwise_cons.mpr
    refine ⟨?_, htail⟩
    intro y hy
    rcases List.mem_cons.mp hy with eq | mem
    · exact eq ▸ h.1
    · exact trans h.1 ((List.pairwise_cons.mp htail).1 y mem)

theorem stepChain_of_indices {R : A → A → Prop} (a : A) (xs : List A)
    (front : ∀ h : 0 < xs.length, R a xs[0])
    (neighbors : ∀ (j : ℕ) (h : j + 1 < xs.length), R xs[j] xs[j + 1]) :
    stepChain R a xs := by
  induction xs generalizing a with
  | nil => trivial
  | cons x xs ih =>
    refine ⟨front (by simp), ?_⟩
    apply ih x
    · intro h
      exact neighbors 0 (by simp; omega)
    · intro j h
      exact neighbors (j + 1) (by simp; omega)

/-- Accept the first point whose signed displacement from the last selected
point reaches the target. Rejected endpoints never require all-row pricing. -/
def forcingEnds (value : A → ℝ) (e : ℝ) (start : A) : List A → List A
  | [] => []
  | x :: xs =>
    if e ≤ value x - value start then x :: forcingEnds value e x xs
    else forcingEnds value e start xs

theorem forcingEnds_sublist (value : A → ℝ) (e : ℝ) (start : A) (xs : List A) :
    (forcingEnds value e start xs).Sublist xs := by
  induction xs generalizing start with
  | nil => simp [forcingEnds]
  | cons x xs ih =>
    simp only [forcingEnds]
    split
    · exact (ih x).cons_cons x
    · exact (ih start).cons x

theorem forcingEnds_bounded (value : A → ℝ) (e : ℝ) (he : 0 < e)
    (start previous : A) (xs : List A)
    (pending : value previous - value start < e)
    (small : stepChain (fun x y => value y - value x ≤ e) previous xs) :
    stepChain (fun x y => e ≤ value y - value x ∧ value y - value x ≤ 2 * e)
      start (forcingEnds value e start xs) ∧
    value (terminalAfter previous xs) -
      value (terminalAfter start (forcingEnds value e start xs)) < e := by
  induction xs generalizing start previous with
  | nil => exact ⟨trivial, pending⟩
  | cons x xs ih =>
    have next := small.1
    simp only [forcingEnds, terminalAfter]
    split
    · rename_i yes
      have h := ih x x (by linarith only [he]) small.2
      exact ⟨⟨⟨yes, by linarith only [pending, next]⟩, h.1⟩, h.2⟩
    · rename_i no
      exact ih start x (lt_of_not_ge no) small.2

private theorem terminal_difference_bound (value : A → ℝ) (limit : ℝ) (a : A)
    (xs : List A) (steps : stepChain (fun x y => value y - value x ≤ limit) a xs) :
    value (terminalAfter a xs) - value a ≤ (xs.length : ℝ) * limit := by
  induction xs generalizing a with
  | nil => simp [terminalAfter]
  | cons x xs ih =>
    have rest := ih x steps.2
    have head := steps.1
    simp only [terminalAfter, List.length_cons, Nat.cast_succ, add_mul, one_mul]
    linarith only [rest, head]

theorem forcingEnds_enough (value : A → ℝ) (e : ℝ) (he : 0 < e)
    (k : ℕ) (hk : 0 < k) (start : A) (xs : List A)
    (small : stepChain (fun x y => value y - value x ≤ e) start xs)
    (difference : 4 * (k : ℝ) * e ≤ value (terminalAfter start xs) - value start) :
    k ≤ (forcingEnds value e start xs).length ∧
    stepChain (fun x y => e ≤ value y - value x ∧ value y - value x ≤ 2 * e)
      start ((forcingEnds value e start xs).take k) := by
  let ys := forcingEnds value e start xs
  have bounded := forcingEnds_bounded value e he start start xs (by linarith only [he]) small
  refine ⟨?_, stepChain_take _ _ _ _ bounded.1⟩
  have emitted := terminal_difference_bound value (2 * e) start ys
    (stepChain_mono (fun _ _ h => h.2) bounded.1)
  have remainder := bounded.2
  change value (terminalAfter start xs) - value (terminalAfter start ys) < e at remainder
  by_contra! few
  have count : (ys.length : ℝ) ≤ k := by exact_mod_cast few.le
  have bigK : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have cost := mul_le_mul_of_nonneg_right count (by positivity : 0 ≤ 2 * e)
  have room := mul_le_mul_of_nonneg_right bigK he.le
  have combined : value (terminalAfter start xs) - value start < (k : ℝ) * (2 * e) + e := by
    linarith only [emitted, remainder, cost]
  have top : (k : ℝ) * (2 * e) + e ≤ 4 * (k : ℝ) * e := by
    nlinarith only [room, he]
  exact (not_lt_of_ge top) (difference.trans_lt combined)

structure ForcingMark where
  coordinate : ℝ
  ownerValue : ℝ
  centerValue : ℝ

def signedPrefix (ownerScale centerScale : ℝ) (x : ForcingMark) : ℝ :=
  ownerScale * x.ownerValue - centerScale * x.centerValue

def startForcingMark : ForcingMark := ⟨0, 0, 0⟩

def chartEnd (C : List (Cell n)) : ℝ := 2 * C.length

theorem prefix_chartEnd (v : Fin n → Valuation) (C : List (Cell n)) (ledger : Sound v C)
    (i : Fin n) : chartPrefix (v i) C (chartEnd C) = total i C := by
  induction C with
  | nil => rfl
  | cons c cs ih =>
    have hlen : (2 : ℝ) ≤ chartEnd (c :: cs) := by
      unfold chartEnd
      simp only [List.length_cons, Nat.cast_succ]
      linarith only [Nat.cast_nonneg (α := ℝ) cs.length]
    have step : chartEnd (c :: cs) - 2 = chartEnd cs := by
      simp [chartEnd, Nat.cast_succ]
      ring
    have tail : Sound v cs := fun p hp j => ledger p (List.mem_cons_of_mem _ hp) j
    rw [chartPrefix, if_neg (not_lt.mpr hlen), step, ih tail, ← ledger c (by simp) i]
    rfl

def forcingMarks (owner center : Fin n) (C : List (Cell n)) (step : ℝ)
    (grid : Fin (scanMarks (total owner C) step) → ℝ × ℝ) : List ForcingMark :=
  List.ofFn (fun j =>
    ⟨(grid j).1, scanTargets (total owner C) step j, (grid j).2⟩) ++
    [⟨chartEnd C, total owner C, total center C⟩]

def ForcingMark.Actual (v : Fin n → Valuation) (owner center : Fin n) (C : List (Cell n))
    (x : ForcingMark) : Prop :=
  x.ownerValue = chartPrefix (v owner) C x.coordinate ∧
    x.centerValue = chartPrefix (v center) C x.coordinate

theorem forcingMarks_actual (v : Fin n → Valuation) (owner center : Fin n) (C : List (Cell n))
    (ledger : Sound v C) (step : ℝ)
    (grid : Fin (scanMarks (total owner C) step) → ℝ × ℝ)
    (readings : ∀ j, ScanReadingCorrect v owner center C (scanTargets _ step j) (grid j)) :
    ∀ x ∈ forcingMarks owner center C step grid, x.Actual v owner center C := by
  intro x hx
  rcases List.mem_append.mp hx with interior | last
  · obtain ⟨j, rfl⟩ := List.mem_ofFn.mp interior
    exact ⟨(readings j).2.1.symm, (readings j).2.2⟩
  · obtain rfl := List.mem_singleton.mp last
    exact ⟨(prefix_chartEnd v C ledger owner).symm, (prefix_chartEnd v C ledger center).symm⟩

end
end Cake.Cubic
