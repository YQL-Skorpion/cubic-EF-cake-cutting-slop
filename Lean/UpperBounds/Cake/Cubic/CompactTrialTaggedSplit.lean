import Cake.Cubic.CompactTrialCoordinates
import Cake.Cubic.EndpointTest
import Cake.Cubic.MarketPhysicalEpoch

/-! Attach an original parent and an already priced parent prefix to
each physical component. A split transfers the tags and prices its own
endpoint once, in exactly the ordinary chart-cut queries. -/

namespace Cake.Cubic

open NearCubic NearCubic.Physical
open scoped Classical
noncomputable section

variable {k : ℕ}

structure TaggedParentCell (k : ℕ) where
  cell : Cell k
  parent : List (Cell k)
  slot : ℕ
  prefixAtLeft : Fin k → ℝ

abbrev TaggedParentChart (k : ℕ) := List (TaggedParentCell k)

def taggedCells (C : TaggedParentChart k) : List (Cell k) := C.map TaggedParentCell.cell

structure ParentEndpoint (k : ℕ) where
  parent : List (Cell k)
  coordinate : ℝ
  readings : Fin k → ℝ

def ParentEndpoint.Correct (v : Fin k → Valuation) (p : ParentEndpoint k) : Prop :=
  Sound v p.parent ∧ ∀ i, p.readings i = chartPrefix (v i) p.parent p.coordinate

def ParentEndpoint.passes (scale : Fin k → ℝ) (center : Fin k) (threshold : Fin k → ℝ)
    (p : ParentEndpoint k) : Bool :=
  decide (∀ i, endpointFeature scale center i true (fun j => total j p.parent)
    p.readings ≤ threshold i)

theorem ParentEndpoint.passes_iff {v : Fin k → Valuation} {p : ParentEndpoint k}
    (known : p.Correct v) (scale : Fin k → ℝ) (center : Fin k) (threshold : Fin k → ℝ) :
    p.passes scale center threshold = true ↔
      ∀ i, trueEndpointFeature v p.parent scale center i true p.coordinate ≤ threshold i := by
  simp only [ParentEndpoint.passes, decide_eq_true_eq, trueEndpointFeature]
  rw [show (fun j => (byValue (v j)).cells p.parent) = fun j => total j p.parent from
    funext fun j => cells_actual known.1 j, ← funext known.2]

theorem ParentEndpoint.certifiedBoundary (p : ParentEndpoint k) (scale : Fin k → ℝ)
    (center : Fin k) (threshold : Fin k → ℝ) (D : ℝ)
    (passes : p.passes scale center threshold = true) (bounded : ∀ j, threshold j ≤ D) :
    CertifiedBoundary (fun j => scale j * total j p.parent) (fun j => scale j * p.readings j) center D := by
  have h : ∀ i, endpointFeature scale center i true (fun j => total j p.parent)
      p.readings ≤ threshold i := of_decide_eq_true passes
  constructor
  · intro j
    exact ((endpointFeature_le_iff scale center j true (fun i => total i p.parent)
      p.readings (threshold j)).mp (h j)).1.trans (bounded j)
  · intro j
    have side := ((endpointFeature_le_iff scale center j true (fun i => total i p.parent)
      p.readings (threshold j)).mp (h j)).2.1
    unfold endpointDifference at side
    simpa only [mul_sub] using side.trans (bounded j)

def TaggedParentCell.Correct (v : Fin k → Valuation) (c : TaggedParentCell k) : Prop :=
  Sound v c.parent ∧
    (∀ i, c.cell.mass i = c.cell.interval.value (v i)) ∧
    ∀ (y : UnitPoint), c.cell.interval.left.val ≤ y.val → y.val ≤ c.cell.interval.right.val →
      ∀ i, chartPrefix (v i) c.parent (2 * (c.slot : ℝ) + y.val) =
        c.prefixAtLeft i + (v i).mass c.cell.interval.left y

def TaggedParentChart.Correct (v : Fin k → Valuation) (C : TaggedParentChart k) : Prop :=
  ∀ c ∈ C, c.Correct v

theorem TaggedParentChart.sound {v : Fin k → Valuation} {C : TaggedParentChart k}
    (known : C.Correct v) : Sound v (taggedCells C) := by
  intro c hc i
  obtain ⟨tag, present, rfl⟩ := List.mem_map.mp hc
  exact (known tag present).2.1 i

def TaggedParentCell.leftEndpoint (c : TaggedParentCell k) : ParentEndpoint k :=
  ⟨c.parent, 2 * (c.slot : ℝ) + c.cell.interval.left.val, c.prefixAtLeft⟩

def TaggedParentCell.rightEndpoint (c : TaggedParentCell k) : ParentEndpoint k :=
  ⟨c.parent, 2 * (c.slot : ℝ) + c.cell.interval.right.val, fun i => c.prefixAtLeft i + c.cell.mass i⟩

theorem TaggedParentCell.leftEndpoint_correct {v : Fin k → Valuation} {c : TaggedParentCell k}
    (known : c.Correct v) : c.leftEndpoint.Correct v := by
  refine ⟨known.1, ?_⟩
  intro i
  have read := known.2.2 c.cell.interval.left le_rfl c.cell.interval.order i
  simpa [TaggedParentCell.leftEndpoint] using read.symm

theorem TaggedParentCell.rightEndpoint_correct {v : Fin k → Valuation} {c : TaggedParentCell k}
    (known : c.Correct v) : c.rightEndpoint.Correct v := by
  refine ⟨known.1, ?_⟩
  intro i
  have read := known.2.2 c.cell.interval.right c.cell.interval.order le_rfl i
  simpa only [TaggedParentCell.rightEndpoint, known.2.1 i, Component.value] using read.symm

def TaggedParentCell.leftChild (c : TaggedParentCell k) (fresh : Cell k) : TaggedParentCell k :=
  {c with cell := fresh}

def TaggedParentCell.rightChild (c : TaggedParentCell k) (fresh : Cell k) : TaggedParentCell k :=
  {c with cell := fresh, prefixAtLeft := fun i => c.prefixAtLeft i + (c.cell.mass i - fresh.mass i)}

theorem TaggedParentCell.leftChild_correct {v : Fin k → Valuation} {c : TaggedParentCell k}
    (known : c.Correct v) {fresh : Cell k} (safe : ∀ i, fresh.mass i = fresh.interval.value (v i))
    (left : fresh.interval.left = c.cell.interval.left)
    (right : fresh.interval.right.val ≤ c.cell.interval.right.val) :
    (c.leftChild fresh).Correct v := by
  refine ⟨known.1, safe, ?_⟩
  intro y lo hi i
  change chartPrefix (v i) c.parent (2 * (c.slot : ℝ) + y.val) =
    c.prefixAtLeft i + (v i).mass fresh.interval.left y
  rw [left]
  exact known.2.2 y (left ▸ lo) (hi.trans right) i

theorem TaggedParentCell.rightChild_correct {v : Fin k → Valuation} {c : TaggedParentCell k}
    (known : c.Correct v) {fresh : Cell k} (safe : ∀ i, fresh.mass i = fresh.interval.value (v i))
    (left : c.cell.interval.left.val ≤ fresh.interval.left.val)
    (right : fresh.interval.right = c.cell.interval.right) :
    (c.rightChild fresh).Correct v := by
  refine ⟨known.1, safe, ?_⟩
  intro y lo hi i
  have val := known.2.2 y (left.trans lo) (right ▸ hi) i
  change chartPrefix (v i) c.parent (2 * (c.slot : ℝ) + y.val) =
    c.prefixAtLeft i + (c.cell.mass i - fresh.mass i) + (v i).mass fresh.interval.left y
  rw [val, known.2.1, safe]
  have original := (v i).mass_add left (right ▸ fresh.interval.order)
  have splitAtY := (v i).mass_add left lo
  simp only [Component.value, right] at original ⊢
  linarith only [original, splitAtY]

structure TaggedSplitResult (k : ℕ) where
  left : TaggedParentChart k
  right : TaggedParentChart k
  endpoint : Option (ℝ × ParentEndpoint k)

def taggedParentSplit (i : Fin k) (amount : ℝ) :
    TaggedParentChart k → Dialogue (Fin k) (TaggedSplitResult k)
  | [] => .ret ⟨[], [], none⟩
  | c :: cs =>
    if amount ≤ 0 then .ret ⟨[], c :: cs, some (c.cell.interval.left.val, c.leftEndpoint)⟩
    else if c.cell.mass i ≤ amount then
      (taggedParentSplit i (amount - c.cell.mass i) cs).bind fun out =>
        .ret ⟨c :: out.left, out.right, some
          (out.endpoint.elim (c.cell.interval.right.val, c.rightEndpoint)
            (fun p => (2 + p.1, p.2)))⟩
    else
      (split i amount [c.cell]).bind fun out =>
        let left := out.1.map c.leftChild
        let right := out.2.map c.rightChild
        .ret ⟨left, right ++ cs, left.getLast?.map (fun p => (p.cell.interval.right.val, p.rightEndpoint))⟩

/-- Record the single geometric change and the corresponding original
parent endpoint, including the convention at chart seams. -/
inductive TaggedSplitShape : TaggedParentChart k → TaggedSplitResult k → Prop
  | nil : TaggedSplitShape [] ⟨[], [], none⟩
  | stop (c : TaggedParentCell k) (cs : TaggedParentChart k) :
      TaggedSplitShape (c :: cs) ⟨[], c :: cs, some (c.cell.interval.left.val, c.leftEndpoint)⟩
  | advance (c : TaggedParentCell k) {cs : TaggedParentChart k} {out : TaggedSplitResult k}
      (rest : TaggedSplitShape cs out) :
      TaggedSplitShape (c :: cs) ⟨c :: out.left, out.right, some
        (out.endpoint.elim (c.cell.interval.right.val, c.rightEndpoint) (fun p => (2 + p.1, p.2)))⟩
  | within (c : TaggedParentCell k) (l r : Cell k) (cs : TaggedParentChart k)
      (left : l.interval.left = c.cell.interval.left)
      (middle : l.interval.right = r.interval.left)
      (right : r.interval.right = c.cell.interval.right)
      (values : ∀ j, l.mass j + r.mass j = c.cell.mass j) :
      TaggedSplitShape (c :: cs) ⟨[c.leftChild l], c.rightChild r :: cs,
        some (l.interval.right.val, (c.leftChild l).rightEndpoint)⟩

structure TaggedSplitPost (v : Fin k → Valuation) (i : Fin k) (amount : ℝ)
    (C : TaggedParentChart k) (out : TaggedSplitResult k) : Prop where
  physical : spec v i amount (taggedCells C) (taggedCells out.left, taggedCells out.right)
  left : out.left.Correct v
  right : out.right.Correct v
  endpoint_exists : C ≠ [] → out.endpoint.isSome
  endpoint_correct : ∀ x p, out.endpoint = some (x, p) →
    x ∈ Set.Icc (0 : ℝ) (2 * (C.length : ℝ)) ∧
    p.Correct v ∧ ∀ j, chartPrefix (v j) (taggedCells C) x = total j (taggedCells out.left)
  shape : TaggedSplitShape C out

theorem chartPrefix_first_point (v : Valuation) (c : Cell k) (C : List (Cell k))
    (y : UnitPoint) (lo : c.interval.left.val ≤ y.val) (hi : y.val ≤ c.interval.right.val) :
    chartPrefix v (c :: C) y.val = v.mass c.interval.left y := by
  have small : y.val < 2 := y.property.2.trans_lt (by norm_num)
  rw [chartPrefix, if_pos small]
  have same : boundedPoint c.interval y.val = y := by
    apply Subtype.ext
    change max c.interval.left.val (min y.val c.interval.right.val) = y.val
    rw [min_eq_left hi, max_eq_right lo]
  rw [same]

theorem chartPrefix_next_slot (v : Valuation) (c : Cell k) (C : List (Cell k))
    (x : ℝ) (hx : 0 ≤ x) :
    chartPrefix v (c :: C) (2 + x) = c.interval.value v + chartPrefix v C x := by
  rw [chartPrefix, if_neg (by linarith only [hx]), add_sub_cancel_left]

private theorem single_interior_shape {c : Component} {L R : List Component}
    (cut : Split [c] L R) (left : L ≠ []) (right : R ≠ []) :
    ∃ (y : UnitPoint) (lo : c.left.val ≤ y.val) (hi : y.val ≤ c.right.val),
      L = [⟨c.left, y, lo⟩] ∧ R = [⟨y, c.right, hi⟩] := by
  cases cut with
  | start => contradiction
  | head c cut =>
    cases cut
    contradiction
  | inside c y lo hi tail => exact ⟨y, lo, hi, rfl, rfl⟩

private theorem taggedParentSplit_interior (v : Fin k → Valuation) (i : Fin k) (amount : ℝ)
    (c : TaggedParentCell k) (cs : TaggedParentChart k) (known : TaggedParentChart.Correct v (c :: cs))
    (hlo : 0 < amount) (hhi : amount < c.cell.mass i) :
    Dialogue.Checked v (TaggedSplitPost v i amount (c :: cs)) (k + 1)
      (taggedParentSplit i amount (c :: cs)) := by
  have hc := known c (by simp)
  have cSound : Sound v [c.cell] := by
    intro p hp j
    obtain rfl := List.mem_singleton.mp hp
    exact hc.2.1 j
  have check := split_checked v i amount [c.cell] cSound hlo.le (by simpa [total] using hhi.le)
  have zeroBranch := not_le.mpr hlo
  have fullBranch := not_le.mpr hhi
  rw [taggedParentSplit, if_neg zeroBranch, if_neg fullBranch]
  simpa only [Nat.add_zero] using check.bind (n := 0)
    (fun out =>
      let left := out.1.map c.leftChild
      let right := out.2.map c.rightChild
      .ret ⟨left, right ++ cs, left.getLast?.map (fun p => (p.cell.interval.right.val, p.rightEndpoint))⟩)
    (p' := TaggedSplitPost v i amount (c :: cs))
    (fun out cert => .ret (by
      obtain ⟨L, R⟩ := out
      have hL : L.map Cell.interval ≠ [] := by
        intro h
        have eq := List.map_eq_nil_iff.mp h
        have value := cert.2.2.2.1
        simp [eq, total] at value
        linarith only [hlo, value]
      have hR : R.map Cell.interval ≠ [] := by
        intro h
        have eq := List.map_eq_nil_iff.mp h
        have value := cert.2.2.2.1
        have balance := cert.2.2.2.2 i
        simp [eq, total] at balance
        change total i L = amount at value
        change (L.map fun p => p.mass i).sum = c.cell.mass i at balance
        change (L.map fun p => p.mass i).sum = amount at value
        linarith only [value, balance, hhi]
      obtain ⟨y, ylo, yhi, ls, rs⟩ := single_interior_shape cert.2.2.1 hL hR
      obtain ⟨l, hl, le⟩ := List.map_eq_singleton_iff.mp ls
      obtain ⟨r, hr, re⟩ := List.map_eq_singleton_iff.mp rs
      change L = [l] at hl
      change R = [r] at hr
      subst L
      subst R
      have lt : (c.leftChild l).Correct v := TaggedParentCell.leftChild_correct hc (fun j => cert.1 l (by simp) j)
        (by rw [le]) (by rw [le]; exact yhi)
      have rt : (c.rightChild r).Correct v := TaggedParentCell.rightChild_correct hc (fun j => cert.2.1 r (by simp) j)
        (by rw [re]; exact ylo) (by rw [re])
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · change spec v i amount (c.cell :: taggedCells cs) ([l], r :: taggedCells cs)
        refine ⟨cert.1, ?_, ?_, cert.2.2.2.1, ?_⟩
        · intro p hp j
          rcases List.mem_cons.mp hp with same | tail
          · subst p
            exact rt.2.1 j
          · exact TaggedParentChart.sound (fun p hp => known p (List.mem_cons_of_mem _ hp)) p tail j
        · change Split (c.cell.interval :: (taggedCells cs).map Cell.interval)
            [l.interval] (r.interval :: (taggedCells cs).map Cell.interval)
          rw [le, re]
          exact .inside _ y ylo yhi _
        · intro j
          have h := cert.2.2.2.2 j
          simp only [total, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at h ⊢
          linarith only [h]
      · intro p present
        have same : p = c.leftChild l := by simpa using present
        exact same ▸ lt
      · intro p present
        rcases List.mem_cons.mp present with same | tail
        · exact same ▸ rt
        · exact known p (List.mem_cons_of_mem _ tail)
      · intro _
        rfl
      · intro x p eq
        change some (l.interval.right.val, (c.leftChild l).rightEndpoint) = some (x, p) at eq
        cases eq
        refine ⟨⟨l.interval.right.property.1, ?_⟩, TaggedParentCell.rightEndpoint_correct lt, ?_⟩
        · have h := l.interval.right.property.2
          simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
          linarith [Nat.cast_nonneg (α := ℝ) cs.length]
        · intro j
          change chartPrefix (v j) (c.cell :: taggedCells cs) l.interval.right.val = total j [l]
          rw [show l.interval.right = y by rw [le]]
          rw [chartPrefix_first_point _ _ _ y ylo yhi]
          have value := lt.2.1 j
          change l.mass j = (l.interval).value (v j) at value
          rw [le] at value
          simpa [total, Component.value] using value.symm
      · refine .within c l r cs (by rw [le]) (by rw [le, re]) (by rw [re]) ?_
        intro j
        simpa [total] using cert.2.2.2.2 j))

theorem taggedParentSplit_checked (v : Fin k → Valuation) (i : Fin k) (amount : ℝ)
    (C : TaggedParentChart k) (known : C.Correct v) (low : 0 ≤ amount)
    (high : amount ≤ total i (taggedCells C)) :
    Dialogue.Checked v (TaggedSplitPost v i amount C) (k + 1) (taggedParentSplit i amount C) := by
  induction C generalizing amount with
  | nil =>
    have zero : amount = 0 := le_antisymm (by simpa [taggedCells, total] using high) low
    subst amount
    apply Dialogue.Checked.ret
    refine ⟨?_, by simp [TaggedParentChart.Correct], by simp [TaggedParentChart.Correct],
      by simp, by simp, .nil⟩
    exact ⟨by simp [taggedCells, Sound], by simp [taggedCells, Sound], .start _, rfl,
      fun j => by simp [taggedCells, total]⟩
  | cons c cs ih =>
    have hc := known c (by simp)
    have rest : TaggedParentChart.Correct v cs := fun t ht => known t (List.mem_cons_of_mem _ ht)
    by_cases zero : amount ≤ 0
    · rw [taggedParentSplit, if_pos zero]
      have own : total i (taggedCells []) = amount := by simpa [taggedCells, total] using (le_antisymm zero low).symm
      apply Dialogue.Checked.ret
      refine ⟨⟨by simp [taggedCells, Sound], TaggedParentChart.sound known, .start _, own,
          fun j => by simp [taggedCells, total]⟩, by simp [TaggedParentChart.Correct], known, fun _ => rfl, ?_,
          .stop c cs⟩
      intro x p eq
      change some (c.cell.interval.left.val, c.leftEndpoint) = some (x, p) at eq
      cases eq
      refine ⟨⟨c.cell.interval.left.property.1, ?_⟩, TaggedParentCell.leftEndpoint_correct hc, ?_⟩
      · simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
        linarith [Nat.cast_nonneg (α := ℝ) cs.length, c.cell.interval.left.property.2]
      · intro j
        change chartPrefix (v j) (c.cell :: taggedCells cs) c.cell.interval.left.val = 0
        rw [chartPrefix_first_point _ _ _ _ le_rfl c.cell.interval.order]
        simp
    by_cases full : c.cell.mass i ≤ amount
    · rw [taggedParentSplit, if_neg zero, if_pos full]
      have ub : amount - c.cell.mass i ≤ total i (taggedCells cs) := by
        change amount ≤ c.cell.mass i + total i (taggedCells cs) at high
        linarith only [high]
      have next := ih (amount - c.cell.mass i) rest (sub_nonneg.mpr full) ub
      simpa only [Nat.add_zero] using next.bind (n := 0)
        (fun out => .ret ⟨c :: out.left, out.right, some
          (out.endpoint.elim (c.cell.interval.right.val, c.rightEndpoint)
            (fun p => (2 + p.1, p.2)))⟩)
        (p' := TaggedSplitPost v i amount (c :: cs))
        (fun out certified => .ret (by
          have leftGood : TaggedParentChart.Correct v (c :: out.left) := by
            intro q hq
            rcases List.mem_cons.mp hq with rfl | tail
            · exact hc
            · exact certified.left q tail
          refine ⟨?_, leftGood, certified.right, fun _ => rfl, ?_, .advance c certified.shape⟩
          · refine ⟨TaggedParentChart.sound leftGood, certified.physical.2.1, ?_, ?_, ?_⟩
            · exact .head _ certified.physical.2.2.1
            · change c.cell.mass i + total i (taggedCells out.left) = amount
              linarith only [certified.physical.2.2.2.1]
            · intro j
              change c.cell.mass j + total j (taggedCells out.left) + total j (taggedCells out.right) =
                c.cell.mass j + total j (taggedCells cs)
              linarith only [certified.physical.2.2.2.2 j]
          · intro x p eq
            cases hEnd : out.endpoint with
            | none =>
              have tailEmpty : cs = [] := by
                by_contra h
                have pos := certified.endpoint_exists h
                rw [hEnd] at pos
                exact Bool.noConfusion pos
              change some (out.endpoint.elim (c.cell.interval.right.val, c.rightEndpoint)
                (fun p => (2 + p.1, p.2))) = some (x, p) at eq
              rw [hEnd] at eq
              cases eq
              refine ⟨⟨c.cell.interval.right.property.1, ?_⟩, TaggedParentCell.rightEndpoint_correct hc, ?_⟩
              · simp only [tailEmpty, List.length_singleton, Nat.cast_one]
                linarith [c.cell.interval.right.property.2]
              · intro j
                have noValue : total j (taggedCells out.left) = 0 := by
                  have add := certified.physical.2.2.2.2 j
                  simp only [tailEmpty, taggedCells, List.map_nil, total, List.sum_nil] at add
                  change total j (taggedCells out.left) + total j (taggedCells out.right) = 0 at add
                  have nL := total_nonneg v _ certified.physical.1 j
                  have nR := total_nonneg v _ certified.physical.2.1 j
                  linarith only [add, nL, nR]
                change chartPrefix (v j) (c.cell :: taggedCells cs) c.cell.interval.right.val =
                  c.cell.mass j + total j (taggedCells out.left)
                rw [chartPrefix_first_point _ _ _ _ c.cell.interval.order le_rfl, noValue, add_zero, hc.2.1]
                rfl
            | some marked =>
              obtain ⟨u, endpoint⟩ := marked
              have observed := certified.endpoint_correct u endpoint hEnd
              change some (out.endpoint.elim (c.cell.interval.right.val, c.rightEndpoint)
                (fun p => (2 + p.1, p.2))) = some (x, p) at eq
              rw [hEnd] at eq
              cases eq
              refine ⟨⟨by linarith [observed.1.1], ?_⟩, observed.2.1, ?_⟩
              · simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
                linarith [observed.1.2]
              · intro j
                change chartPrefix (v j) (c.cell :: taggedCells cs) (2 + u) =
                  c.cell.mass j + total j (taggedCells out.left)
                rw [chartPrefix_next_slot _ _ _ _ observed.1.1, observed.2.2 j, hc.2.1]))
    · exact taggedParentSplit_interior v i amount c cs known (lt_of_not_ge zero) (lt_of_not_ge full)

private def tagParentFrom (parent earlier : List (Cell k)) :
    List (Cell k) → TaggedParentChart k
  | [] => []
  | c :: cs => ⟨c, parent, earlier.length, fun i => total i earlier⟩ ::
      tagParentFrom parent (earlier ++ [c]) cs

def tagWholeParent (C : List (Cell k)) : TaggedParentChart k := tagParentFrom C [] C

private theorem taggedCells_tagParentFrom (parent earlier cells : List (Cell k)) :
    taggedCells (tagParentFrom parent earlier cells) = cells := by
  induction cells generalizing earlier with
  | nil => rfl
  | cons c cs ih =>
    change c :: taggedCells (tagParentFrom parent (earlier ++ [c]) cs) = c :: cs
    rw [ih]

@[simp] theorem taggedCells_tagWholeParent (C : List (Cell k)) :
    taggedCells (tagWholeParent C) = C := taggedCells_tagParentFrom C [] C

private theorem tagParentFrom_getElem? (parent earlier C : List (Cell k)) {j : ℕ} {c : Cell k}
    (known : C[j]? = some c) : (tagParentFrom parent earlier C)[j]? =
      some ⟨c, parent, earlier.length + j, fun i => total i (earlier ++ C.take j)⟩ := by
  induction C generalizing earlier j with
  | nil => simp at known
  | cons a cs ih =>
    cases j with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at known
      subst c
      simp [tagParentFrom]
    | succ j =>
      have tail : cs[j]? = some c := by simpa only [List.getElem?_cons_succ] using known
      rw [tagParentFrom, List.getElem?_cons_succ, ih (earlier ++ [a]) tail]
      simp [List.append_assoc, Nat.add_assoc, Nat.add_left_comm] <;> omega

theorem tagWholeParent_getElem? (C : List (Cell k)) {j : ℕ} {c : Cell k} (known : C[j]? = some c) :
    (tagWholeParent C)[j]? = some ⟨c, C, j, fun i => total i (C.take j)⟩ := by
  simpa only [tagWholeParent, List.length_nil, Nat.zero_add, List.nil_append] using
    tagParentFrom_getElem? C [] C known

theorem chartPrefix_skip (v : Fin k → Valuation) (i : Fin k) (earlier later : List (Cell k))
    (sound : Sound v earlier) (x : ℝ) (hx : 0 ≤ x) :
    chartPrefix (v i) (earlier ++ later) (2 * (earlier.length : ℝ) + x) =
      total i earlier + chartPrefix (v i) later x := by
  induction earlier with
  | nil => simp [total]
  | cons c cs ih =>
    have coord : 2 * ((c :: cs).length : ℝ) + x = 2 + (2 * (cs.length : ℝ) + x) := by
      simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
      ring
    rw [coord, List.cons_append, chartPrefix_next_slot _ _ _ _ (by positivity), ih]
    · change c.interval.value (v i) + (total i cs + chartPrefix (v i) later x) =
        (c.mass i + total i cs) + chartPrefix (v i) later x
      rw [sound c (by simp), add_assoc]
    · exact fun c hc j => sound c (List.mem_cons_of_mem _ hc) j

private theorem tagParentFrom_checked (v : Fin k → Valuation) (parent earlier cells : List (Cell k))
    (sound : Sound v parent) (eq : parent = earlier ++ cells) :
    TaggedParentChart.Correct v (tagParentFrom parent earlier cells) := by
  induction cells generalizing earlier with
  | nil => simp [TaggedParentChart.Correct, tagParentFrom]
  | cons c cs ih =>
    intro p hp
    rw [tagParentFrom, List.mem_cons] at hp
    rcases hp with h | h
    · subst p
      have cSound := sound c (eq ▸ List.mem_append_right _ (by simp))
      have earlierSound : Sound v earlier := fun c hc i => sound c (eq ▸ List.mem_append_left _ hc) i
      refine ⟨sound, cSound, ?_⟩
      intro y lo hi i
      change chartPrefix (v i) parent (2 * (earlier.length : ℝ) + y.val) =
        total i earlier + (v i).mass c.interval.left y
      rw [eq, chartPrefix_skip v i earlier _ earlierSound _ y.property.1,
        chartPrefix_first_point _ _ _ _ lo hi]
    · exact ih (earlier ++ [c]) (by simpa [List.append_assoc] using eq) p h

theorem tagWholeParent_checked (v : Fin k → Valuation) (C : List (Cell k)) (sound : Sound v C) :
    (tagWholeParent C).Correct v :=
  tagParentFrom_checked v C [] C sound rfl

end
end Cake.Cubic
