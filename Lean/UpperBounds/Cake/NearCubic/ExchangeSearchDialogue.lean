import Cake.NearCubic.ExchangeSearch
import Cake.NearCubic.ExchangeMint

/-! Adaptive scalar implementation of the weighted threshold search. The live
set uses distinct `(buyer,target)` pairs so equal targets appear only once per
buyer. Retained targets may be queried again with different legal answers. -/
namespace Cake.NearCubic.Slots
open Physical Dialogue Finset
open Classical
noncomputable section
variable {n : ℕ}

abbrev Target (n : ℕ) := Fin n × ℝ
def targetRow (T : Finset (Target n)) (i : Fin n) := T.filter fun a => a.1 = i
def midId (T : Finset (Target n)) (h : T.Nonempty) := rowMedians T Prod.fst Prod.snd h

theorem mid_in_row (T : Finset (Target n)) (h : T.Nonempty) {i : Fin n}
    (live : (targetRow T i).Nonempty) : midId T h i ∈ targetRow T i := by
  unfold midId rowMedians
  dsimp only
  split
  next hl => exact mem_filter.mpr (mem_filter.mp (median_exists _ Prod.snd hl).choose_spec.1)
  next no =>
    obtain ⟨a,ha⟩ := live
    exact (no ⟨a,mem_filter.mpr (mem_filter.mp ha)⟩).elim

def midQueries (C : List (Cell n)) (T : Finset (Target n)) (h : T.Nonempty) (i : Fin n) :
    Dialogue (Fin n) ℝ :=
  if (targetRow T i).Nonempty then mark i C (midId T h i).2 else .ret 0

def discardId (T : Finset (Target n)) (h : T.Nonempty) (xs : Fin n → ℝ)
    (pivot : ℝ) (side : Bool) (a : Target n) : Prop :=
  if side then xs a.1 ≤ pivot ∧ a.2 ≤ (midId T h a.1).2
  else pivot ≤ xs a.1 ∧ (midId T h a.1).2 ≤ a.2

/-- None signals success. A true or false reply discards the lower or upper
candidate portion, respectively. No valuation occurs as a program input. -/
def markSearch (C : List (Cell n)) (classify : (Fin n → ℝ) → Option Bool) :
    ℕ → Finset (Target n) → Dialogue (Fin n) (ℝ × (Fin n → ℝ))
  | 0,_ => .ret (0,fun _ => 0)
  | m+1,T =>
    if h : T.Nonempty then
      (gather n (midQueries C T h)).bind fun xs =>
      let p := weightedPivot T Prod.fst h xs
      let x := xs p.1
      (gather n (fun i => readPrefix i C x)).bind fun values =>
      match classify values with
      | none => .ret (x,values)
      | some side => markSearch C classify m (T.filter fun a => ¬discardId T h xs x side a)
    else .ret (0,fun _ => 0)

private theorem checked_exists {ι X : Type*} (v : ι → Valuation) {P : X → Prop}
    {k : ℕ} {d : Dialogue ι X} (h : Checked v P k d) : ∃ x, P x := by
  induction h with
  | ret h => exact ⟨_,h⟩
  | @ask _ q _ _ ih =>
    obtain ⟨r,hr⟩ := legalReply_total v q
    exact ih r hr

/-- Cubing turns one three-quarter reduction into at least one binary
logarithm unit, avoiding any run-time divisions or logarithmic estimates. -/
private theorem log_drops {small large : ℕ} (hs : 0 < small) (drop : 4*small ≤ 3*large) :
    (small^3).log2+1 ≤ (large^3).log2 := by
  have hl : 0 < large := by omega
  have cube := Nat.pow_le_pow_left drop 3
  rw [mul_pow,mul_pow] at cube
  norm_num at cube
  have halve : 2*small^3 ≤ large^3 := by omega
  apply (Nat.le_log2 (by positivity : large^3 ≠ 0)).mpr
  rw [pow_succ]
  have base := Nat.log2_self_le (by positivity : small^3 ≠ 0)
  exact (Nat.mul_le_mul_right 2 base).trans (by omega)

def Represents (f : Fin n → ℝ → ℝ) (P : Finset (Target n)) (m : Target n → ℝ) : Prop :=
  ∀ a ∈ P, f a.1 (m a) = a.2

/-- Every possible completion of the retained positive target marks still
contains a witness. The universal quantifier makes this stable under any
future legal oracle answers, including changes on a plateau. -/
def ContainsAnswer (f : Fin n → ℝ → ℝ) (P T : Finset (Target n)) (answer : ℝ → Prop) : Prop :=
  ∀ m, Represents f P m → ∃ a ∈ T, answer (m a)

private theorem ordered_marks {f : Fin n → ℝ → ℝ} (mon : ∀ i, Monotone (f i))
    {P T : Finset (Target n)} (sub : T ⊆ P) {atMark : Target n → ℝ} (rep : Represents f P atMark)
    (a : Target n) (ha : a ∈ T) (b : Target n) (hb : b ∈ T) (own : a.1 = b.1) (le : a.2 ≤ b.2) :
    atMark a ≤ atMark b := by
  rcases le.eq_or_lt with eq|lt
  · rw [Prod.ext own eq]
  · by_contra! backwards
    have mis := mon a.1 backwards.le
    rw [rep _ (sub ha),own,rep _ (sub hb)] at mis
    linarith

/-- If some completion of the read middles produces a safe discarded set,
all subsequent completions on retained IDs are still admissible. -/
private theorem retain_completions {f : Fin n → ℝ → ℝ} {P T : Finset (Target n)}
    {answer : ℝ → Prop} (inv : ContainsAnswer f P T answer) (cut : Target n → Prop)
    {old : Target n → ℝ} (reps : Represents f P old) (away : ∀ a ∈ T, cut a → ¬answer (old a)) :
    ContainsAnswer f P (T.filter fun a => ¬cut a) answer := by
  intro future hfuture
  let blend := fun a => if cut a then old a else future a
  have ok : Represents f P blend := by
    intro a ha; by_cases d : cut a <;> simp [blend,d,reps _ ha,hfuture _ ha]
  obtain ⟨a,ha,w⟩ := inv blend ok
  have keep : ¬cut a := by intro d; exact away a ha d (by simpa [blend,d] using w)
  exact ⟨a,mem_filter.mpr ⟨ha,keep⟩,by simpa [blend,keep] using w⟩

/-- Query-tree correctness for any measured monotone threshold test.
At most one cut and one evaluation per buyer are charged per iteration. -/
theorem markSearch_checked (v : Fin n → Valuation) (C : List (Cell n)) (hs : Sound v C)
    (classify : (Fin n → ℝ) → Option Bool) (answer : ℝ → Prop) (P : Finset (Target n))
    (fits : ∀ a ∈ P, 0 ≤ a.2 ∧ a.2 ≤ total a.1 C)
    (test : ∀ x, match classify (fun i => chartPrefix (v i) C x) with
      | none => answer x
      | some side => ∀ y, answer y → if side then x < y else y < x)
    (m : ℕ) (T : Finset (Target n)) (sub : T ⊆ P)
    (live : ContainsAnswer (fun i => chartPrefix (v i) C) P T answer)
    (fuel : (T.card^3).log2+1 ≤ m) :
    Checked v (fun out => answer out.1 ∧ (∀ i, out.2 i = chartPrefix (v i) C out.1) ∧
      ∃ a ∈ P, chartPrefix (v a.1) C out.1 = a.2)
      (2*n*m) (markSearch C classify m T) := by
  classical
  let f := fun i => chartPrefix (v i) C
  have canMark (a : Target n) (ha : a ∈ P) : ∃ x, f a.1 x = a.2 := by
    obtain ⟨x,_,rep⟩ := checked_exists v (mark_checked v a.1 C hs a.2 (fits _ ha).1 (fits _ ha).2)
    exact ⟨x,rep⟩
  let rep := fun a => if h : a ∈ P then (canMark a h).choose else 0
  have repOK : Represents f P rep := by
    intro a ha; simpa [rep,ha] using (canMark a ha).choose_spec
  induction m generalizing T with
  | zero => omega
  | succ m ih =>
    obtain ⟨a,ha,_⟩ := live rep repOK
    have pos : T.Nonempty := ⟨_,ha⟩
    have mid (i) (valid : (targetRow T i).Nonempty) :
        midId T pos i ∈ T ∧ (midId T pos i).1 = i := mem_filter.mp (mid_in_row T pos valid)
    let pre := fun i x => (targetRow T i).Nonempty → f i x = (midId T pos i).2
    have marks := gather_checked v n 1 (midQueries C T pos) pre (by
      intro i; unfold midQueries
      split
      next hn =>
        have ok := fits _ (sub (mid i hn).1)
        have hi := (mid i hn).2
        have cut := mark_checked v i C hs (midId T pos i).2 ok.1 (by simpa only [hi] using ok.2)
        exact checked_post cut (fun _ h _ => h.2)
      next no => exact .ret (fun h => (no h).elim))
    rw [show 2*n*(m+1) = n+(n+2*n*m) by ring]
    simp only [Nat.mul_one] at marks
    rw [markSearch,dif_pos pos]
    apply marks.bind
    intro xs hxs
    let p := weightedPivot T Prod.fst pos xs
    let x := xs p.1
    let chosen := fun a : Target n => if a = midId T pos a.1 then xs a.1 else rep a
    have selected (i) (hn : (targetRow T i).Nonempty) : xs i = chosen (midId T pos i) := by
      have hi := (mid i hn).2; simp [chosen,hi]
    have legal : Represents f P chosen := by
      intro a hp
      by_cases eq : a = midId T pos a.1
      · by_cases hn : (targetRow T a.1).Nonempty
        · simpa only [chosen,if_pos eq,← eq] using hxs a.1 hn
        · have : a ∈ T := eq ▸ (by
            unfold midId rowMedians
            dsimp only
            split
            next hh => exact (mem_filter.mp (median_exists _ Prod.snd hh).choose_spec.1).1
            next => exact pos.choose_spec)
          exact (hn ⟨a,mem_filter.mpr ⟨this,rfl⟩⟩).elim
      · simpa only [chosen,if_neg eq] using repOK a hp
    obtain ⟨p',hp,ep,both⟩ := weighted_pivot T Prod.fst Prod.snd chosen pos xs selected
      (ordered_marks (fun i => prefix_mono (v i) C) sub legal)
    subst p'
    have reads := gather_checked v n 1 (fun i => readPrefix i C x) _
      (fun i => readPrefix_checked v i C hs x)
    simp only [Nat.mul_one] at reads
    apply reads.bind
    intro vals hval
    have ev : vals = fun i => chartPrefix (v i) C x := funext hval
    have hx := test x
    rw [← ev] at hx
    cases decision : classify vals with
    | none =>
      apply Checked.ret
      have hn : (targetRow T p.1).Nonempty := ⟨p,mem_filter.mpr ⟨hp,rfl⟩⟩
      have mpos := mid p.1 hn
      refine ⟨by simpa only [decision] using hx,hval,midId T pos p.1,sub mpos.1,?_⟩
      change f _ x = _
      rw [mpos.2]
      exact hxs p.1 hn
    | some side =>
      let cut := discardId T pos xs x side
      let kept := T.filter fun a => ¬cut a
      have correctSide : ∀ y, answer y → if side then x < y else y < x := by simpa only [decision] using hx
      have lost : ∀ a ∈ T, cut a → ¬answer (chosen a) := by
        intro y hy gone ans
        have a := (both side).2 y hy gone
        have b := correctSide (chosen y) ans
        cases side <;> simp only [reduceCtorEq,if_false,if_true] at a b <;> exact (not_lt_of_ge a) b
      have cap : T.card ≤ 4*(T.filter cut).card := by
        apply (both side).1.trans_eq
        congr 2
        ext a
        simp only [mem_filter,cut,discardId,midId,x,p]
      have keep := retain_completions live cut legal lost
      have drop : 4*kept.card ≤ 3*T.card :=
        (shrink_candidates T cut (fun a => answer (chosen a)) cap lost).1
      have hn : 0 < kept.card := by
        obtain ⟨u,hu,_⟩ := keep rep repOK; exact card_pos.mpr ⟨u,hu⟩
      exact ih kept ((filter_subset _ _).trans sub) keep (by have h := log_drops hn drop; omega)

end
end Cake.NearCubic.Slots
