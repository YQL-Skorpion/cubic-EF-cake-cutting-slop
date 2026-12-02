import Cake.NearCubic.RecordedCut
import Cake.NearCubic.ChartGeometry
import Cake.NearCubic.ExchangeMint

/-! Reify the minted slots as actual physical parents from cached endpoint
readings. Processing cuts from right to left preserves all earlier chart
coordinates. No further queries are needed. -/
namespace Cake.NearCubic.Parking
open Physical Slots
noncomputable section
variable {n : ℕ}

abbrev Bound (n : ℕ) := ℝ × (Fin n → ℝ)
abbrev Parent (n : ℕ) := List (Cell n)

def carve (C : Parent n) : List (Bound n) → Parent n × List (Parent n)
  | [] => (C,[])
  | (x,vs)::xs =>
    let suffix := carve C xs
    let cut := recordedCut suffix.1 x vs
    (cut.1,cut.2::suffix.2)

def Cached (v : Fin n → Valuation) (C : Parent n) (xs : List (Bound n)) : Prop :=
  (∀ z∈xs, ∀ i, z.2 i = chartPrefix (v i) C z.1) ∧ xs.Pairwise (fun a b => a.1 ≤ b.1)

private theorem tail_cached {v : Fin n → Valuation} {C : Parent n} {a xs}
    (h : Cached v C (a::xs)) : Cached v C xs :=
  ⟨fun z hz => h.1 z (List.mem_cons_of_mem _ hz),(List.pairwise_cons.mp h.2).2⟩

theorem carve_earlier (v : Valuation) (C : Parent n) (xs : List (Bound n)) (x : ℝ)
    (small : ∀ a∈xs, x≤a.1) : chartPrefix v (carve C xs).1 x = chartPrefix v C x := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp only [carve]
    rw [recordedCut_earlier _ _ _ (small a (by simp))]
    exact ih (fun z hz => small z (List.mem_cons_of_mem _ hz))

inductive Carved (v : Fin n → Valuation) (C : Parent n) :
    List (Bound n) → Parent n × List (Parent n) → Prop where
  | nil (ledger : Sound v C) : Carved v C [] (C,[])
  | add {x vs xs left later P Q}
      (previous : Carved v C xs (left,later)) (divide : Boundary v left x (P,Q))
      (reading : ∀ i, total i P = vs i) : Carved v C ((x,vs)::xs) (P,Q::later)

theorem Carved.first_sound {v : Fin n → Valuation} {C xs z} (h : Carved v C xs z) : Sound v z.1 := by
  cases h with
  | nil good => exact good
  | add _ split _ => exact split.1

theorem carve_checked (v : Fin n → Valuation) (C : Parent n) (sound : Sound v C) (xs : List (Bound n))
    (cached : Cached v C xs) : Carved v C xs (carve C xs) := by
  induction xs with
  | nil => exact .nil sound
  | cons a xs ih =>
    have prev := ih (tail_cached cached)
    have eq (i : Fin n) := carve_earlier (v i) C xs a.1 (List.pairwise_cons.mp cached.2).1
    have values (i : Fin n) : a.2 i=chartPrefix (v i) (carve C xs).1 a.1 :=
      (cached.1 a (by simp) i).trans (eq i).symm
    have cut := recordedCut_boundary v (carve C xs).1 prev.first_sound a.1 a.2 values
    exact .add prev cut (fun i => (cut.2.2.2 i).1.trans (values i).symm)

theorem Carved.all_sound {v : Fin n → Valuation} {C xs z} (h : Carved v C xs z) :
    ∀ p ∈ z.1::z.2, Sound v p := by
  induction h with
  | nil good => simpa using good
  | add _ cut _ ih =>
    intro p hp
    rcases List.mem_cons.mp hp with rfl|other
    · exact cut.1
    rcases List.mem_cons.mp other with rfl|tail
    · exact cut.2.1
    · exact ih _ (List.mem_cons_of_mem _ tail)

theorem Carved.conserves {A : Type*} [AddCommMonoid A] {v : Fin n → Valuation} {C xs z}
    (h : Carved v C xs z) (w : Content A) : ((z.1::z.2).map w.cells).sum = w.cells C := by
  induction h with
  | nil => simp
  | add _ cut _ ih =>
    simp only [List.map_cons,List.sum_cons] at ih ⊢
    rw [←add_assoc,cut.conserves]; exact ih

def boundsOf (ss : List (Slots.Slice n)) : List (Bound n) := ss.map (fun s => (s.right,s.next))

private theorem minted_after {val F} {x prev} {ss : List (Slots.Slice n)} (h : Minted val F x prev ss) :
    ∀ s∈ss, x < s.right := by
  induction h with
  | nil => simp
  | cons lt _ _ _ _ _ ih =>
    intro s hs
    rcases List.mem_cons.mp hs with rfl|tail
    · exact lt
    · exact lt.trans (ih s tail)

theorem minted_cache (v : Fin n → Valuation) (C : Parent n) {F x prev ss}
    (h : Minted (fun i => chartPrefix (v i) C) F x prev ss) : Cached v C (boundsOf ss) := by
  induction h with
  | nil => exact ⟨by simp [boundsOf],.nil⟩
  | cons strict sound cap nn wins tail ih =>
    constructor
    · intro z hs
      rcases List.mem_cons.mp hs with rfl|later
      · exact sound
      · exact ih.1 _ later
    · apply List.pairwise_cons.mpr
      refine ⟨?_,ih.2⟩
      rintro z hz
      obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hz
      exact (minted_after tail s hs).le

/-- Numerical profile of the carved intervals, including the final residue.
Adjacent cumulative readings share their boundary, so the mass of a slot is
exactly the difference of consecutive readings. -/
def differences (i : Fin n) (last : ℝ) : List (Bound n) → ℝ → List ℝ
  | [],prev => [last-prev]
  | z::zs,prev => (z.2 i-prev)::differences i last zs (z.2 i)

theorem Carved.values {v : Fin n → Valuation} {C xs z}
    (h : Carved v C xs z) (i : Fin n) (prev : ℝ) :
    (total i z.1-prev)::(z.2.map (total i)) = differences i (total i C) xs prev := by
  induction h generalizing prev with
  | nil => rfl
  | @add x vs xs left later P Q old cut reading ih =>
    change (total i P-prev)::total i Q::later.map (total i) =
      (vs i-prev)::differences i (total i C) xs (vs i)
    rw [reading,←ih (vs i)]
    have both := (cut.2.2.2 i).2
    change total i P+total i Q=total i left at both
    rw [reading] at both
    simp only [List.cons.injEq,true_and,and_true]; linarith

def parents (C : Parent n) (ss : List (Slots.Slice n)) : List (Parent n) :=
  let out := carve C (boundsOf ss)
  out.1::out.2

private theorem mint_differences {value : Fin n → ℝ → ℝ} {F x prev ss}
    (h : Minted value F x prev ss) (i : Fin n) (last : ℝ) :
    differences i last (boundsOf ss) (prev i) =
      (ss.map (fun s => s.next i-s.prev i)) ++ [last-finalRead prev ss i] := by
  induction h with
  | nil => rfl
  | cons _ _ _ _ _ _ ih =>
    simp only [boundsOf,List.map_cons,differences,finalRead,List.cons_append]
    exact congrArg (List.cons _) ih

/-- All slot ledgers, including the uncropped residue, agree with the
actually reported prefix readings. The family partitions every physical
point and conserves every external observer's additive measurement. -/
theorem physical_parents (v : Fin n → Valuation) (C : Parent n) (ledger : Sound v C)
    {F x ss} (h : Minted (fun i => chartPrefix (v i) C) F x (fun _ => 0) ss) :
    (∀ p ∈ parents C ss, Sound v p) ∧
    (∀ i, (parents C ss).map (total i) =
      (ss.map (fun s => s.next i-s.prev i)) ++ [total i C-finalRead (fun _ => 0) ss i]) ∧
    ∀ (A : Type) (_ : AddCommMonoid A) (w : Content A),
      ((parents C ss).map w.cells).sum = w.cells C := by
  have built := carve_checked v C ledger _ (minted_cache v C h)
  refine ⟨built.all_sound,?_,fun _ _ _ => built.conserves _⟩
  intro i
  have eq := (built.values i 0).trans (mint_differences h i (total i C))
  simpa only [parents,List.map_cons,sub_zero] using eq

end
end Cake.NearCubic.Parking
