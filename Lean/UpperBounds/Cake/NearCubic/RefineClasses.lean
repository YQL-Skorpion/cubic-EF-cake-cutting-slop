import Cake.NearCubic.Financing

/-! Query-free class refinement on an already measured table. Each retained
test both certifies a gap and strictly increases the number of nonempty
classes. The search returns close rows or triggers a doubling restart. -/
namespace Cake.NearCubic.Rounding
open Finset
noncomputable section
open Classical
variable {n d : ℕ}

abbrev Signature (n : ℕ) := Fin n → List Bool

def classes (s : Signature n) : Finset (List Bool) := univ.image s

theorem classes_le (s : Signature n) : (classes s).card ≤ n := by
  simpa [classes] using (Finset.card_image_le (f := s) (s := univ))

structure GapTest (value : Fin n → Fin d → ℝ) (margin : ℝ) where
  cell : Fin d
  center : ℝ
  separates : ∀ i, margin ≤ |value i cell - center|

def GapTest.extend {value : Fin n → Fin d → ℝ} {g : ℝ} (t : GapTest value g)
    (s : Signature n) : Signature n := fun i => decide (t.center < value i t.cell) :: s i

theorem grows {s : Signature n} (b : Fin n → Bool) {i j : Fin n} (same : s i = s j)
    (diff : b i ≠ b j) :
    (classes s).card < (classes (fun i => b i :: s i)).card := by
  let new := classes (fun i => b i :: s i)
  have imageTail : new.image List.tail = classes s := by
    ext l; simp [new,classes,Finset.mem_image]
  have notinj : ¬ Set.InjOn List.tail (new : Set (List Bool)) := by
    intro h
    have a : b i :: s i ∈ new := mem_image_of_mem _ (mem_univ i)
    have b' : b j :: s j ∈ new := mem_image_of_mem _ (mem_univ j)
    have eq := h a b' same
    exact diff (List.cons.inj eq).1
  have h := card_image_le (s := new) (f := List.tail)
  have strict := lt_of_le_of_ne h (fun eq => notinj (card_image_iff.mp eq))
  simpa [imageTail,new] using strict

/-- The log of tests records which measured cells and thresholds supplied
all refinements, including those performed before a restart. -/
inductive Tested (value : Fin n → Fin d → ℝ) (margin : ℝ) :
    Signature n → Signature n → List (GapTest value margin) → Prop where
  | nil (s) : Tested value margin s s []
  | cons {s e rest} (t : GapTest value margin)
      (grows : (classes s).card < (classes (t.extend s)).card)
      (tail : Tested value margin (t.extend s) e rest) : Tested value margin s e (t :: rest)

theorem Tested.length {value : Fin n → Fin d → ℝ} {margin : ℝ} {s e logs}
    (t : Tested value margin s e logs) : logs.length + (classes s).card ≤ (classes e).card := by
  induction t with
  | nil => simp
  | cons _ growth _ ih => simp only [List.length_cons]; omega

def Close (s : Signature n) (value : Fin n → Fin d → ℝ) (ξ : ℝ) : Prop :=
  ∀ i j, s i = s j → ∀ a, |value i a - value j a| ≤ ξ

/-- If similar rows disagree on a free cell then there is a numerical test
separating them, with a blank interval around its threshold. -/
theorem improve {s : Signature n} (value : Fin n → Fin d → ℝ) {g ξ : ℝ}
    (positive : 0 < g) (scale : (2*(n:ℝ)+2)*g ≤ ξ) (bad : ¬ Close s value ξ) :
    ∃ t : GapTest value g, (classes s).card < (classes (t.extend s)).card := by
  unfold Close at bad
  push Not at bad
  obtain ⟨i,j,same,a,diff⟩ := bad
  have sep {i j : Fin n} (same : s i = s j) (dist : ξ < value j a - value i a) :
      ∃ t : GapTest value g, (classes s).card < (classes (t.extend s)).card := by
    obtain ⟨m,lo,hi,clear⟩ := Financing.clear_threshold (fun h => value h a) (a := value i a + g) positive
    simp only [Fintype.card_fin] at hi
    have left : ¬m < value i a := by linarith
    have right : m < value j a := by linarith
    let t : GapTest value g := ⟨a,m,clear⟩
    refine ⟨t,grows _ same ?_⟩
    simp [t,left,right]
  rcases lt_abs.mp diff with h | h
  · exact sep same.symm h
  · exact sep same (by linarith)

theorem refine_or_double (value : Fin n → Fin d → ℝ) (s : Signature n) (t : ℕ) {g ξ : ℝ}
    (pos : 0 < g) (scale : (2*(n:ℝ)+2)*g ≤ ξ) :
    ∃ (e : Signature n) (logs : List (GapTest value g)), Tested value g s e logs ∧
      (2*t ≤ (classes e).card ∨ (classes e).card < 2*t ∧ Close e value ξ) := by
  by_cases done : 2*t ≤ (classes s).card
  · exact ⟨s,[],.nil s,.inl done⟩
  by_cases close : Close s value ξ
  · exact ⟨s,[],.nil s,.inr ⟨lt_of_not_ge done,close⟩⟩
  obtain ⟨test,growth⟩ := improve value pos scale close
  obtain ⟨e,log,verified,answer⟩ := refine_or_double value (test.extend s) t pos scale
  exact ⟨e,test::log,.cons test growth verified,answer⟩
termination_by n - (classes s).card
decreasing_by have := classes_le (test.extend s); omega

end
end Cake.NearCubic.Rounding
