import Cake.NearCubic.Precompress
import Cake.NearCubic.RebuiltAtoms
import Cake.NearCubic.Restart

/-! # The restart builder as an actual scalar-query dialogue

Reread at most the two physical endpoints of each retained test in all positive
rows. Reconstruct the atomic ledger by subtraction, choose a feasible color
table from the recorded numbers, and sparsify it in every row before starting
the next attempt. The selection also handles arbitrary malformed transcripts. -/
namespace Cake.NearCubic.Rounding
noncomputable section
open Classical Finset Physical
open scoped BigOperators
variable {n d c : ℕ} [NeZero d] [NeZero c]

def endpoints (z : PhysicalTest n) : List UnitPoint :=
  match z.chart with
  | [] => []
  | t::_ => [t.interval.left,t.interval.right]

def testCoordinates (log : List (PhysicalTest n)) : List UnitPoint := log.flatMap endpoints

theorem testCoordinates_length (log : List (PhysicalTest n)) : (testCoordinates log).length ≤ 2*log.length := by
  induction log with
  | nil => simp [testCoordinates]
  | cons z tail ih =>
    have bound : (endpoints z).length ≤ 2 := by cases eq : z.chart <;> simp [endpoints,eq]
    change ((endpoints z) ++ testCoordinates tail).length ≤ _
    simp only [List.length_append,List.length_cons]; omega

def grantTable (D : Fin d → Cell n) (p : Plan d c) (i : Fin n) (j : Fin c) : ℝ :=
  ∑ a, p.rate a j*(D a).mass i

private def defaultPlan : Plan d c where
  rate _ j := if j=0 then 1 else 0
  nonneg _ _ := by split <;> norm_num
  total _ := by simp

private def choosePlan (D : Fin d → Cell n) (target : (Fin n → Fin c → ℝ) → Prop) : Plan d c :=
  if h : ∃ p : Plan d c, target (grantTable D p) then Classical.choose h else defaultPlan

/-- A request is a predicate on the queried numerical row/color table. It
contains no unqueried utility or protocol oracle. -/
abbrev Request (n c : ℕ) := ℕ → Signature n → List (PhysicalTest n) → (Fin n → Fin c → ℝ) → Prop

def groupBuilder (D : Fin d → Cell n) (want : Request n c) : Builder n c :=
  fun l sig log =>
    let marks := testCoordinates log
    (samples D marks).bind fun readings =>
      haveI : NeZero (addressCount D marks) := ⟨(expanded_positive marks (Nat.pos_of_ne_zero (NeZero.ne d))).ne'⟩
      let atoms := expanded D marks readings
      let p := choosePlan atoms (want l sig log)
      .ret (compressed p atoms (getPivot p (fun i a => (atoms a).mass i)))

/-- The desired numerical output need only be feasible on the *true* reconstructed
ledger. The procedure itself works from recorded entries only. -/
theorem groupBuilder_properties (v : Fin n → Valuation) (D : Fin d → Cell n) (want : Request n c)
    (l : ℕ) (sig : Signature n) (log : List (PhysicalTest n)) (sound : ∀ a, Sound v [D a])
    (disjoint : DisjointInteriors D) (cap : ∀ a i, (D a).mass i ≤ 1)
 :
    Dialogue.Checked v (fun s => s.sound v ∧ s.count ≤ n*c+1 ∧ s.cap n ∧ SingletonTests s ∧
      (∀ x, s.sheet (atPoint x) = ∑ a, (atPoint x).cells [D a]) ∧ ((∀ read : Fin (testCoordinates log).length → Fin n → ℝ,
      (∀ a, Sound v [expanded D (testCoordinates log) read a]) →
      ∃ p : Plan (addressCount D (testCoordinates log)) c,
        want l sig log (grantTable (expanded D (testCoordinates log) read) p)) → want l sig log s.value))
      (2*log.length*n) (groupBuilder D want l sig log) := by
  let marks := testCoordinates log
  have queries := (samples_checked v D marks sound disjoint).larger
    (Nat.mul_le_mul_right n (testCoordinates_length log))
  apply queries.bind (n := 0)
  intro read rec
  have valid := expanded_sound v D marks read sound rec
  let atoms := expanded D marks read
  haveI : NeZero (addressCount D marks) := ⟨(expanded_positive marks (Nat.pos_of_ne_zero (NeZero.ne d))).ne'⟩
  let p := choosePlan atoms (want l sig log)
  let u := getPivot p (fun i a => (atoms a).mass i)
  have ok (feasible : ∃ plan : Plan (addressCount D marks) c, want l sig log (grantTable atoms plan)) : want l sig log (grantTable atoms p) := by
    have ex := feasible
    dsimp [p,choosePlan]; rw [dif_pos ex]; exact Classical.choose_spec ex
  have cap' (q : Fin (addressCount D marks)) (i : Fin n) : (atoms q).mass i ≤ 1 := by
    let a := (locateAtom D marks q).1
    let comp := getPiece D marks (locateAtom D marks q)
    have mem : comp ∈ fragments marks (D a).interval := List.get_mem ..
    obtain ⟨lo,hi,_⟩ := fragments_inside marks _ _ mem
    have e := (v i).mass_add lo comp.order
    have f := (v i).mass_add (lo.trans comp.order) hi
    have old : (D a).mass i = (v i).mass (D a).interval.left (D a).interval.right :=
      sound a _ (by simp) i
    have new : (atoms q).mass i = (v i).mass comp.left comp.right := valid q _ (by simp [atoms]) i
    linarith [cap a i,(v i).mass_nonneg (D a).interval.left comp.left,
      (v i).mass_nonneg comp.right (D a).interval.right]
  apply Dialogue.Checked.ret
  refine ⟨compressed_sound p atoms u v valid,compressed_count p atoms u,compressed_cap p atoms u cap',
    compressed_single p atoms u,?_,?_⟩
  · exact fun x => (compressed_sheet p atoms u (atPoint x)).trans (expanded_content (atPoint x) D marks read)
  · intro feasible
    have eq : (compressed p atoms u).value = grantTable atoms p :=
      funext (fun i => funext (fun j => compressed_value p atoms u i j))
    rw [eq]; exact ok (feasible read valid)

theorem groupBuilder_checked (v : Fin n → Valuation) (D : Fin d → Cell n) (want : Request n c)
    (l : ℕ) (sig : Signature n) (log : List (PhysicalTest n)) (sound : ∀ a, Sound v [D a])
    (disjoint : DisjointInteriors D) (cap : ∀ a i, (D a).mass i ≤ 1)
    (feasible : ∀ read : Fin (testCoordinates log).length → Fin n → ℝ,
      (∀ a, Sound v [expanded D (testCoordinates log) read a]) →
      ∃ p : Plan (addressCount D (testCoordinates log)) c,
        want l sig log (grantTable (expanded D (testCoordinates log) read) p)) :
    Dialogue.Checked v (fun s => s.sound v ∧ s.count ≤ n*c+1 ∧ s.cap n ∧ SingletonTests s ∧
      (∀ x, s.sheet (atPoint x) = ∑ a, (atPoint x).cells [D a]) ∧ want l sig log s.value)
      (2*log.length*n) (groupBuilder D want l sig log) := by
  apply (groupBuilder_properties v D want l sig log sound disjoint cap).post
  rintro state ⟨a,b,e,f,h,req⟩
  exact ⟨a,b,e,f,h,req feasible⟩

end
end Cake.NearCubic.Rounding
