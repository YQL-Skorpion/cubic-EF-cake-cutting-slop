import Cake.NearCubic.GroupTestImport
import Cake.NearCubic.GroupRequest

/-! Concrete tests on the rebuilt cell table, including null rows in the outer
label set and positive-only rows in the physical rounding dialogue. -/
namespace Cake.NearCubic.Rounding
noncomputable section
open Classical Finset Physical GroupPlan
open scoped BigOperators
variable {n k d : ℕ} {B : Type*}

def positives (name : Fin n ↪ Fin k) : Finset (Fin k) := univ.image name

def liftRow {X : Type*} [Zero X] (name : Fin n ↪ Fin k) (row : Fin n → X) (j : Fin k) : X :=
  if h : ∃ i, name i=j then row (Classical.choose h) else 0

theorem liftRow_name {X : Type*} [Zero X] (name : Fin n ↪ Fin k) (row : Fin n → X) (i) :
    liftRow name row (name i) = row i := by
  have h : ∃ l, name l = name i := ⟨i,rfl⟩
  simp only [liftRow,dif_pos h,name.injective (Classical.choose_spec h)]

/-- Tests physically obtained in certified attempts are singleton portions of
the original bank. Their arrays contain all rows necessary at a restart. -/
def ValidLogs (D : Fin d → Cell n) (log : List (PhysicalTest n)) : Prop :=
  ∀ z∈log, z.chart.length≤1 ∧ ∀ x, (atPoint x).cells z.chart ≤ ∑ a, (atPoint x).cells [D a]

private theorem endpoints_recorded (log : List (PhysicalTest n)) (z : PhysicalTest n) (hz : z∈log)
    (size : z.chart.length≤1) (D : Cell n) (mem : D∈z.chart) :
    D.interval.left∈testCoordinates log ∧ D.interval.right∈testCoordinates log := by
  have inc (p : UnitPoint) (h : p∈endpoints z) : p∈testCoordinates log :=
    List.mem_flatMap.mpr ⟨z,hz,h⟩
  cases raw : z.chart with
  | nil => simp [raw] at mem
  | cons t rest =>
    have empty : rest=[] := by simpa [raw] using size
    subst rest
    obtain rfl : D=t := by simpa [raw] using mem
    exact ⟨inc _ (by simp [endpoints,raw]),inc _ (by simp [endpoints,raw])⟩

structure TestsOn {q : ℕ} (name : Fin n ↪ Fin k) (group : Fin k → B) (sig : Signature n)
    (log : List (PhysicalTest n)) (g : ℝ) (atoms : Fin q → Cell n) where
  data : Fin log.length → Test (Fin k) (Fin q) (positives name)
  high : ∀ a i, i∈(data a).high → (data a).mid + g/2 ≤
    readTest data (liftRow name (fun i c => (atoms c).mass i)) a i
  low : ∀ a i, i∈positives name → i∉(data a).high →
    readTest data (liftRow name (fun i c => (atoms c).mass i)) a i ≤ (data a).mid-g/2
  classes : ∀ i j, sameClass group data (name i) j ↔ classKey name sig (name i) = classKey name sig j

theorem compiled_tests [NeZero n] (name : Fin n ↪ Fin k) (group : Fin k → B) (D : Fin d → Cell n)
    (v : Fin n → Valuation) {g : ℝ} (hg : 0 ≤ g) (initial sig : Signature n)
    (init : ∀ i j, initial i=initial j ↔ group (name i)=group (name j))
    (log : List (PhysicalTest n)) (history : TestHistory v g initial sig log) (physical : ValidLogs D log)
    (read : Fin (testCoordinates log).length → Fin n → ℝ)
    (disjoint : ∀ x, (∑ a, (atPoint x).cells [D a]) ≤ 1)
    (sound : ∀ a, Sound v [expanded D (testCoordinates log) read a])
    (unit : ∀ i, (∑ a, (expanded D (testCoordinates log) read a).mass i) = 1) :
    Nonempty (TestsOn name group sig log g (expanded D (testCoordinates log) read)) := by
  let E := expanded D (testCoordinates log) read
  let mu := liftRow name (fun i a => (E a).mass i)
  have full (z : PhysicalTest n) (mem : z∈log) (i : Fin n) :
      (∑ a, (E a).mass i * (if mask z.chart (E a) then (1:ℝ) else 0)) = total i z.chart := by
    have geom := physical z mem
    exact measured_mask D _ read v sound z.chart (history.members z mem).1 geom.1
      (endpoints_recorded log z mem geom.1) geom.2 disjoint i
  have one (a : Fin log.length) :
      ∃ w : Test (Fin k) (Fin (addressCount D (testCoordinates log))) (positives name),
        (∀ i, name i ∈ w.high ↔ (log.get a).center < total i (log.get a).chart) ∧
        (∀ i∈w.high, w.mid+g/2 ≤ ∑ c, mu i c * w.bit c) ∧
        ∀ i∈positives name, i∉w.high → (∑ c, mu i c*w.bit c) ≤ w.mid-g/2 := by
    let z := log.get a
    have mem : z∈log := List.get_mem ..
    obtain ⟨ledger,apart,before,grows⟩ := history.members z mem
    let V := fun (i : Fin n) (_ : Fin 1) => total i z.chart
    let t : GapTest V g := ⟨0,z.center,apart⟩
    have bounded (i) : 0 ≤ total i z.chart ∧ total i z.chart ≤ 1 := by
      refine ⟨total_nonneg v z.chart ledger i,?_⟩
      rw [←full z mem i]
      calc
        _ ≤ ∑ a, (E a).mass i := ?_
        _ = 1 := unit i
      
      apply sum_le_sum; intro a _
      have nn : 0 ≤ (E a).mass i := by
        have h := sound a _ (List.mem_singleton.mpr rfl) i
        simpa [E,h,Component.value] using (v i).mass_nonneg (E a).interval.left (E a).interval.right
      by_cases h : mask z.chart (E a) <;> simp [h,nn]
    obtain ⟨w,_,mid,side,hi,lo⟩ := t.asPhysical before grows name (positives name) rfl mu
      (fun a => mask z.chart (E a)) (fun i => by simpa [mu,liftRow_name] using (full z mem i).symm) bounded
    exact ⟨w,side,fun i h => by linarith [hi i h],fun i p h => by linarith [lo i p h]⟩
  choose tests bit high low using one
  refine ⟨⟨tests,high,low,?_⟩⟩
  intro i j
  by_cases pos : ∃ h, name h=j
  · obtain ⟨r,rfl⟩ := pos
    have named : name r∈positives name := mem_image_of_mem _ (mem_univ _)
    rw [classKey_name,classKey_name,Option.some.injEq,history.same_iff,init]
    constructor
    · rintro ⟨_,grp,same⟩
      refine ⟨grp,?_⟩
      intro z mem
      obtain ⟨a,rfl⟩ := List.mem_iff_get.mp mem
      exact ((bit a i).symm.trans (same a)).trans (bit a r)
    · rintro ⟨grp,same⟩
      exact ⟨named,grp,fun a => ((bit a i).trans (same _ (List.get_mem ..))).trans (bit a r).symm⟩
  · have notP : j∉positives name := by simpa [positives,Finset.mem_image] using pos
    simp [sameClass,notP,classKey_name,classKey_none name sig pos]

end
end Cake.NearCubic.Rounding
