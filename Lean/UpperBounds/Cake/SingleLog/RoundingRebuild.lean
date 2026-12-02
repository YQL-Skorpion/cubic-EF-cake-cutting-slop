import Cake.SingleLog.RoundingPrecision
import Cake.NearCubic.FrozenTests
import Cake.NearCubic.GroupEncoding

/-! A query-free pivot on all rows at the beginning of each pass makes the
working tests single physical intervals. A test generated in an auxiliary
bank can therefore be returned to the original bank by rereading at most two
endpoints. The construction works for an arbitrary recorded list of atoms. -/

namespace Cake.SingleLog.Rounding
open Cake.NearCubic Cake.NearCubic.Rounding Cake.NearCubic.Physical Finset
noncomputable section
open Classical
variable {n c d a : ℕ}

private theorem slice_local (s : State n c) (one : SingletonTests s)
    {t : List (Cell n)} (sub : chartSlice s t) :
    t.length ≤ 1 ∧ ∀ x, (atPoint x).cells t ≤ s.sheet (atPoint x) := by
  obtain ⟨i,cut⟩ := sub
  have len : t.length ≤ (s.chart i).length := by simpa using Slice.length_le cut
  refine ⟨len.trans (one i),?_⟩
  intro x
  have leq {large small : List Component} (part : Slice large small) :
      (atPoint x).chart small ≤ (atPoint x).chart large := by
    induction part with
    | whole => exact le_rfl
    | left _ h ih => have eq := h.conserves (atPoint x); omega
    | right _ h ih => have eq := h.conserves (atPoint x); omega
  have term : (atPoint x).cells t ≤ (atPoint x).cells (s.chart i) := leq cut
  have all := single_le_sum (f := fun j => (atPoint x).cells (s.chart j))
    (fun j _ => Nat.zero_le _) (mem_univ i)
  exact term.trans (all.trans (Nat.le_add_left ..))

def atomPass [NeZero n] [NeZero a] (D : Fin a → Cell n) (p : Plan a c)
    (sig : Signature n) (designated : Fin d → Fin n) (owner : Fin c)
    (w P exp : ℕ) (β : ℝ) : Dialogue (Fin n) (PassResult n c) :=
  let start := compressed p D (getPivot p (fun i j => (D j).mass i))
  let ξ := stageScale P exp * coarseAccuracy P exp β
  let g := ξ/(2*n)
  if pos : 0 < g then
    if arith : 2*(n:ℝ)*g ≤ ξ then pass start sig designated owner w (roundNumber P exp) g ξ pos arith
    else .ret (.overflow sig [])
  else .ret (.overflow sig [])

def AtomSpec (v : Fin n → Valuation) (D : Fin a → Cell n) (p : Plan a c) (sig : Signature n)
    (designated : Fin d → Fin n) (w : ℕ) (g η ε : ℝ) : PassResult n c → Prop
  | .overflow e tests => TestHistory v g sig e tests ∧ w < (classes e).card ∧ ValidLogs D tests
  | .allocated pieces e tests => TestHistory v g sig e tests ∧ ValidLogs D tests ∧
      (∀ x, (∑ j, (atPoint x).cells (pieces j)) = ∑ i, (atPoint x).cells [D i]) ∧
      (∀ j, Sound v (pieces j)) ∧
      (∀ i j, |total i (pieces j)-grantTable D p i j| ≤ η) ∧
      ∀ l j, |total (designated l) (pieces j)-grantTable D p (designated l) j| ≤ ε

/-- Lemma 3 on a disconnected input bank. No bound at all on the number of
recorded physical atoms occurs in the query count or precision hypotheses.
Every reported test has at most one physical component. -/
theorem atomPass_checked [NeZero n] [NeZero a] (v : Fin n → Valuation) (D : Fin a → Cell n)
    (p : Plan a c) (sig : Signature n) (designated : Fin d → Fin n) (owner : Fin c)
    (w P exp : ℕ) (β : ℝ) (degree : 8 ≤ exp) (large : 150*exp ≤ P)
    (buyers : n ≤ P) (colors : c ≤ P) (budget : w ≤ P) (extra : d ≤ 2*P)
    (beta : stageScale P exp ^ 30 ≤ β) (sound : ∀ j, Sound v [D j])
    (cellUnit : ∀ j i, (D j).mass i ≤ 1) :
    let η := coarseAccuracy P exp β
    let ε := fineAccuracy P exp β
    let g := stageScale P exp * η/(2*n)
    Dialogue.Checked v (AtomSpec v D p sig designated w g η ε)
      (roundNumber P exp * roundCost n c w d) (atomPass D p sig designated owner w P exp β) := by
  let u := getPivot p (fun i j => (D j).mass i)
  let s := compressed p D u
  let g := stageScale P exp * coarseAccuracy P exp β / (2*n)
  have pp : 3 ≤ P := by omega
  have P2 : 9 ≤ P^2 := by simpa using Nat.pow_le_pow_left pp 2
  have P4 : 9*P^2 ≤ P^4 := by
    convert Nat.mul_le_mul_right (P^2) P2 using 1; ring
  have pos2 : 1 ≤ P^2 := by omega
  have size : s.count ≤ P^4 := by
    apply (compressed_count ..).trans
    have h : n*c ≤ P^2 := by simpa [pow_two] using Nat.mul_le_mul buyers colors
    omega
  have limit : 2*((w+d)*c+1) ≤ P^4 := by
    have m : w+d ≤ 3*P := by omega
    have h : (w+d)*c ≤ 3*P^2 := by
      calc _ ≤ (3*P)*P := Nat.mul_le_mul m colors
           _ = 3*P^2 := by ring
    omega
  obtain ⟨pos,arith,good⟩ := lemmaThree v s sig designated owner w P exp (P^4) β large degree
    le_rfl buyers beta (compressed_sound p D u v sound) size limit (compressed_cap p D u cellUnit)
  dsimp only
  unfold atomPass
  rw [dif_pos pos,dif_pos arith]
  apply good.post
  have testsOK {log : List (PhysicalTest n)} (sub : ∀ t ∈ log, chartSlice s t.chart) : ValidLogs D log := by
    intro t mem
    obtain ⟨single,inc⟩ := slice_local s (compressed_single p D u) (sub t mem)
    exact ⟨single,fun x => (inc x).trans_eq (compressed_sheet p D u (atPoint x))⟩
  intro result status
  cases result with
  | overflow e logs => exact ⟨status.1,status.2.1,testsOK status.2.2⟩
  | allocated pieces e logs =>
    obtain ⟨hist,sub,tiles,ok,coarse,fine⟩ := status
    have prices (i j) : s.value i j = grantTable D p i j := compressed_value p D u i j
    exact ⟨hist,testsOK sub,fun x => (tiles x).trans (compressed_sheet p D u (atPoint x)),ok,
      fun i j => by simpa only [←prices] using coarse i j,
      fun l j => by simpa only [←prices] using fine l j⟩

/-- A restricted color of an allocation can be used as the bank for the
second rounding pass. Locality of its tests is transitive. -/
theorem transport_restricted_tests {D : Fin a → Cell n} {b : ℕ} {K : Fin b → Cell n}
    {log : List (PhysicalTest n)} (localTests : ValidLogs K log)
    (subset : ∀ x, (∑ j, (atPoint x).cells [K j]) ≤ ∑ j, (atPoint x).cells [D j]) :
    ValidLogs D log := fun t mem => ⟨(localTests t mem).1,fun x => ((localTests t mem).2 x).trans (subset x)⟩

private theorem endpoints_in_log {logs : List (PhysicalTest n)} {t : PhysicalTest n} (mem : t ∈ logs)
    (single : t.chart.length ≤ 1) :
    ∀ s∈t.chart, s.interval.left∈testCoordinates logs ∧ s.interval.right∈testCoordinates logs := by
  intro s hs
  have inc {p} (h : p ∈ endpoints t) : p ∈ testCoordinates logs := List.mem_flatMap.mpr ⟨t,mem,h⟩
  cases chart : t.chart with
  | nil => simp [chart] at hs
  | cons x rest =>
    have er : rest=[] := by simpa [chart] using single
    subst rest
    have eq : s=x := by simpa [chart] using hs
    subst s
    exact ⟨inc (by simp [endpoints,chart]),inc (by simp [endpoints,chart])⟩

/-- Rebuild one common refinement and recover the numerical integral of
each retained physical test in every row. The same query run handles the
full collection of overlapping tests, even when obtained from different
provisional subbanks. -/
theorem rebuild_checked (v : Fin n → Valuation) (D : Fin a → Cell n) (log : List (PhysicalTest n))
    (sound : ∀ j, Sound v [D j]) (unique : ∀ x, (∑ j, (atPoint x).cells [D j]) ≤ 1)
    (valid : ValidLogs D log) (known : ∀ t∈log, Sound v t.chart) :
    let marks := testCoordinates log
    Dialogue.Checked v (fun read =>
      let E := expanded D marks read
      (∀ j, Sound v [E j]) ∧
      (∀ x, (∑ j, (atPoint x).cells [E j]) = ∑ j, (atPoint x).cells [D j]) ∧
      (∀ i (rate : Fin a → ℝ), (∑ j, (E j).mass i * rate (locateAtom D marks j).1) = ∑ j, (D j).mass i * rate j) ∧
      ∀ t∈log, ∀ i, (∑ j, (E j).mass i * (if mask t.chart (E j) then (1:ℝ) else 0)) = total i t.chart)
      (2*log.length*n) (samples D marks) := by
  dsimp only
  let marks := testCoordinates log
  have run := (samples_checked v D marks sound (counted_disjoint D unique)).larger
    (Nat.mul_le_mul_right n (testCoordinates_length log))
  apply run.post
  intro read records
  have actual := expanded_sound v D marks read sound records
  exact ⟨actual,fun x => expanded_content (atPoint x) D marks read,
    expanded_sum D marks read v sound actual,fun t mem i =>
      measured_mask D marks read v actual t.chart (known t mem) (valid t mem).1
        (endpoints_in_log mem (valid t mem).1) (valid t mem).2 unique i⟩

end
end Cake.SingleLog.Rounding
