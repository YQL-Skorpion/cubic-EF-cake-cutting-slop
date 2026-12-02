import Cake.NearCubic.PhaseGeometry
import Cake.NearCubic.FinishRounding

/-! The budgeted rounding pass of Lemma 3. All class tests use actual recorded
charts. Designated rows impose extra equations on the sparse pivot without
changing the observed class signatures. -/
namespace Cake.SingleLog.Rounding

open Cake.NearCubic Cake.NearCubic.Rounding Cake.NearCubic.Physical Finset
noncomputable section
open Classical
variable {n c d : ℕ}

/-- Including the lower endpoint as a known observation saves one place in
the spacing argument. A diameter exceeding ξ supplies a test with empty
open interval of width 2g whenever 2ng ≤ ξ. -/
private theorem improveClasses {m : ℕ} {s : Signature n} (v : Fin n → Fin m → ℝ)
    {g ξ : ℝ} (pos : 0 < g) (scale : 2*(n:ℝ)*g ≤ ξ) (bad : ¬ Close s v ξ) :
    ∃ t : GapTest v g, (classes s).card < (classes (t.extend s)).card := by
  unfold Close at bad
  push Not at bad
  obtain ⟨i,j,same,a,diff⟩ := bad
  have splitGap (i j : Fin n) (same : s i = s j) (gap : ξ < v j a - v i a) :
      ∃ t : GapTest v g, (classes s).card < (classes (t.extend s)).card := by
    let Others := {k : Fin n // k ≠ i}
    have count : Fintype.card Others + 1 = n := by
      change Fintype.card {k : Fin n // ¬k = i} + 1 = n
      rw [Fintype.card_subtype_compl]
      simp only [Fintype.card_fin, Fintype.card_unique]
      have := i.isLt
      omega
    obtain ⟨mid,lo,hi,clear⟩ := Financing.clear_threshold (fun k : Others => v k.val a)
      (a := v i a+g) pos
    have countR : (Fintype.card Others : ℝ)+1 = n := by exact_mod_cast count
    have bound : mid ≤ v i a+2*n*g := by rw [←countR]; linarith
    have left : ¬mid < v i a := by linarith
    have right : mid < v j a := by linarith
    have all (l : Fin n) : g ≤ |v l a - mid| := by
      by_cases h : l=i
      · subst l
        rw [abs_of_nonpos (by linarith)]
        linarith
      · exact clear ⟨l,h⟩
    let test : GapTest v g := ⟨a,mid,all⟩
    refine ⟨test,grows _ same ?_⟩
    simp [test,left,right]
  rcases lt_abs.mp diff with h | h
  · exact splitGap j i same.symm h
  · exact splitGap i j same (by linarith)

private structure Refinement {m : ℕ} (v : Fin n → Fin m → ℝ) (s : Signature n)
    (w : ℕ) (g ξ : ℝ) where
  finalSig : Signature n
  tests : List (GapTest v g)
  history : Tested v g s finalSig tests
  result : w < (classes finalSig).card ∨ (classes finalSig).card ≤ w ∧ Close finalSig v ξ

private def refine {m : ℕ} (v : Fin n → Fin m → ℝ) (s : Signature n) (w : ℕ)
    (g ξ : ℝ) (pos : 0 < g) (scale : 2*(n:ℝ)*g ≤ ξ) : Refinement v s w g ξ :=
  if excess : w < (classes s).card then ⟨s,[],.nil s,.inl excess⟩
  else if close : Close s v ξ then ⟨s,[],.nil s,.inr ⟨Nat.le_of_not_lt excess,close⟩⟩
  else
    let choice := improveClasses v pos scale close
    let t := choice.choose
    let more := refine v (t.extend s) w g ξ pos scale
    ⟨more.finalSig,t::more.tests,.cons t choice.choose_spec more.history,more.result⟩
termination_by n-(classes s).card
decreasing_by
  have growth : (classes s).card < (classes (t.extend s)).card := choice.choose_spec
  have bound := classes_le (t.extend s)
  omega

private def recordedTest (s : State n c) {g : ℝ} (t : GapTest (table s) g) : PhysicalTest n :=
  ⟨s.chart t.cell,t.center⟩

/-- The per-round bound counts actual scalar Robertson–Webb queries. -/
def roundCost (n c w d : ℕ) := ((w+d)*c+1)*(2*n)

def phase [NeZero n] (designated : Fin d → Fin n) (w : ℕ) (g ξ : ℝ)
    (pos : 0 < g) (scale : 2*(n:ℝ)*g ≤ ξ) :
    ℕ → State n c → Signature n → Dialogue (Fin n) (Result n c)
  | 0,s,sig => .ret (.done s sig [])
  | fuel+1,s,sig =>
    if zero : s.count=0 then .ret (.done s sig [])
    else
      haveI : NeZero s.count := ⟨zero⟩
      let a := refine (table s) sig w g ξ pos scale
      let logs := a.tests.map (recordedTest s)
      if w < (classes a.finalSig).card then .ret (.restart a.finalSig logs)
      else
        let rows := Fin.append (representative a.finalSig) designated
        let pivot := getPivot s.plan (fun i j => total (rows i) (s.chart j))
        (physicalRound s.chart s.plan rows pivot).bind fun sides =>
          (phase designated w g ξ pos scale fuel (nextState s rows pivot sides) a.finalSig).bind
            (fun result => .ret (result.prepend logs))

private def PhaseSpec (v : Fin n → Valuation) (s : State n c) (sig : Signature n)
    (designated : Fin d → Fin n) (w J M : ℕ) (g ξ cap : ℝ) : Result n c → Prop
  | .restart e logs => TestHistory v g sig e logs ∧ w < (classes e).card ∧
      ∀ z ∈ logs, chartSlice s z.chart
  | .done out e logs => TestHistory v g sig e logs ∧ (∀ z ∈ logs, chartSlice s z.chart) ∧
      (∀ x, out.sheet (atPoint x) = s.sheet (atPoint x)) ∧
      out.sound v ∧ out.count ≤ M ∧ out.cap ((3/4)^J*cap) ∧
      (∀ i j, |out.value i j - s.value i j| ≤ J*(M:ℝ)*ξ) ∧
      ∀ a j, out.value (designated a) j = s.value (designated a) j

private theorem phase_checked [NeZero n] (v : Fin n → Valuation) (designated : Fin d → Fin n)
    (w : ℕ) (g ξ : ℝ) (pos : 0 < g) (scale : 2*(n:ℝ)*g ≤ ξ)
    (J M : ℕ) (s : State n c) (sig : Signature n) {cap : ℝ}
    (sound : s.sound v) (size : s.count ≤ M) (limit : 2*((w+d)*c+1) ≤ M) (initial : s.cap cap) :
    Dialogue.Checked v (PhaseSpec v s sig designated w J M g ξ cap) (J*roundCost n c w d)
      (phase designated w g ξ pos scale J s sig) := by
  have ξ0 : 0 ≤ ξ := le_trans (by positivity) scale
  induction J generalizing s sig cap with
  | zero =>
    exact .ret ⟨.empty _,by simp,fun _ => rfl,sound,size,by simpa using initial,by simp,by simp⟩
  | succ J ih =>
    simp only [phase]
    split
    next zero =>
      apply Dialogue.Checked.ret
      refine ⟨.empty _,by simp,fun _ => rfl,sound,size,?_,?_,by simp⟩
      · intro a; have := a.isLt; omega
      · intro i j; simp only [sub_self,abs_zero]; positivity
    next nz =>
      haveI : NeZero s.count := ⟨nz⟩
      let a := refine (table s) sig w g ξ pos scale
      have history : TestHistory v g sig a.finalSig (a.tests.map (recordedTest s)) :=
        stamp_history v s sound a.history
      have own : ∀ test ∈ a.tests.map (recordedTest s), chartSlice s test.chart := by
        intro t ht; obtain ⟨z,_,rfl⟩ := List.mem_map.mp ht; exact ⟨z.cell,.whole _⟩
      split
      next excess => exact .ret ⟨history,excess,own⟩
      next cont =>
        have few := a.result.resolve_left cont
        let rows := Fin.append (representative a.finalSig) designated
        let pivot := getPivot s.plan (fun i j => total (rows i) (s.chart j))
        have rowCount : ((classes a.finalSig).card+d)*c+1 ≤ (w+d)*c+1 :=
          Nat.add_le_add_right (Nat.mul_le_mul_right c (Nat.add_le_add_right few.1 d)) 1
        have physical := physicalRound_checked v s.chart sound.2 s.plan rows pivot
        have paid := physical.larger (Nat.mul_le_mul_right (2*n) rowCount)
        rw [show (J+1)*roundCost n c w d = roundCost n c w d + J*roundCost n c w d by ring]
        apply paid.bind
        intro sides halves
        let next := nextState s rows pivot sides
        have nextSize : next.count ≤ M := by
          change pivot.free.card + pivot.free.card ≤ M
          have small := pivot.few.trans rowCount; omega
        have tailRun := ih next a.finalSig (nextState_sound s rows v sound pivot halves)
          nextSize (nextState_cap s rows v initial pivot halves)
        apply tailRun.bind (n := 0)
        intro out future
        apply Dialogue.Checked.ret
        have extend {logs : List (PhysicalTest n)} (sub : ∀ t ∈ logs, chartSlice next t.chart) :
            ∀ t ∈ a.tests.map (recordedTest s) ++ logs, chartSlice s t.chart := by
          intro t ht
          exact (List.mem_append.mp ht).elim (own t)
            (fun here => nextState_slice s rows pivot halves (sub t here))
        cases out with
        | restart e tests => exact ⟨history.append future.1,future.2.1,extend future.2.2⟩
        | done final e tests =>
          obtain ⟨past,sub,tiles,valid,small,cap',err,exactRows⟩ := future
          refine ⟨history.append past,extend sub,fun x => (tiles x).trans
            (nextState_sheet s rows pivot halves (atPoint x)),valid,small,?_,?_,?_⟩
          · convert cap' using 1; rw [pow_succ]; ring
          · intro i j
            let idx := (classOf a.finalSig i).castAdd d
            have close : ∀ a', |total i (s.chart a') - total (rows idx) (s.chart a')| ≤ ξ := by
              simpa only [rows,idx,Fin.append_left,table] using few.2.to_rep i
            have pivotErr := pivot_error s.chart s.plan rows pivot i j idx close
            have step : |next.value i j - s.value i j| ≤ M*ξ := by
              rw [show next.value i j = _ from nextState_value s rows v pivot halves i j,
                State.value,add_sub_add_left_eq_sub]
              exact pivotErr.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast size) ξ0)
            have triangle := abs_add_le (final.value i j-next.value i j) (next.value i j-s.value i j)
            rw [sub_add_sub_cancel] at triangle
            push_cast; nlinarith [err i j]
          · intro l j
            rw [exactRows]
            rw [show next.value (designated l) j = _ from nextState_value s rows v pivot halves _ _,
              State.value]
            congr 1
            simpa only [rows,Fin.append_right,rowTotal] using
              pivot.preserved (Fin.natAdd (classes a.finalSig).card l) j

/-- Both outcomes retain the measured tests. A later pass on an allocated
color can restart a larger attempt using tests found in either pass. -/
inductive PassResult (n c : ℕ) where
  | overflow (sig : Signature n) (tests : List (PhysicalTest n))
  | allocated (pieces : Fin c → List (Cell n)) (sig : Signature n) (tests : List (PhysicalTest n))

def pass [NeZero n] (s : State n c) (sig : Signature n) (designated : Fin d → Fin n)
    (owner : Fin c) (w J : ℕ) (g ξ : ℝ) (pos : 0 < g) (scale : 2*(n:ℝ)*g ≤ ξ) :
    Dialogue (Fin n) (PassResult n c) :=
  (phase designated w g ξ pos scale J s sig).bind fun
    | .restart e logs => .ret (.overflow e logs)
    | .done out e logs => .ret (.allocated (out.finish owner) e logs)

def PassSpec (v : Fin n → Valuation) (s : State n c) (sig : Signature n)
    (designated : Fin d → Fin n) (w : ℕ) (g η ε : ℝ) : PassResult n c → Prop
  | .overflow e logs => TestHistory v g sig e logs ∧ w < (classes e).card ∧
      ∀ t ∈ logs, chartSlice s t.chart
  | .allocated pieces e logs => TestHistory v g sig e logs ∧ (∀ t ∈ logs, chartSlice s t.chart) ∧
      (∀ x, (∑ j, (atPoint x).cells (pieces j)) = s.sheet (atPoint x)) ∧
      (∀ j, Sound v (pieces j)) ∧
      (∀ i j, |total i (pieces j) - s.value i j| ≤ η) ∧
      ∀ a j, |total (designated a) (pieces j) - s.value (designated a) j| ≤ ε

/-- A physical rounding pass with two simultaneous accuracies. It inherits
the arbitrary-legal-reply semantics of the individual cut/evaluation
dialogues. The budget is independent of the number of measured input atoms. -/
theorem pass_checked [NeZero n] (v : Fin n → Valuation) (s : State n c) (sig : Signature n)
    (designated : Fin d → Fin n) (owner : Fin c) (w J M : ℕ) (g ξ η ε cap : ℝ)
    (pos : 0 < g) (scale : 2*(n:ℝ)*g ≤ ξ) (sound : s.sound v)
    (size : s.count ≤ M) (limit : 2*((w+d)*c+1) ≤ M) (cap0 : 0 ≤ cap) (initial : s.cap cap)
    (coarse : (J:ℝ)*M*ξ + M*((3/4)^J*cap) ≤ η)
    (fine : (M:ℝ)*((3/4)^J*cap) ≤ ε) :
    Dialogue.Checked v (PassSpec v s sig designated w g η ε) (J*roundCost n c w d)
      (pass s sig designated owner w J g ξ pos scale) := by
  have check := phase_checked v designated w g ξ pos scale J M s sig sound size limit initial
  apply check.bind (n := 0)
  intro res valid
  cases res with
  | restart e logs => exact .ret valid
  | done out e logs =>
    obtain ⟨past,sub,tiles,ledger,small,cap',err,exactRows⟩ := valid
    apply Dialogue.Checked.ret
    refine ⟨past,sub,fun x => (out.finish_sheet (atPoint x) owner).trans (tiles x),
      out.finish_sound v ledger owner,?_,?_⟩
    · intro i j
      have rounded := out.finish_error v ledger owner i j _ cap'
      have bound := mul_le_mul_of_nonneg_right (show (out.count:ℝ) ≤ M by exact_mod_cast small)
        (show 0 ≤ (3/4:ℝ)^J*cap by positivity)
      have tri := abs_add_le (total i (out.finish owner j) - out.value i j)
        (out.value i j - s.value i j)
      rw [sub_add_sub_cancel] at tri
      linarith [err i j]
    · intro a j
      rw [←exactRows a j]
      exact ((out.finish_error v ledger owner _ j _ cap').trans
        (mul_le_mul_of_nonneg_right (by exact_mod_cast small) (by positivity))).trans fine

/-- Two buyers in the same original group but different refined groups have
a measured separating set in the returned log. -/
theorem history_distinguishes {v : Fin n → Valuation} {g : ℝ}
    {start finish : Signature n} {log : List (PhysicalTest n)}
    (history : TestHistory v g start finish log) (i j : Fin n)
    (same : start i = start j) (different : finish i ≠ finish j) :
    ∃ t ∈ log, 2*g ≤ |total i t.chart - total j t.chart| := by
  induction history with
  | empty => exact False.elim (different same)
  | @add s e logs t ledger gap growth hist ih =>
    by_cases still : t.extend s i = t.extend s j
    · obtain ⟨u,mem,sep⟩ := ih still different
      exact ⟨u,List.mem_cons_of_mem _ mem,sep⟩
    · refine ⟨t,List.mem_cons_self,?_⟩
      have edge : ¬((t.center < total i t.chart) ↔ (t.center < total j t.chart)) := by
        intro h
        exact still (by simp [PhysicalTest.extend,same,h])
      have distI := gap i; have distJ := gap j
      by_cases hi : t.center < total i t.chart
      · have hj : total j t.chart ≤ t.center := le_of_not_gt (fun h => edge (iff_of_true hi h))
        rw [abs_of_pos (sub_pos.mpr hi)] at distI
        rw [abs_of_nonpos (sub_nonpos.mpr hj)] at distJ
        exact le_abs_self _ |>.trans' (by linarith)
      · have hj : t.center < total j t.chart := by by_contra h; exact edge (iff_of_false hi h)
        rw [abs_of_nonpos (sub_nonpos.mpr (le_of_not_gt hi))] at distI
        rw [abs_of_pos (sub_pos.mpr hj)] at distJ
        exact neg_le_abs _ |>.trans' (by linarith)

end
end Cake.SingleLog.Rounding
