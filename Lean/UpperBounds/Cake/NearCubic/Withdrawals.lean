import Cake.NearCubic.Boundary
import Cake.NearCubic.ProofRules
import Cake.NearCubic.Pricing

/-! Query implementation of the latest/earliest withdrawal races in
Proposition 10 and in the simultaneous two-template calibration. -/
namespace Cake.NearCubic.Withdrawals
open Cake.NearCubic.Physical
noncomputable section

variable {n : ℕ}

def eligible (A : Finset (Fin n)) (x : Fin n → ℝ) (C : List (Cell n)) := A.filter fun i => 0 ≤ x i ∧ x i ≤ total i C

private def extremal (late : Bool) (S : Finset (Fin n)) (z : Fin n → ℝ) (ne : S.Nonempty) : Fin n :=
  if late then Classical.choose (S.exists_max_image z ne) else Classical.choose (S.exists_min_image z ne)

private theorem extremal_spec (late : Bool) (S : Finset (Fin n)) (z : Fin n → ℝ) (ne : S.Nonempty) :
    let j := extremal late S z ne
    j ∈ S ∧ ∀ i ∈ S, if late then z i ≤ z j else z j ≤ z i := by
  cases late <;> simp only [extremal,Bool.false_eq_true,if_false,if_true]
  · exact Classical.choose_spec (S.exists_min_image z ne)
  · exact Classical.choose_spec (S.exists_max_image z ne)

structure Outcome (n : ℕ) where
  buyer : Fin n
  position : ℝ
  left : List (Cell n)
  right : List (Cell n)

def race (late : Bool) (A : Finset (Fin n)) (x : Fin n → ℝ) (C : List (Cell n)) :
    Dialogue (Fin n) (Option (Outcome n)) :=
  let S := eligible A x C
  if h : S.Nonempty then
    (Dialogue.gather n fun i => if i ∈ S then mark i C (x i) else .ret 0).bind fun z =>
      let j := extremal late S z h
      (separate C (z j)).bind fun lr => .ret (some ⟨j,z j,lr.1,lr.2⟩)
  else .ret none

def RaceResult (v : Fin n → Valuation) (late : Bool) (A : Finset (Fin n)) (x : Fin n → ℝ)
    (C : List (Cell n)) (out : Outcome n) :=
  out.buyer ∈ eligible A x C ∧ Boundary v C out.position (out.left,out.right) ∧
  total out.buyer out.left=x out.buyer ∧
  ∀ i ∈ eligible A x C, if late then x i ≤ total i out.left else total i out.left ≤ x i

theorem race_checked (v : Fin n → Valuation) (late : Bool) (A : Finset (Fin n)) (x : Fin n → ℝ)
    (C : List (Cell n)) (ledger : Sound v C) (has : (eligible A x C).Nonempty) :
    Dialogue.Checked v (fun out => ∃ t, out=some t ∧ RaceResult v late A x C t) (n+n) (race late A x C) := by
  let S := eligible A x C
  have marks := Dialogue.gather_checked v n 1 (fun i => if i ∈ S then mark i C (x i) else .ret 0)
    (fun i y => i ∈ S → chartPrefix (v i) C y=x i) (by
      intro i
      by_cases good : i ∈ S
      · rw [if_pos good]; exact (mark_checked v i C ledger (x i) (Finset.mem_filter.mp good).2.1 (Finset.mem_filter.mp good).2.2).post (fun _ h _ => h.2)
      · rw [if_neg good]; exact .ret (fun h => (good h).elim))
  rw [race,dif_pos has]; simp only [Nat.mul_one] at marks
  apply marks.bind
  intro z valid
  let j := extremal late S z has
  obtain ⟨mem,great⟩ := extremal_spec late S z has
  apply (separate_checked v C ledger (z j)).bind (n:=0)
  rintro ⟨L,R⟩ data
  apply Dialogue.Checked.ret
  refine ⟨⟨j,z j,L,R⟩,rfl,mem,data,(data.2.2.2 j).1.trans (valid j mem),?_⟩
  intro i inc; have exactI := valid i inc; have point := (data.2.2.2 i).1
  dsimp at point; have cmp := great i inc
  cases late <;> simp only [Bool.false_eq_true,if_false,if_true] at cmp ⊢
  · exact point.trans_le ((prefix_mono _ _ cmp).trans_eq exactI)
  · exact exactI.symm.trans_le ((prefix_mono _ _ cmp).trans_eq point.symm)

private theorem totals_nn (v : Fin n → Valuation) (i : Fin n) (C : List (Cell n)) (good : Sound v C) : 0 ≤ total i C := by
  apply List.sum_nonneg; intro a ha; obtain ⟨c,hc,rfl⟩ := List.mem_map.mp ha
  rw [good c hc i]; exact (v i).mass_nonneg ..

/-- Earliest feasible request caps the value for *all* active buyers. A
buyer whose request was infeasible sees even the whole parent below it. -/
theorem earliest_caps (v : Fin n → Valuation) (A : Finset (Fin n)) (x : Fin n → ℝ) (C : List (Cell n))
    (out : Outcome n) (h : RaceResult v false A x C out) (x0 : ∀ i ∈ A, 0 ≤ x i) :
    ∀ i ∈ A, total i out.left ≤ x i := by
  intro i hi
  by_cases yes : i ∈ eligible A x C
  · exact h.2.2.2 i yes
  · have no : total i C < x i := lt_of_not_ge (fun e => yes (Finset.mem_filter.mpr ⟨hi,x0 i hi,e⟩))
    linarith [(h.2.1.2.2.2 i).2,totals_nn v i out.right h.2.1.2.1]

/-- The anchor race is repeated only once. For every other stock parent
(whose number may independently be m), select an earliest request for the
anchor-prefix amounts; cuts and witness identities are retained. -/
def layer {m : ℕ} (A : Finset (Fin n)) (x : Fin n → ℝ) (anchor : List (Cell n))
    (parents : Fin m → List (Cell n)) :
    Dialogue (Fin n) (Option (Outcome n × (Fin m → Option (Outcome n)))) :=
  (race true A x anchor).bind fun out => match out with
  | none => .ret none
  | some t =>
    (Dialogue.gather m (fun j => race false A (fun i => total i t.left) (parents j))).bind
      fun row => .ret (some (t,row))

theorem layer_checked {m : ℕ} (v : Fin n → Valuation) (A : Finset (Fin n)) (x : Fin n → ℝ)
    (anchor : List (Cell n)) (parents : Fin m → List (Cell n)) (sound : Sound v anchor)
    (ledgers : ∀ j, Sound v (parents j)) (nonempty : A.Nonempty) (values : ∀ i ∈ A, 0 ≤ x i)
    (fits : ∀ i ∈ A, x i ≤ total i anchor) (allFit : ∀ i ∈ A, ∀ j, x i ≤ total i (parents j)) :
    Dialogue.Checked v (fun out => ∃ t row, out=some (t,row) ∧
      RaceResult v true A x anchor t ∧ (∀ i ∈ A, x i ≤ total i t.left) ∧
      ∀ j, ∃ s, row j=some s ∧ RaceResult v false A (fun i => total i t.left) (parents j) s ∧
        (∀ i ∈ A, total i s.left ≤ total i t.left) ∧ s.buyer ∈ A ∧ total s.buyer s.left=total s.buyer t.left)
      ((n+n)+m*(n+n)) (layer A x anchor parents) := by
  have home (i : Fin n) (a : i ∈ A) : i ∈ eligible A x anchor := Finset.mem_filter.mpr ⟨a,values i a,fits i a⟩
  have any : (eligible A x anchor).Nonempty := by obtain ⟨i,hi⟩ := nonempty; exact ⟨i,home i hi⟩
  apply (race_checked v true A x anchor sound any).bind
  rintro _ ⟨t,rfl,data⟩
  have active := (Finset.mem_filter.mp data.1).1
  have feasible (j : Fin m) : t.buyer ∈ eligible A (fun i => total i t.left) (parents j) := by
    apply Finset.mem_filter.mpr
    exact ⟨active,totals_nn v t.buyer t.left data.2.1.1,(data.2.2.1.le.trans (allFit _ active j))⟩
  have next := Dialogue.gather_checked v m (n+n) (fun j => race false A (fun i => total i t.left) (parents j))
    (fun j out => ∃ s, out=some s ∧ RaceResult v false A (fun i => total i t.left) (parents j) s)
    (fun j => race_checked v false A _ (parents j) (ledgers j) ⟨_,feasible j⟩)
  apply next.bind (n:=0)
  intro row result; apply Dialogue.Checked.ret
  refine ⟨t,row,rfl,data,fun i hi => data.2.2.2 i (home i hi),?_⟩
  intro j; obtain ⟨s,eq,R⟩ := result j
  exact ⟨s,eq,R,earliest_caps v A _ _ s R (fun i _ => totals_nn v i t.left data.2.1.1),
    (Finset.mem_filter.mp R.1).1,R.2.2.1⟩

end
end Cake.NearCubic.Withdrawals
