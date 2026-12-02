import Cake.SingleLog.TrialFrontStart

/-! Actual foreground parents of a comparable supply. Either retained trial
keeps them intact, each buyer sees a narrow band, every nominated pair is
far in one row, and both weak preference signs have genuine witnesses. -/
namespace Cake.SingleLog.TrialFront
open Cake.NearCubic Cake.NearCubic.Physical Cake.NearCubic.Parking Cake.NearCubic.Slots
open Cake.NearCubic.Stage Cake.NearCubic.Trial Classical Finset
noncomputable section
variable {n m : ℕ} [NeZero n]

def foreground (side : Bool) : Fin 1000 := if side then 10 else 9

structure ComparableRows (D : ParkingData n) (b : Fin n → ℝ) (q η : ℝ) : Prop where
  intact : ∀ t (cuts : CutTable n) side j, after D t cuts (foreground side,j)=D.stock (foreground side,j)
  width : ∀ i side side' j l, |total i (D.stock (foreground side,j)) - total i (D.stock (foreground side',l))| ≤ q*b i
  far : ∀ j, ∃ i, η*b i ≤ |total i (D.stock (9,j)) - total i (D.stock (10,j))|
  sign : ∀ j, (∃ i, 0≤total i (D.stock (9,j))-total i (D.stock (10,j))) ∧
    ∃ i, total i (D.stock (9,j))-total i (D.stock (10,j))≤0

private theorem cap_witness (v : Fin n → Valuation) (C : Parent n) (ledger : Sound v C)
    {ss : List (Slots.Slice n)} {F : Fin n → ℝ} (size : ss.length=m+1)
    (mint : Minted (fun i => chartPrefix (v i) C) F 0 (fun _ => 0) ss) (j : Fin (m+1)) :
    ∃ i, total i (parentAt C ss j.val)=F i := by
  have mem := slot_mem (out:=ss) (j:=j.val) (by rw [size]; exact j.isLt)
  obtain ⟨i,hi⟩ := (mint.costs _ mem).2
  exact ⟨i,by rw [(indexed_mint v C ledger size mint).2.2.1 i j]; unfold Slots.Slice.cost at hi; linarith only [hi]⟩

theorem comparable_rows (v : Fin n → Valuation) (C : Parent n) (ledger : Sound v C)
    (ss : List (Slots.Slice n)) (x : ℝ) (b : Fin n → ℝ) (p : PrivatePlan (Fin m)) (coarse : p.fine=false)
    (q η ε : ℝ) (valid : PrepareSpec v C m q η ε n (20*n) (ss,.planned (.measured x b p)))
    (old : Fin n → Fin n → ℝ) (recipient : Fin n) (D : ParkingData n)
    (started : Started C ss (.measured x b p) old recipient D) : ComparableRows D b q η := by
  obtain ⟨e,rules,rfl⟩ := started.names
  let D := mintData C ss e (reserveCut C ss (.measured x b p)) old recipient
  have nominated : Foreground p.pairs e := rules.2
  have works := valid.2.2.2.2.2.2.2.1
  have details := works.2
  rw [coarse] at details
  simp only [Bool.false_eq_true,if_false] at details
  obtain ⟨_,pairs,disjoint,band⟩ := details
  let pair := fun j => (nominated j).choose
  have ends (j) := (nominated j).choose_spec
  let id := fun (side : Bool) j => if side then (pair j).2 else (pair j).1
  have coord (side j) : e (foreground side,j)=(id side j).succ := by
    cases side
    · exact (ends j).2.1
    · exact (ends j).2.2
  have outOfCover (side j) : id side j ∉ p.cover := by
    have member : id side j ∈ occupied p.pairs := by
      apply (subset_biUnion_of_mem Slots.ends (ends j).1)
      cases side <;> simp [id,Slots.ends,pair]
    exact fun h => disjoint_left.mp disjoint member h
  have read := planned_stock v C ledger (.measured x b p) valid
  let value := fun side j i => total i (D.stock (foreground side,j))
  have identify (side j i) : stockValues C m ss i (id side j)=quota C m i-value side j i := by
    change _=quota C m i-total i (parentAt C ss (e (foreground side,j)).val)
    rw [coord]; exact read.2.1 i (id side j)
  have gap (side side' j l i) : diffs (stockValues C m ss) i (id side j) (id side' l) =
      |value side j i-value side' l i| := by
    unfold diffs; rw [identify,identify,show (quota C m i-value side j i)-(quota C m i-value side' l i)=
      -(value side j i-value side' l i) by ring,abs_neg]
  have cap (side j) : ∃ i, value side j i=quota C m i :=
    cap_witness v C ledger valid.1 valid.2.1 (e (foreground side,j))
  have below (side j i) : value side j i ≤ quota C m i :=
    sub_nonneg.mp (read.1 i (e (foreground side,j))).1
  constructor
  · intro t cuts side j
    have ne : foreground side≠cash t := by cases side <;> cases t <;> decide
    have anchor : (foreground side,j)≠e.symm 0 := by
      intro eq
      have z := congrArg e eq
      rw [coord,Equiv.apply_symm_apply] at z
      exact Fin.succ_ne_zero _ z
    simp [after,keptAt,mintData,ne,anchor]
  · intro i side side' j l
    rw [←gap]
    exact band i _ _ (outOfCover side j) (outOfCover side' l)
  · intro j
    obtain ⟨i,_,far⟩ := (pairs.1 _ (ends j).1).2
    exact ⟨i,far.trans_eq (gap false true j j i)⟩
  · intro j
    obtain ⟨left,el⟩ := cap false j
    obtain ⟨right,er⟩ := cap true j
    exact ⟨⟨left,sub_nonneg.mpr ((below true j left).trans_eq el.symm)⟩,
      ⟨right,sub_nonpos.mpr ((below false j right).trans_eq er.symm)⟩⟩

end
end Cake.SingleLog.TrialFront
