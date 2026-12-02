import Cake.SingleLog.TrialFrontParking

/-! Extend the private supply chosen from recorded slot values to a bijection
of all slots. Recover the reserve prefix in the physical first minted parent. -/
namespace Cake.SingleLog.TrialFront
open Cake.NearCubic Cake.NearCubic.Physical Cake.NearCubic.Parking Cake.NearCubic.Slots
open Cake.NearCubic.Stage Classical Finset
noncomputable section
variable {n m : ℕ} [NeZero n]

def Permitted (keep : Fin m → Prop) (e : Address n ≃ Fin (m+1)) : Prop :=
  ∀ a : Address n, a.1.val<9 → ∃ s : Fin m, e a=s.succ ∧ keep s

def chooseParking (keep : Fin m → Prop) : Option (Address n ≃ Fin (m+1)) :=
  if ok : ∃ e, Permitted keep e then some ok.choose else none

omit [NeZero n] in
theorem chooseParking_checked (keep : Fin m → Prop) (size : m+1=1000*n)
    (supply : ∃ f : Fin 9 × Fin n ↪ Fin m, ∀ a, keep (f a)) :
    ∃ e : Address n ≃ Fin (m+1), chooseParking keep = some e ∧ Permitted keep e := by
  obtain ⟨f,good⟩ := supply
  have count : Fintype.card (Fin (m+1))=1000*n := by simpa using size
  obtain ⟨e,acts⟩ := extend_layers count (by decide : 9≤1000) (f.trans (Fin.succEmb m))
  have ok : ∃ p : Address n ≃ Fin (m+1), Permitted keep p := by
    refine ⟨e,?_⟩
    rintro ⟨a,j⟩ small
    let l : Fin 9 := ⟨a.val,small⟩
    exact ⟨f (l,j),acts l j,good _⟩
  exact ⟨ok.choose,by simp [chooseParking,ok],ok.choose_spec⟩

def mintData (C : Parent n) (ss : List (Slots.Slice n)) (e : Address n ≃ Fin (m+1))
    (cut : Parent n × Parent n) (old : Fin n → Fin n → ℝ) (recipient : Fin n) : ParkingData n where
  stock a := parentAt C ss (e a).val
  anchor := e.symm 0
  reserve := cut.1
  remainder := cut.2
  base i j := old i j + if j=recipient then total i (residue C ss) else 0

theorem mintData_ready (v : Fin n → Valuation) (C : Parent n) (ledger : Sound v C)
    (ss : List (Slots.Slice n)) {F : Fin n → ℝ} (size : ss.length=m+1)
    (mint : Minted (fun i => chartPrefix (v i) C) F 0 (fun _ => 0) ss)
    (e : Address n ≃ Fin (m+1)) {keep : Fin m → Prop} (ok : Permitted keep e)
    (cut : Parent n × Parent n) (old : Fin n → Fin n → ℝ) (recipient : Fin n)
    (left : Sound v cut.1) (right : Sound v cut.2)
    (divide : Split ((parentAt C ss 0).map Cell.interval) (cut.1.map Cell.interval) (cut.2.map Cell.interval)) :
    PhysicalReady (mintData C ss e cut old recipient) v := by
  have slots := indexed_mint v C ledger size mint
  have untouched : 9≤(e.symm 0).1.val := by
    by_contra! tooEarly
    obtain ⟨s,eq,_⟩ := ok (e.symm 0) tooEarly
    simp [eq_comm] at eq
  refine ⟨fun a => slots.1 (e a),?_,left,right,?_⟩
  · simpa [mintData] using divide
  · intro t
    have notAt (l : Fin 1000) (small : l.val<9) : (e.symm 0).1≠l := fun eq => by rw [eq] at untouched; omega
    exact ⟨notAt (cash t) (by cases t <;> decide),notAt (templateLayer t) (by cases t <;> decide)⟩

omit [NeZero n] in
theorem private_stock (C : Parent n) (ss : List (Slots.Slice n)) (e : Address n ≃ Fin (m+1))
    {keep : Fin m → Prop} (ok : Permitted keep e) (t : Bool) (r : Fin n) (s : Invoices.PrivateParent n) :
    ∃ j : Fin m, e (name t r s)=j.succ ∧ keep j ∧
      parentAt C ss (e (name t r s)).val=parentAt C ss j.succ.val := by
  have small : (name t r s).1.val<9 := by cases s <;> cases t <;> simp [name,templateLayer,cash]
  obtain ⟨j,eq,used⟩ := ok (name t r s) small
  exact ⟨j,eq,used,by rw [eq]⟩

theorem first_prefix_value (v : Fin n → Valuation) (C : Parent n)
    {ss : List (Slots.Slice n)} {F : Fin n → ℝ} (size : ss.length=m+1)
    (mint : Minted (fun i => chartPrefix (v i) C) F 0 (fun _ => 0) ss)
    (x : ℝ) (before : x ≤ firstRight ss) (i : Fin n) :
    chartPrefix (v i) C x=chartPrefix (v i) (parentAt C ss 0) x := by
  have earlier : ∀ a ∈ boundsOf ss, x ≤ a.1 := by
    cases ss with
    | nil => simp at size
    | cons head tail =>
      have sorted := List.pairwise_cons.mp (minted_cache v C mint).2
      change x≤head.right at before
      intro a ha
      rcases List.mem_cons.mp ha with rfl|mem
      · exact before
      · exact before.trans (sorted.1 a mem)
  simpa [parentAt,parents,List.getD_eq_getElem?_getD] using (carve_earlier (v i) C (boundsOf ss) x earlier).symm

/-- Cutting the reported prefix on the actual first parent reuses all the
stored readings, including the mark on a valuation plateau. -/
theorem first_prefix (v : Fin n → Valuation) (C : Parent n) (ledger : Sound v C)
    {ss : List (Slots.Slice n)} {F : Fin n → ℝ} (size : ss.length=m+1)
    (mint : Minted (fun i => chartPrefix (v i) C) F 0 (fun _ => 0) ss)
    (x : ℝ) (b : Fin n → ℝ) (before : x ≤ firstRight ss) (read : ∀ i, b i = chartPrefix (v i) C x) :
    Boundary v (parentAt C ss 0) x (recordedCut (parentAt C ss 0) x b) := by
  have slots := indexed_mint v C ledger size mint
  apply recordedCut_boundary v _ (slots.1 0) _ _ 
  intro i
  exact (read i).trans (first_prefix_value v C size mint x before i)

/-- Restoring the residue to its designated label and reindexing slots
conserves every additive measurement of the original bank. -/
theorem mintData_conserves (v : Fin n → Valuation) (C : Parent n) (ledger : Sound v C)
    (ss : List (Slots.Slice n)) {F : Fin n → ℝ} (size : ss.length=m+1)
    (mint : Minted (fun i => chartPrefix (v i) C) F 0 (fun _ => 0) ss)
    (e : Address n ≃ Fin (m+1)) {A : Type} [AddCommMonoid A] (w : Content A) :
    (∑ j : Fin n, ∑ a : Fin 1000, w.cells (parentAt C ss (e (a,j)).val)) + w.cells (residue C ss) = w.cells C := by
  have all := (indexed_mint v C ledger size mint).2.2.2.2 A _ w
  rw [Finset.sum_comm,←Fintype.sum_prod_type (fun a : Address n => w.cells (parentAt C ss (e a).val)),
    Equiv.sum_comp e (fun slot => w.cells (parentAt C ss slot.val))]
  exact all

end
end Cake.SingleLog.TrialFront
