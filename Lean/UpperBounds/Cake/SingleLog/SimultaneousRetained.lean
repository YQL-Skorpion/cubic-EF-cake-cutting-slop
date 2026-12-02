import Cake.SingleLog.SimultaneousComparable
import Cake.SingleLog.TrialFrontRetained

/-! Read the scatter from two actual layers of the retained paid trial.
The remaining 998 layers and every old extra grant stay at their labels. -/
namespace Cake.SingleLog.Markets
open NearCubic NearCubic.Physical NearCubic.Stage NearCubic.Trial NearCubic.TrialAudit
open TrialFront Finset Classical
noncomputable section
variable {n m : ℕ} {s : Market n}

private def quietRest {k} (layers : Fin 1000 → Fin k → Stock k) (j : Fin k) :=
  (List.ofFn fun a : Fin 1000 => if a=9 ∨ a=10 then [] else layers a j).flatten

def retainedScatter (s : Market n) (D : ParkingData s.k) (t : Bool) (p : Paid s.k m)
    (extra : Fin s.k → Stock s.k) : ScatterSupply s :=
  let C := fun a j => after D t p.cuts (a,j)
  ⟨fun j => extra j ++ quietRest C j,C 9,C 10,D.reserve⟩

private theorem layer_sum {k : ℕ} (layers : Fin 1000 → Fin k → Stock k) {A : Type}
    [AddCommMonoid A] (w : Content A) (j : Fin k) :
    w.cells (quietRest layers j)+(w.cells (layers 9 j)+w.cells (layers 10 j)) =
      ∑ a, w.cells (layers a j) := by
  rw [quietRest,w.cells_collect]
  let term := fun a => w.cells (layers a j)
  have nine : (∑ a : Fin 1000, if a=9 then term a else 0) = term 9 := by simp
  have ten : (∑ a : Fin 1000, if a=10 then term a else 0) = term 10 := by simp
  change _ +(term 9+term 10) = _
  rw [←nine,←ten,←sum_add_distrib,←sum_add_distrib]
  apply sum_congr rfl
  intro a _
  by_cases i : a=9
  · subst a; simp [term]
  · by_cases l : a=10
    · subst a; simp [term]
    · simp [i,l,term]

theorem retained_scatter_spec (s : Market n) [NeZero s.k] (v : Fin n → Valuation) (r : Fin s.k)
    (D : ParkingData s.k) (t : Bool) (p : Paid s.k m) (extra : Fin s.k → Stock s.k)
    (retained : Retained D (s.localValues v) t r p)
    (old : Recorded v s) (sound : ∀ j, Sound (s.localValues v) (extra j))
    (reserve : Sound (s.localValues v) D.reserve)
    (base : ∀ i j, D.base i j = total i (s.fixed j) + total i (extra j))
    (cover : ∀ x, (∑ j,(atPoint x).cells (extra j)) +
      (∑ j,∑ a : Fin 1000,(atPoint x).cells (D.stock (a,j))) = (atPoint x).cells s.bank) :
    let z := retainedScatter s D t p extra
    z.Tiled v ∧ ∀ i j, z.original i j = p.values i j/total i D.reserve := by
  intro z
  let C := fun a j => after D t p.cuts (a,j)
  have rest (j) : Sound (s.localValues v) (quietRest C j) := by
    intro c hc
    obtain ⟨l,hl,mem⟩ := List.mem_flatten.mp hc
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hl
    split at mem
    · simp at mem
    · exact retained.sound _ c mem
  have bg (j) : Sound (s.localValues v) (z.background j) :=
    fun c h => (List.mem_append.mp h).elim (sound j c) (rest j c)
  refine ⟨⟨bg,fun j => retained.sound _,fun j => retained.sound _,reserve,?_⟩,?_⟩
  · intro x
    let w := atPoint x
    have components := sum_congr (s₁:=univ) rfl fun j _ => layer_sum C w j
    have cons := retained.conserved ℕ inferInstance w
    change (∑ j, w.cells (extra j ++ quietRest C j)) + (∑ j, (w.cells (C 9 j)+w.cells (C 10 j))) +
      w.cells D.reserve = w.cells s.bank
    simp only [Content.cells_append,sum_add_distrib]
    simp only [sum_add_distrib] at components
    have kept : (∑ j,∑ a : Fin 1000,w.cells (C a j))+w.cells D.reserve = _ := cons
    have hit := cover x
    change (∑ j, w.cells (extra j)) + (∑ j,∑ a : Fin 1000,w.cells (D.stock (a,j))) = w.cells s.bank at hit
    omega
  · intro i j
    have atom (a : Fin 1000) : (byValue (s.localValues v i)).cells (C a j)=total i (C a j) :=
      cells_actual (retained.sound (a,j)) i
    have sum := layer_sum C (byValue (s.localValues v i)) j
    simp only [cells_actual (rest j) i,atom] at sum
    have append : total i (extra j ++ quietRest C j)=total i (extra j)+total i (quietRest C j) := by simp [total]
    have budget : p.values i j = D.base i j+∑ a,total i (C a j) := retained.value i j
    have full : (total i (s.fixed j)+total i (extra j ++ quietRest C j)) +
        (total i (C 9 j)+total i (C 10 j)) = p.values i j := by
      rw [budget,base,←sum,append]
      ring
    change ((total i (s.fixed j)+total i (extra j ++ quietRest C j))/total i D.reserve)+
      (total i (C 9 j)/total i D.reserve+total i (C 10 j)/total i D.reserve) = _
    simpa only [add_div] using congrArg (fun x => x/total i D.reserve) full

end
end Cake.SingleLog.Markets
