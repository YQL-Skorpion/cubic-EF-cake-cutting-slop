import Cake.SingleLog.SimultaneousRetained
import Cake.SingleLog.SimultaneousMixed
import Cake.SingleLog.TrialFrontComparable
import Cake.SingleLog.TrialBackRetained

/-! Dispatch the comparable-stock trial after its witness audit is quiet,
using the original returned pair layers even when the reserve has zero rows. -/
namespace Cake.SingleLog.Markets
open NearCubic NearCubic.Physical NearCubic.Stage NearCubic.Slots NearCubic.TrialAudit
open NearCubic.Matching NearCubic.Certificates NearCubic.Dialogue
open TrialFront TrialBack Preparation Finset Classical
noncomputable section
variable {n m b : ℕ}

def comparableReturn (s : Market n) (D : ParkingData s.k) (t : Bool) (p : Paid s.k m)
    (extra : Fin s.k → Stock s.k) (b : ℕ) (r : Fin s.k) (ρ : ℝ) : StageProgram s :=
  if ∀ i,0<total i D.reserve then (retainedScatter s D t p extra).run b r ρ
  else quietNonpositive (paidPlace s D t p extra).market p.assignment b

theorem comparableReturn_checked (s : Market n) [NeZero s.k] (v : Fin n → Valuation)
    (D : ParkingData s.k) (t : Bool) (p : Paid s.k m) (extra : Fin s.k → Stock s.k) (r : Fin s.k)
    (f : Program n) (records : Recorded v s) (data : PhysicalReady D (s.localValues v))
    (retained : Retained D (s.localValues v) t r p)
    (sounds : ∀ j, Sound (s.localValues v) (extra j))
    (base : ∀ i j, D.base i j=total i (s.fixed j)+total i (extra j))
    (cover : ∀ x, (∑ j,(atPoint x).cells (extra j))+
      (∑ j,∑ a : Fin 1000,(atPoint x).cells (D.stock (a,j)))=(atPoint x).cells s.bank)
    (k2 : 2≤s.k) (level : 3179≤b) {ρ : ℝ} (ratio : 5/6≤ρ) (elementary : Elementary s.graph)
    (feasible : Feasible s.graph p.assignment)
    (rows : ComparableRows D (fun i => total i D.reserve) (coarseRate (1000*s.k)) (fineRate (1000*s.k)))
    (quiet : ∀ i j, s.graph i j → p.values i j ≤ p.values i (p.assignment i)+
      (8*(1000*s.k:ℝ)*((1000*(s.k:ℝ))^25*coarseRate (1000*s.k)))*total i D.reserve)
    {fee : ℕ} (large : 512*DivisionData.factor (b:=b)≤fee) {o q}
    (path : Completes v (comparableReturn s D t p extra b r ρ) o q) :
    Checks b f v ρ 2 fee (ordinary s) o q := by
  let N := 1000*(s.k:ℝ)
  let q₀ := coarseRate N
  let η := fineRate N
  let error := 8*N*(N^25*q₀)
  let z := retainedScatter s D t p extra
  have rho : 0≤ρ := le_trans (by norm_num) ratio
  unfold comparableReturn at path
  split at path
  · rename_i positive
    obtain ⟨tiled,table⟩ := retained_scatter_spec s v r D t p extra retained records sounds data.reserveSound base cover
    have init (i j : Fin s.k) (edge : s.graph i j) : z.original i j ≤ z.original i (p.assignment i)+error := by
      rw [table,table,div_le_iff₀ (positive i),add_mul,div_mul_cancel₀ _ (positive i).ne']
      exact quiet i j edge
    have val (side : Bool) (j i : Fin s.k) :
        z.value side j i = total i (D.stock (TrialFront.foreground side,j))/total i D.reserve := by
      cases side with
      | false => exact congrArg (fun S => total i S/total i D.reserve) (rows.intact t p.cuts false j)
      | true => exact congrArg (fun S => total i S/total i D.reserve) (rows.intact t p.cuts true j)
    have distance (a d : Bool) (j l i : Fin s.k) : z.value a j i-z.value d l i =
        (total i (D.stock (TrialFront.foreground a,j))-total i (D.stock (TrialFront.foreground d,l)))/total i D.reserve := by
      rw [val,val,sub_div]
    have band (i a d j l) : |z.value a j i-z.value d l i|≤q₀ := by
      rw [distance,abs_div,abs_of_pos (positive i)]
      exact (div_le_iff₀ (positive i)).mpr (rows.width i a d j l)
    have far (j) : ∃ i,η≤|z.value false j i-z.value true j i| := by
      obtain ⟨i,h⟩ := rows.far j
      refine ⟨i,?_⟩; rw [distance,abs_div,abs_of_pos (positive i)]
      exact (le_div_iff₀ (positive i)).mpr h
    have signs (j) : (∃ i,0≤z.value false j i-z.value true j i) ∧ ∃ i,z.value false j i-z.value true j i≤0 := by
      obtain ⟨⟨i,hi⟩,⟨l,hl⟩⟩ := rows.sign j
      constructor
      · exact ⟨i,(distance false true j j i) ▸ div_nonneg hi (positive i).le⟩
      · exact ⟨l,(distance false true j j l) ▸ div_nonpos_of_nonpos_of_nonneg hl (positive l).le⟩
    exact z.checked v f records tiled positive elementary r rho (by omega)
      (z.comparable_choice p.assignment feasible k2 level ratio positive init band far signs) large path
  · rename_i notPositive
    let placed := paidPlace s D t p extra
    have ready := retained_place s v D t p r extra records data retained sounds base cover
    have null : ∃ i, total i D.reserve=0 := by
      push Not at notPositive
      obtain ⟨i,h⟩ := notPositive
      exact ⟨i,h.antisymm (total_nonneg _ _ data.reserveSound i)⟩
    have raw (i j : Fin s.k) (edge : s.graph i j) :
        total i (placed.market.fixed j) ≤ total i (placed.market.fixed (p.assignment i))+error*total i D.reserve := by
      rw [←ready.2.2.1 i j,←ready.2.2.1 i _]
      exact quiet i j edge
    have inner := quietNonpositive_checked placed.market p.assignment f v ready.1 feasible null error
      (quiet_tolerance s.positive) raw rho (base:=2) large path
    exact lift_market_step s placed.market f v rfl
      (GraphPotential.relabel_le (.refl _) (.refl _) (fun _ _ h => h)) ready.2.2.2 rho inner

end
end Cake.SingleLog.Markets
