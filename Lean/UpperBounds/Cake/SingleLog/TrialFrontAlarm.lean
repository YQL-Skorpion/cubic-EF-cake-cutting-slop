import Cake.SingleLog.TrialFrontRun
import Cake.SingleLog.MarketSupply

/-! A discrepant template invoice produces an actual physical binary split
of the entire current market bank. Only the template boundary needs reading. -/
namespace Cake.SingleLog.TrialFront
open Cake.NearCubic Cake.NearCubic.Physical Cake.NearCubic.Parking Classical Finset
noncomputable section
variable {n : ℕ}
set_option maxRecDepth 4096

private def withoutSlot (D : ParkingData n) (a z : Address n) : Parent n :=
  if z=a then [] else D.stock z

def otherParents (D : ParkingData n) (a : Address n) : Parent n :=
  (List.ofFn (fun j => withoutSlot D a ((Fintype.equivFin (Address n)).symm j))).flatten

theorem other_sound (v : Fin n → Valuation) (D : ParkingData n) (a : Address n)
    (sound : ∀ z, Sound v (D.stock z)) : Sound v (otherParents D a) := by
  intro c mem
  obtain ⟨P,list,member⟩ := List.mem_flatten.mp mem
  obtain ⟨j,rfl⟩ := List.mem_ofFn.mp list
  unfold withoutSlot at member
  split at member
  · exact (List.not_mem_nil member).elim
  · exact sound _ c member

theorem other_content {A : Type} [AddCommMonoid A] (w : Content A) (D : ParkingData n) (a : Address n) :
    w.cells (otherParents D a)+w.cells (D.stock a) = ∑ j, ∑ l, w.cells (D.stock (l,j)) := by
  rw [otherParents,w.cells_collect,Equiv.sum_comp (Fintype.equivFin (Address n)).symm (fun z => w.cells (withoutSlot D a z))]
  rw [Finset.sum_comm,←Fintype.sum_prod_type (fun z : Address n => w.cells (D.stock z))]
  have each (z : Address n) : w.cells (withoutSlot D a z)+(if z=a then w.cells (D.stock a) else 0)=w.cells (D.stock z) := by
    by_cases eq : z=a <;> simp [withoutSlot,eq]
  simpa [sum_add_distrib] using sum_congr (s₁:=univ) rfl (fun z _ => each z)

def completeCut (D : ParkingData n) (rest : Parent n) (a : Address n) (lr : Parent n × Parent n) : Parent n × Parent n :=
  (lr.1,lr.2 ++ otherParents D a ++ rest)

private theorem append_sound {v : Fin n → Valuation} {P Q : Parent n} (p : Sound v P) (q : Sound v Q) :
    Sound v (P++Q) := fun c mem => (List.mem_append.mp mem).elim (p c) (q c)

theorem completeCut_checked [NeZero n] (v : Fin n → Valuation) (C : Parent n) (ledger : Sound v C)
    (D : ParkingData n) (sound : ∀ a, Sound v (D.stock a)) {ss : List (Slots.Slice n)}
    {m : ℕ} (plan : Slots.StockResult n (Fin m)) {old : Fin n → Fin n → ℝ} {recipient : Fin n}
    (started : Started C ss plan old recipient D) {F : Fin n → ℝ} (size : ss.length=m+1)
    (mint : Slots.Minted (fun i => chartPrefix (v i) C) F 0 (fun _ => 0) ss)
    (a : Address n) (pos : ℝ) (lr : Parent n × Parent n) (boundary : Boundary v (D.stock a) pos lr) :
    let q := completeCut D (residue C ss) a lr
    Sound v q.1 ∧ Sound v q.2 ∧ (∀ i,total i q.1=chartPrefix (v i) (D.stock a) pos) ∧
    ∀ (A : Type) (_ : AddCommMonoid A) (w : Content A), w.cells q.1+w.cells q.2=w.cells C := by
  have residual := (indexed_mint v C ledger size mint).2.1
  intro q
  refine ⟨boundary.1,append_sound (append_sound boundary.2.1 (other_sound v D a sound)) residual,
    fun i => (boundary.2.2.2 i).1,?_⟩
  intro A _ w
  have total : (∑ j, ∑ l, w.cells (D.stock (l,j))) + w.cells (residue C ss)=w.cells C := by
    obtain ⟨e,_,rfl⟩ := started.names
    exact mintData_conserves v C ledger ss size mint e w
  change w.cells lr.1+w.cells (lr.2++otherParents D a++residue C ss)=_
  simp only [Content.cells_append]
  have reorder (l r o z : A) : l+(r+o+z)=(o+(l+r))+z := by ac_rfl
  rw [reorder,boundary.conserves w,other_content,total]

end
end Cake.SingleLog.TrialFront

namespace Cake.SingleLog.Markets
open NearCubic NearCubic.Physical NearCubic.Slots NearCubic.Stage NearCubic.Dialogue NearCubic.Recursion
open TrialFront Preparation Classical Finset
noncomputable section
variable {n b : ℕ} {s : Market n}

def trialAlarmRun (s : Market n) (pos : PositiveBank s) (b : ℕ) (ss : List (Slots.Slice s.k))
    (D : ParkingData s.k) (t : Bool) (r : Fin s.k) (mark : ℝ) : StageProgram s :=
  let a := name t r none
  let u := bankUnits s pos
  ((separate (D.stock a) mark).inUnits s.buyer u).bind fun lr =>
    let q := completeCut D (residue (supplyBank s pos) ss) a lr
    useChart s b (binaryPart (s:=s) (q.1.map (fromRowUnits u),q.2.map (fromRowUnits u))) Bool

theorem trialAlarmRun_checked [NeZero s.k] (f : Program n) (v : Fin n → Valuation)
    (old : Eligible v s) (pos : PositiveBank s) (ss : List (Slots.Slice s.k)) (p : StockResult s.k (Fin (slotCount s)))
    (facts : SupplyFacts s pos v (ss,.planned p)) (D : ParkingData s.k) (recipient r : Fin s.k)
    (started : Started (supplyBank s pos) ss p s.fixedAmount recipient D)
    (equip : Equipped ((bankUnits s pos).local s.buyer v) D s.graph s.incumbent)
    (t : Bool) (i : Fin s.k) (a : Requests (Address s.k) s.k 1) (mark : ℝ)
    (hit : Difference (arrangement D t s.graph s.incumbent r) ((bankUnits s pos).local s.buyer v) r
      (1/scale s.k) i a mark) (level : 14≤b) {ρ : ℝ} {base fee : ℕ}
    (large : 512*DivisionData.factor (b:=b) ≤ fee) {o q}
    (run : Completes v (trialAlarmRun s pos b ss D t r mark) o q) :
    Checks b f v ρ (1+base) fee (ordinary s) o q := by
  let u := bankUnits s pos
  let localV := u.local s.buyer v
  let bank := supplyBank s pos
  let slot := name t r none
  obtain ⟨lr,price,remaining,cut,more,rfl⟩ := (Completes.bind_iff _).mp run
  have part := (Completes.of_inUnits s.buyer u v (separate (D.stock slot) mark) cut).checked
    (separate_checked localV _ (equip.physical.ledger _) mark)
  let normalized := completeCut D (residue bank ss) slot lr
  let pair := (normalized.1.map (fromRowUnits u),normalized.2.map (fromRowUnits u))
  have info := completeCut_checked localV bank (supply_sound s pos v old.recorded) D equip.physical.ledger p
    started facts.1 facts.2.1 slot mark lr part.1
  have sound : ∀ c, Sound (s.localValues v) (binaryPart (s:=s) pair c) := by
    intro c
    cases c
    · exact fromRowUnits_sound u (s.localValues v) _ info.2.1
    · exact fromRowUnits_sound u (s.localValues v) _ info.1
  have all {A : Type} [AddCommMonoid A] (w : Content A) : w.cells pair.1 + w.cells pair.2=w.cells s.bank := by
    change w.cells (normalized.1.map (fromRowUnits u))+w.cells (normalized.2.map (fromRowUnits u))=_
    rw [fromRowUnits_content,fromRowUnits_content,info.2.2.2 A _ w]
    exact inRowUnits_content w u s.bank
  have adds (j) := all (byValue (s.localValues v j))
  simp only [←show binaryPart (s:=s) pair true=pair.1 from rfl,
    ←show binaryPart (s:=s) pair false=pair.2 from rfl,cells_actual (sound _),cells_actual old.recorded.bankSound] at adds
  have values (j : Fin s.k) : total j pair.1/total j s.bank = chartPrefix (localV j) (D.stock slot) mark := by
    change total j (normalized.1.map (fromRowUnits u))/total j s.bank=_
    rw [fromRowUnits_total]
    change total j normalized.1*total j s.bank/total j s.bank=_
    rw [mul_div_cancel_right₀ _ (pos j).ne']
    exact info.2.2.1 j
  have gap := hit.2
  have size : (1/scale s.k)/(1000*(s.k:ℝ))^11=1/(1000*(s.k:ℝ))^12 := by
    rw [div_div]; unfold scale; ring
  rw [size] at gap
  have range : ∃ l h, (1:ℝ)/(1000*(s.k:ℝ))^12 ≤ total h pair.1/total h s.bank - total l pair.1/total l s.bank := by
    change _ < |chartPrefix (localV r) (D.stock slot) mark-chartPrefix (localV i) (D.stock slot) mark| at gap
    rw [lt_abs] at gap
    rcases gap with g|g
    · refine ⟨i,r,?_⟩; rw [values,values]; exact g.le
    · refine ⟨r,i,?_⟩; rw [values,values]; linarith only [g]
  have has := measured_chart v old pos pair sound adds (d:=12) level _ le_rfl range
  have cover (x) : (∑ c, (atPoint x).cells (binaryPart (s:=s) pair c))=(atPoint x).cells s.bank := by
    simpa [Fintype.sum_bool,binaryPart] using all (atPoint x)
  apply checks_prepend (ordinary s) f v (extra:=1) _ (useChart_checked s _ has f v old.recorded sound cover large more)
  change price≤1*s.k^2
  exact part.2.trans (by simpa using (Nat.le_self_pow (by decide : 2≠0) s.k))

end
end Cake.SingleLog.Markets
