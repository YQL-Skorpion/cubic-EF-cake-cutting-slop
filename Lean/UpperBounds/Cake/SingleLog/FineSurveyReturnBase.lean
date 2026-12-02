import Cake.SingleLog.FineTrial
import Cake.SingleLog.FineLayoutPaid
import Cake.SingleLog.TrialBackSurveyReturn
import Cake.SingleLog.TrialBackFineReturn

/-! On a fine trial, every possible public outcome has a physical layout.
Its private chart names and reserve survive the scattering and its paid
allocation still covers exactly the original market. -/
namespace Cake.SingleLog.Markets
open NearCubic Physical Stage Slots Parking TrialAudit Invoices CrossRead TrialList
open TrialFront TrialBack Preparation FundedTrial OrdinaryExchange Classical Finset Dialogue
noncomputable section
variable {n b : ℕ}

theorem result_reserve {k : ℕ} (D : ParkingData k) (t : FineTrial.Result k) :
    (FineTrial.layout D t).reserve=D.reserve := by cases t <;> rfl

theorem result_private {k : ℕ} (D : ParkingData k) (out : FineTrial.Result k)
    (t : Bool) (r : Fin k) (a : PrivateParent k) : (FineTrial.layout D out).stock (name t r a)=D.stock (name t r a) := by
  cases out with
  | witness i w => rfl
  | paid o => exact congrArg D.stock (FineLayout.park_name ..)

theorem result_withdrawal {k : ℕ} (D : ParkingData k) (o : FineTrial.Result k) (j : Fin k) :
    (FineTrial.layout D o).stock (withdrawalLayer (FineTrial.layout D o),j)=D.stock (withdrawalLayer D,j) := by
  cases o with
  | witness i w => rfl
  | paid t =>
    apply congrArg D.stock (FineLayout.park_other _ _ _ _ _)
    all_goals change withdrawalLayer D ≠ _; unfold withdrawalLayer; split <;> decide

theorem result_physical {k : ℕ} (D : ParkingData k) (out : FineTrial.Result k) (v : Fin k → Valuation)
    (valid : PhysicalReady D v) (safe : D.anchor.1≠9 ∧ D.anchor.1≠10) : PhysicalReady (FineTrial.layout D out) v := by
  cases out with
  | witness i w => exact valid
  | paid o => exact FineLayout.physical D o.placement o.signs v valid safe

theorem result_geometry {s : Market n} {pos : PositiveBank s} {ls D v}
    (h : InitialGeometry s pos ls D v) (o : FineTrial.Result s.k) : InitialGeometry s pos ls (FineTrial.layout D o) v := by
  cases o with
  | witness i w => exact h
  | paid t =>
    refine ⟨h.sounds,h.base,?_⟩
    intro y
    let w := atPoint y
    change (∑ j,w.cells (mintRemainder s pos ls j))+
      (∑ j,∑ a : Fin 1000,w.cells (D.stock (FineLayout.park t.placement t.signs (a,j))))=_
    rw [sum_comm,←Fintype.sum_prod_type (fun a : TrialFront.Address s.k => w.cells (D.stock (FineLayout.park t.placement t.signs a))),
      Equiv.sum_comp (FineLayout.park t.placement t.signs) (fun a : TrialFront.Address s.k => w.cells (D.stock a)),Fintype.sum_prod_type,sum_comm]
    exact h.tiles y

theorem result_paid (s : Market n) [NeZero s.k] (pos : PositiveBank s) (v : Fin n → Valuation)
    {ls x read plan D p} (input : PaidInput s v pos ls (.measured x read plan) D p)
    (t : Bool) (out : FineTrial.Result s.k) (truth : Retained (FineTrial.layout D out) ((bankUnits s pos).local s.buyer v)
      t (firstBuyer s) (FineTrial.paper (p t) out)) :
    PaidFacts s v (paidPlacement s pos ls (FineTrial.layout D out) (firstBuyer s) t (FineTrial.paper (p t) out))
      (FineTrial.paper (p t) out).values := by
  cases out with
  | witness i w =>
    exact paid_market s v (eligible_of_pending input.original.pending).recorded pos ls _ input.minted
      D (firstBuyer s) (firstBuyer s) input.started input.equipped.physical t _ truth
  | paid o => exact FineLayout.paid pos v input t o.placement o.signs o.report truth

def fineQuiet (s : Market n) [NeZero s.k] (pos : PositiveBank s) (ls : List (Slots.Slice s.k)) (D : ParkingData s.k)
    (p : paidReports s) (out : Bool → FineTrial.Result s.k) (H : Bool → ℝ) (b : ℕ) : StageProgram s :=
  let who := firstBuyer s
  let paid := FineTrial.paper (p false) (out false)
  let z := paidPlacement s pos ls (FineTrial.layout D (out false)) who false paid
  let active := z.market
  letI : NeZero active.k := ⟨active.positive.ne'⟩
  fineStage active (Stage.marked s.graph (FineTrial.nominal paid) paid.assignment (FineTrial.limit s.k (H false))) b who

theorem fineQuiet_checked (s : Market n) [NeZero s.k] (pos : PositiveBank s) (v : Fin n → Valuation)
    (unit : ∀ i,total i s.bank=1) {ls x read plan D p} (input : PaidInput s v pos ls (.measured x read plan) D p)
    (out : Bool → FineTrial.Result s.k) (H : Bool → ℝ) (audit : Audited s.k) (z : Readings s.k)
    (positive : ∀ i,0<total i D.reserve)
    (trials : ∀ t,FineTrial.Facts ((bankUnits s pos).local s.buyer v) D s.graph s.incumbent (firstBuyer s)
      t (p t) (fun i => total i D.reserve) (H t) (out t))
    (first : ∀ t, audit.first t=FineTrial.first (out t))
    (f : Program n) (level : 3038≤b) {fee : ℕ} (large : 512*DivisionData.factor (b:=b)≤fee) :
    let N := scale s.k
    let q := 1/N^3000
    let papers := fun t => FineTrial.paper (p t) (out t)
    (∀ i, CrossRead.D z i≤(q/N^35)*total i D.reserve) →
    (∀ t i j, s.graph i j → (papers t).values i j ≤ (papers t).values i ((papers t).assignment i)+8*N*CrossRead.D z i) →
    ((∃ i,(q/N^35)*total i D.reserve<CrossRead.D z i) ∨
      (∀ t, audit.first t=none) ∧ ∀ t i j, s.graph i j → FineTrial.marks s.graph (p t) (H t) (out t) i j →
        (q/N^23)*total i D.reserve ≤ (papers t).values i ((papers t).assignment i)-(papers t).values i j) →
    ∀ {o cost}, Completes v (fineQuiet s pos ls D p out H b) o cost → Checks b f v (5/6) 2 fee (ordinary s) o cost := by
  intro N q papers small gaps fees o cost path
  let parcels := paidPlacement s pos ls (FineTrial.layout D (out false)) (firstBuyer s) false (papers false)
  let active := parcels.market
  letI : NeZero active.k := ⟨active.positive.ne'⟩
  have good := result_paid s pos v input false (out false) (trials false).retained
  have balance (i : Fin s.k) : total i active.bank=total i D.reserve := by
    change total i ((FineTrial.layout D (out false)).reserve.map (fromRowUnits (bankUnits s pos)))=_
    rw [fromRowUnits_total,result_reserve]
    change _*total i s.bank=_; rw [unit,mul_one]
  have fixed (i j : Fin s.k) : (papers false).values i j=total i (active.fixed j) := by
    calc _ = (papers false).values i j*total i s.bank := by rw [unit i,mul_one]
         _ = _ := (good.values i j).symm
  have k2 : 2≤(s.k:ℝ) := by exact_mod_cast input.many
  apply lift_market_step s active f v rfl (GraphPotential.relabel_le (.refl _) (.refl _) (fun _ _ h => h))
    (fun X => parcels.correct v X (fun y => good.flow ℕ _ _) (fun w => good.flow ℝ _ _)) (by norm_num)
  apply fineStage_checked active papers audit z (fun t => FineTrial.nominal (papers t)) (fun t => FineTrial.limit s.k (H t)) false
    k2 (firstBuyer s) f v good.recorded input.original.elementary (fun i => balance i ▸ positive i) fixed
    (trials false).actual.2.eligible level large _ (gaps false) _ (fun h => (trials false).hits ((first false) ▸ h)) path
  · intro i; exact balance i ▸ small i
  · rcases fees with hi|⟨quiet,marks⟩
    · exact Or.inl (by obtain ⟨i,h⟩ := hi; exact ⟨i,balance i ▸ h⟩)
    · exact Or.inr ⟨quiet,fun t i j e tag => balance i ▸ marks t i j e ⟨(first t).symm.trans (quiet t),tag⟩⟩

end
end Cake.SingleLog.Markets
