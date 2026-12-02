import Cake.SingleLog.TrialFrontRelative

/-! Complete the three quiet exits of the temporary calibration market:
a null row, a chart with a large relative range, or the two final coupons. -/
namespace Cake.SingleLog.Markets
open NearCubic NearCubic.Physical NearCubic.Parking NearCubic.Slots NearCubic.Stage NearCubic.Calibration
open NearCubic.TrialAudit NearCubic.Matching NearCubic.Dialogue NearCubic.CrossRead
open TrialFront TrialBack Preparation Classical Finset
noncomputable section
variable {n b : ℕ} {s : Market n}

def restorePair (u : Units (Fin s.k)) (pair : Parent s.k × Parent s.k) :=
  (pair.1.map (fromRowUnits u),pair.2.map (fromRowUnits u))

def quietTemp (s : Market n) [NeZero s.k] (pos : PositiveBank s) (level : ℕ)
    (ss : List (Slots.Slice s.k)) (D : ParkingData s.k) (L : Bool → Layer s.k) (reports : paidReports s)
    (next : StageProgram s) : StageProgram s :=
  let M := (reports false).assignment
  let z := temporaryPlacement s pos ss D L (firstBuyer s) false (reports false)
  if ∃ i, total i (temporaryBank D L)=0 then quietNonpositive z.market M level
  else match ratioAlarm D L with
    | some (c,_,_) => useChart (reassign z.market M) level
        (binaryPart (s:=reassign z.market M) (restorePair (s:=s) (bankUnits s pos) (relativePart D L c))) Bool
    | none => next

def RelativeBounds (k : ℕ) (d : Fin k → ℝ) (L : Bool → Layer k) :=
  ∀ i, 0<d i ∧ Calibration.reserve d L i≤4*(k:ℝ)*d i ∧
    ∀ t, d i≤total i (L t).anchor.left ∧ total i (L t).anchor.left≤Calibration.reserve d L i

set_option backward.isDefEq.respectTransparency false in
theorem quietTemp_checked [NeZero s.k] (f : Program n) (v : Fin n → Valuation) (pos : PositiveBank s)
    {ss x d plan D first} (input : PaidInput s v pos ss (.measured x d plan) D first)
    (L : Bool → Layer s.k) (p : paidReports s)
    (cal : Calibrated ((bankUnits s pos).local s.buyer v) D d (firstBuyer s) L s.graph s.incumbent)
    (raw : CalibrationInputs ((bankUnits s pos).local s.buyer v) D d)
    (honest : ∀ t, OnePaid (arrangement (temporaryData D L) t s.graph s.incumbent (firstBuyer s))
      ((bankUnits s pos).local s.buyer v) s.graph (firstBuyer s) (1/scale s.k) (p t) ∧
      Retained (temporaryData D L) ((bankUnits s pos).local s.buyer v) t (firstBuyer s) (p t))
    (readings : SurveyReport s.k) (checked : TemporarySurveyFacts s D L p ((bankUnits s pos).local s.buyer v) readings)
    (small : readings.decision=.small) (next : StageProgram s)
    (level : 32≤b) {ρ : ℝ} (rho : 0≤ρ) {base fee : ℕ} (large : 512*DivisionData.factor (b:=b)≤fee)
    (go : RelativeBounds s.k d L → ∀ o q, Completes v next o q → Checks b f v ρ base fee (ordinary s) o q)
    {o q} (path : Completes v (quietTemp s pos b ss D L p next) o q) : Checks b f v ρ base fee (ordinary s) o q := by
  let r := firstBuyer s
  let u := bankUnits s pos
  let w := u.local s.buyer v
  let N := scale s.k
  let C := fun i => total i (temporaryBank D L)
  let M := (p false).assignment
  let z := temporaryPlacement s pos ss D L r false (p false)
  let m := reassign z.market M
  have old := eligible_of_pending input.original.pending
  have paid := temporary_market s v old.recorded pos ss _ input.minted D r r input.started input.equipped.physical
    d L cal.cuts false (p false) (honest false).2
  have stock (i : Fin s.k) : total i z.reserve=C i*total i s.bank := fromRowUnits_total u _ _
  have reserveEq (i) : C i=Calibration.reserve d L i := by
    have eq := bank_amount w D L cal.cuts i
    exact eq.trans (congrArg (fun b => Calibration.reserve b L i) (funext raw.trueReserve))
  have b0 (i) : 0≤d i := (raw.trueReserve i) ▸ total_nonneg w _ input.equipped.physical.reserveSound i
  have c0 (i) : 0≤C i := by rw [reserveEq]; exact (b0 i).trans (component w (calibrationParents D) r d L cal.cuts b0 i none).2
  have room := checked.branch
  rw [small] at room
  have near (i j : Fin s.k) (edge : s.graph i j) :
      total i (z.market.fixed j) ≤ total i (z.market.fixed (M i))+Stage.tolerance s.k*total i z.reserve := by
    have actual := checked.short false i j edge
    have lim := (room i).2
    have scale0 : 0≤N := by dsimp [N,scale]; positivity
    have budget := mul_le_mul_of_nonneg_right (relative_tolerance s.positive) (c0 i)
    have normalized : (p false).values i j ≤ (p false).values i (M i)+Stage.tolerance s.k*C i := by
      change _ ≤ (1/N^1500)*C i at lim
      change _ ≤ (p false).values i (M i)+8*N*CrossRead.D readings.readings i at actual
      exact actual.trans (add_le_add le_rfl ((mul_le_mul_of_nonneg_left lim (show 0≤8*N by positivity)).trans
        (by simpa only [mul_assoc,TrialFront.rate] using budget)))
    have vals (j : Fin s.k) : total i (z.market.fixed j) = (p false).values i j*total i s.bank := paid.values i j
    rw [vals,vals,stock]
    nlinarith only [mul_le_mul_of_nonneg_right normalized (pos i).le]
  have liftZ : Checks b f v ρ base fee (ordinary z.market) o q → Checks b f v ρ base fee (ordinary s) o q :=
    lift_market_step s z.market f v rfl (GraphPotential.relabel_le (.refl _) (.refl _) (fun _ _ e => e)) (fun X => z.correct v X (fun _ => paid.flow _ _ _) (fun _ => paid.flow _ _ _)) rho
  unfold quietTemp at path
  split at path
  next null =>
    obtain ⟨i,zero⟩ := null
    have nil : total i z.market.bank=0 := by change total i z.reserve=0; exact (stock i).trans (by change total i (temporaryBank D L)*_=0; rw [zero,zero_mul])
    exact liftZ (quietNonpositive_checked z.market M f v paid.recorded (honest false).1.2.eligible
      ⟨i,nil⟩ _ le_rfl near rho large path)
  next all =>
    have cp (i) : 0<C i := lt_of_le_of_ne (c0 i) (fun eq => all ⟨i,eq.symm⟩)
    have physPos (i : Fin s.k) : 0<total i m.bank := by
      change 0<total i z.reserve; rw [stock]; exact mul_pos (cp i) (pos i)
    have cert : Eligible v m := by
      refine ⟨paid.recorded.fixedSound,paid.recorded.bankSound,(honest false).1.2.eligible,?_,?_,paid.recorded.disjoint⟩
      · intro i j ij
        change total i (z.market.fixed j)/total i z.reserve ≤ total i (z.market.fixed (M i))/total i z.reserve + Stage.tolerance s.k
        apply (div_le_iff₀ (show 0<total i z.reserve from physPos i)).mpr
        rw [add_mul,div_mul_cancel₀ _ (show total i z.reserve≠0 from (physPos i).ne')]; exact near i j ij
      · intro i h; exact ((physPos i).ne' h).elim
    have lookup := ratio_checked D L
    cases picked : ratioAlarm D L with
    | some choice =>
      obtain ⟨c,lo,hi⟩ := choice
      rw [picked] at path lookup
      let pair := relativePart D L c
      let orig := restorePair (s:=s) u pair
      have detail := relative_parts w D L cal.cuts raw.trueReserve input.equipped.physical.reserveSound c
      have ledgers : ∀ bit, Sound (m.localValues v) (binaryPart (s:=m) orig bit) := by
        intro bit; cases bit with
        | false => exact fromRowUnits_sound u (s.localValues v) _ detail.2.1
        | true => exact fromRowUnits_sound u (s.localValues v) _ detail.1
      have complete {A : Type} [AddCommMonoid A] (weight : Content A) : weight.cells orig.1+weight.cells orig.2=weight.cells m.bank := by
        change weight.cells (pair.1.map (fromRowUnits u))+weight.cells (pair.2.map (fromRowUnits u))=
          weight.cells ((temporaryBank D L).map (fromRowUnits u))
        rw [fromRowUnits_content,fromRowUnits_content,fromRowUnits_content]; exact detail.2.2.2 A _ weight
      have sum (i : Fin m.k) : total i orig.1+total i orig.2=total i m.bank := by
        have left : Sound (m.localValues v) orig.1 := ledgers true
        have right : Sound (m.localValues v) orig.2 := ledgers false
        exact ((congrArg₂ (·+·) (cells_actual left i) (cells_actual right i)).symm.trans
          ((complete (byValue (m.localValues v i))).trans (cells_actual cert.bankSound i)))
      have ratio (i : Fin s.k) : total i orig.1/total i m.bank = total i (chartStock D L c)/C i := by
        change total i (pair.1.map (fromRowUnits u))/total i z.reserve=total i pair.1/C i
        calc
          _ = (total i pair.1*total i s.bank)/(C i*total i s.bank) := congrArg₂ (·/·) (fromRowUnits_total u _ _) (stock i)
          _ = _ := mul_div_mul_right _ _ (pos i).ne'
      have has : Nonempty (ChartPlan m b (binaryPart (s:=m) orig) Bool) := measured_chart v cert physPos orig ledgers sum (d:=30) level (1/N^30) le_rfl
        ⟨lo,hi,by rw [ratio,ratio]; exact lookup⟩
      have hit := useChart_checked (base:=base) (ρ:=ρ) m (binaryPart (s:=m) orig) has f v cert.recorded ledgers
        (fun x => (show (∑ bit,(atPoint x).cells (binaryPart (s:=m) orig bit)) = (atPoint x).cells orig.1 + (atPoint x).cells orig.2 by rw [Fintype.sum_bool]; rfl).trans (complete (atPoint x))) large path
      have lift (X) (ok : Market.Correct v m X) : Market.Correct v z.market X := by
        obtain ⟨g,O,feas,env,fav⟩ := ok
        exact ⟨⟨g.bounded,g.merged,g.separate,g.conserves⟩,O,feas,env,fav⟩
      exact liftZ (lift_market_step z.market m f v rfl (GraphPotential.relabel_le (.refl _) (.refl _) (fun _ _ e => e)) lift rho hit)
    | none =>
      rw [picked] at path lookup
      have relative := Calibration.relative w (calibrationParents D) r d L cal.cuts b0
        (fun i => (reserveEq i) ▸ cp i) (show N=1000*(s.k:ℝ) from rfl) (by exact_mod_cast input.many)
      apply go (relative.resolve_left ?_) _ _ path
      rintro ⟨c,lo,hi,h⟩
      apply lookup (c,lo,hi)
      have exactValue (i) := (relative_parts w D L cal.cuts raw.trueReserve input.equipped.physical.reserveSound c).2.2.1 i
      change 1/N^30 ≤ total hi (chartStock D L c)/C hi-total lo (chartStock D L c)/C lo
      rw [reserveEq,reserveEq]
      change 1/N^30 ≤ total hi (relativePart D L c).1/_-total lo (relativePart D L c).1/_
      rw [exactValue,exactValue]; exact h

end
end Cake.SingleLog.Markets
