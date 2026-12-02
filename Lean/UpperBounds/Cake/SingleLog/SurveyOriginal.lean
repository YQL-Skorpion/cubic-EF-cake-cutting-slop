import Cake.SingleLog.MarketTrials
import Cake.SingleLog.TrialBackSurvey

/-! A large cross-reading already paid for an explicit physical interval in
one private parent. Return every other piece to the bank and divide it. -/
namespace Cake.SingleLog.Markets
open NearCubic NearCubic.Stage NearCubic.Physical NearCubic.TrialAudit NearCubic.CrossRead NearCubic.Invoices NearCubic.Dialogue
open TrialFront TrialBack Preparation Classical
noncomputable section
variable {n b : ℕ} {s : Market n} [NeZero s.k]

omit [NeZero s.k] in
theorem paid_parent {pos : PositiveBank s} {ls plan D p} {v : Fin n → Valuation}
    (h : PaidInput s v pos ls plan D p) (t : Bool) (j : PrivateParent s.k) :
    (p t).stock j = D.stock (name t (firstBuyer s) j) := by
  have eq := (h.reports t).1.1
  cases j with
  | none => exact congrArg Paid.template eq
  | some j => exact congrArg (fun z : Paid s.k (requestCount s.k) => z.money j) eq

def originalPairAt (s : Market n) (pos : PositiveBank s) (ls : List (Slots.Slice s.k))
    (D : ParkingData s.k) (slot : TrialFront.Address s.k) (o : OriginalPiece s.k) : Stock s.k × Stock s.k :=
  let x := completeCut D (residue (supplyBank s pos) ls) slot (o.piece,o.rest)
  (x.1.map (fromRowUnits (bankUnits s pos)),x.2.map (fromRowUnits (bankUnits s pos)))

def originalPair (s : Market n) (pos : PositiveBank s) (ls : List (Slots.Slice s.k)) (D : ParkingData s.k)
    (w : Listed (PrivateParent s.k)) (o : OriginalPiece s.k) : Stock s.k × Stock s.k :=
  originalPairAt s pos ls D (name w.trial (firstBuyer s) (side w o.left).parent) o

def surveyOriginalAt (s : Market n) (pos : PositiveBank s) (ls : List (Slots.Slice s.k))
    (D : ParkingData s.k) (slot : TrialFront.Address s.k) (o : OriginalPiece s.k) (b : ℕ) : StageProgram s :=
  useChart s b (binaryPart (s:=s) (originalPairAt s pos ls D slot o)) Bool

def surveyOriginal (s : Market n) (pos : PositiveBank s) (ls : List (Slots.Slice s.k)) (D : ParkingData s.k)
    (w : Listed (PrivateParent s.k)) (o : OriginalPiece s.k) (b : ℕ) : StageProgram s :=
  surveyOriginalAt s pos ls D (name w.trial (firstBuyer s) (side w o.left).parent) o b

theorem surveyOriginalAt_checked {pos : PositiveBank s} {ls plan D p} (f : Program n) (v : Fin n → Valuation)
    (input : PaidInput s v pos ls plan D p) (w : Listed (PrivateParent s.k)) (i : Fin s.k)
    (o : OriginalPiece s.k) {d : ℝ} {exp : ℕ} (lower : 1/(1000*(s.k:ℝ))^exp≤d) (level : exp+3 ≤ b)
    (src : PrivateParent s.k → Stock s.k) (slot : TrialFront.Address s.k)
    (source : src (side w o.left).parent = D.stock slot)
    (result : OriginalSpec ((bankUnits s pos).local s.buyer v) src w (firstBuyer s) i d o)
    {ρ : ℝ} {base fee : ℕ} (large : 512*DivisionData.factor (b:=b) ≤ fee) {out q}
    (path : Completes v (surveyOriginalAt s pos ls D slot o b) out q) : Checks b f v ρ base fee (ordinary s) out q := by
  let C := supplyBank s pos
  let u := bankUnits s pos
  let localV := u.local s.buyer v
  let normalized := completeCut D (residue C ls) slot (o.piece,o.rest)
  let pair := originalPairAt s pos ls D slot o
  have old := eligible_of_pending input.original.pending
  have ledger := supply_sound s pos v old.recorded
  obtain ⟨piece,wide⟩ := result
  rw [source] at piece
  have rs := (indexed_mint localV C ledger input.minted.1 input.minted.2.1).2.1
  have right : Sound localV normalized.2 := by
    intro c hc
    change c ∈ (o.rest ++ otherParents D slot) ++ residue C ls at hc
    rcases List.mem_append.mp hc with h|h
    · rcases List.mem_append.mp h with h|h
      · exact piece.rest c h
      · exact other_sound localV D slot input.equipped.physical.ledger c h
    · exact rs c h
  have sound (c : Bool) : Sound (s.localValues v) (binaryPart (s:=s) pair c) := by
    cases c
    · exact fromRowUnits_sound u (s.localValues v) _ right
    · exact fromRowUnits_sound u (s.localValues v) _ piece.piece
  have conserved (x) : (atPoint x).cells pair.1+(atPoint x).cells pair.2 = (atPoint x).cells s.bank := by
    let obs := atPoint x
    have stock : (∑ j,∑ a,obs.cells (D.stock (a,j))) + obs.cells (residue C ls) = obs.cells C := by
      obtain ⟨e,_,eq⟩ := input.started.names
      rw [eq]; exact mintData_conserves localV C ledger ls input.minted.1 input.minted.2.1 e obs
    have kept := piece.tiles x
    change obs.cells o.piece+obs.cells o.rest = obs.cells (D.stock slot) at kept
    change obs.cells (o.piece.map (fromRowUnits u)) +
      obs.cells (((o.rest++otherParents D slot)++residue C ls).map (fromRowUnits u)) = _
    rw [fromRowUnits_content,fromRowUnits_content,obs.cells_append,obs.cells_append]
    have rearrange (a b c d : ℕ) : a+(b+c+d) = (c+(a+b))+d := by omega
    calc _ = (obs.cells (otherParents D slot) + (obs.cells o.piece+obs.cells o.rest)) + obs.cells (residue C ls) := rearrange ..
         _ = obs.cells C := by rw [kept,other_content]; exact stock
         _ = _ := inRowUnits_content obs u s.bank
  have balance (j) : total j pair.1 + total j pair.2 = total j s.bank := by
    have geom x : (atPoint x).cells (pair.1 ++ pair.2) = (atPoint x).cells s.bank := by
      rw [Content.cells_append]; exact conserved x
    have obs := same_points_value _ _ geom (s.localValues v j)
    exact ((congrArg₂ (·+·) (cells_actual (sound true) j) (cells_actual (sound false) j)).symm.trans
      ((Content.cells_append _ pair.1 pair.2).symm.trans (obs.trans (cells_actual old.bankSound j))))
  have exactValue (j : Fin s.k) : total j pair.1 / total j s.bank = total j o.piece := by
    change total j (o.piece.map (fromRowUnits u)) / total j s.bank=_
    rw [fromRowUnits_total]; exact mul_div_cancel_right₀ _ (pos j).ne'
  have k : 1 ≤ (s.k:ℝ) := by exact_mod_cast s.positive
  have N : 2 ≤ 1000*(s.k:ℝ) := by linarith
  have floor : 1/(1000*(s.k:ℝ))^(exp+1) ≤ d/2 := by
    rw [pow_succ,←div_div]
    exact (div_le_div_of_nonneg_left (by positivity) (by norm_num) N).trans
      (div_le_div_of_nonneg_right lower (by norm_num))
  have span : ∃ j l, d/2 ≤ total l pair.1 / total l s.bank - total j pair.1 / total j s.bank := by
    rw [lt_abs] at wide
    rcases wide with h|h
    · exact ⟨firstBuyer s,i,by rw [exactValue,exactValue]; exact h.le⟩
    · exact ⟨i,firstBuyer s,by rw [exactValue,exactValue]; linarith⟩
  have ticket := measured_chart v old pos pair sound balance (d:=exp+1) (by omega : (exp+1)+2≤b) _ floor span
  exact useChart_checked s _ ticket f v old.recorded sound (fun x => by
    simpa [binaryPart,Fintype.sum_bool] using conserved x) large path


theorem surveyOriginal_checked {pos : PositiveBank s} {ls plan D p} (f : Program n) (v : Fin n → Valuation)
    (input : PaidInput s v pos ls plan D p) (w : Listed (PrivateParent s.k)) (i : Fin s.k)
    (o : OriginalPiece s.k) {d : ℝ} {exp : ℕ} (lower : 1/(1000*(s.k:ℝ))^exp≤d) (level : exp+3 ≤ b)
    (result : OriginalSpec ((bankUnits s pos).local s.buyer v) (p w.trial).stock w (firstBuyer s) i d o)
    {ρ : ℝ} {base fee : ℕ} (large : 512*DivisionData.factor (b:=b) ≤ fee) {out q}
    (path : Completes v (surveyOriginal s pos ls D w o b) out q) : Checks b f v ρ base fee (ordinary s) out q := by
  exact surveyOriginalAt_checked f v input w i o lower level (p w.trial).stock _
    (paid_parent input w.trial (side w o.left).parent) result large path

end
end Cake.SingleLog.Markets
