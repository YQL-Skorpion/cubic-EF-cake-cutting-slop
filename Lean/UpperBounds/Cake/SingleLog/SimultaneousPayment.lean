import Cake.SingleLog.DispatchSplit
import Cake.SingleLog.RoundingChartSeed
import Cake.NearCubic.FineRetire
import Cake.NearCubic.StageFundedMarket

/-! A failed payment supplies two measured chart cells in the original bank:
the nominated grant (possibly the remainder) and the union of all other grants.
A clean payment instead gives a physically certified edge deletion. -/
namespace Cake.SingleLog.Markets
open NearCubic NearCubic.Physical NearCubic.Stage NearCubic.Matching NearCubic.Certificates
open NearCubic.Exchange Finset Classical
noncomputable section
variable {n k : ℕ}

private def collect {I : Type} [Fintype I] (part : I → Stock k) : Stock k :=
  (List.ofFn (fun i => part ((Fintype.equivFin I).symm i))).flatten

private theorem collect_content {I : Type} {A : Type*} [Fintype I] [AddCommMonoid A] (w : Content A) (part : I → Stock k) :
    w.cells (collect part) = ∑ i,w.cells (part i) := by
  rw [collect,w.cells_collect]
  exact (Fintype.equivFin I).symm.sum_comp (fun i => w.cells (part i))

def paymentCells (out : Grants k) (picked : Option (Fin k)) (c : Bool) : Stock k :=
  if c then payPart out picked else collect (fun d => if d=picked then [] else payPart out d)

private theorem all_grants {v : Fin k → Valuation} {bank : Stock k} {p : Fin k → ℝ}
    {r : Fin k} {h : ℝ} {out : Grants k} (d : Distributed v r (grantAmounts (total r bank) p h) bank out)
    {A : Type*} [AddCommMonoid A] (w : Content A) :
    (∑ z : Option (Fin k), w.cells (payPart out z)) = w.cells bank := by
  rw [Fintype.sum_option]
  change w.cells out.2 + _ = _
  rw [add_comm]
  exact Market.grant_content d w

theorem pay_cells_cover {v : Fin k → Valuation} {bank : Stock k} {p : Fin k → ℝ}
    {r : Fin k} {h : ℝ} {out : Grants k} (d : Distributed v r (grantAmounts (total r bank) p h) bank out)
    (picked : Option (Fin k)) {A : Type*} [AddCommMonoid A] (w : Content A) :
    (∑ c, w.cells (paymentCells out picked c)) = w.cells bank := by
  rw [←all_grants d w,Fintype.sum_bool]
  change w.cells (payPart out picked) + w.cells (collect (fun d : Option (Fin k) => if d=picked then [] else payPart out d)) = _
  rw [collect_content]
  let amt := fun j : Option (Fin k) => w.cells (payPart out j)
  have singleton : (∑ j, if j=picked then amt j else 0) = amt picked := by simp
  rw [←show (∑ j, if j=picked then amt j else 0) = w.cells (payPart out picked) from singleton,←sum_add_distrib]
  apply sum_congr rfl
  intro j _
  by_cases eq : j=picked <;> simp [eq,amt]

theorem pay_cells_sound {v : Fin k → Valuation} {bank : Stock k} {p : Fin k → ℝ}
    {r : Fin k} {h : ℝ} {out : Grants k} (d : Distributed v r (grantAmounts (total r bank) p h) bank out)
    (picked : Option (Fin k)) (c : Bool) : Sound v (paymentCells out picked c) := by
  have all (j : Option (Fin k)) : Sound v (payPart out j) := by
    cases j with
    | none => exact d.ledger.2
    | some j => exact Market.grant_sound d j
  cases c with
  | true => exact all _
  | false =>
    intro cell mem
    obtain ⟨S,hs,mem⟩ := List.mem_flatten.mp mem
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hs
    dsimp only at mem
    split at mem
    · simp at mem
    · exact all _ cell mem

/-- The actual chart realizes both numerical features of the measured seed. -/
theorem pay_cells_mass {v : Fin k → Valuation} {bank : Stock k} {p : Fin k → ℝ}
    {r : Fin k} {h : ℝ} {out : Grants k} (d : Distributed v r (grantAmounts (total r bank) p h) bank out)
    (sound : Sound v bank) (pos : ∀ i, 0<total i bank) (picked : Option (Fin k)) :
    (fun i c => total i (paymentCells out picked c)/total i bank) =
      bitMass (fun i => share bank out i picked) := by
  funext i c
  cases c with
  | true => rfl
  | false =>
    have conservation := pay_cells_cover d picked (byValue (v i))
    rw [Fintype.sum_bool,cells_actual (pay_cells_sound d _ true) i,
      cells_actual (pay_cells_sound d _ false) i,cells_actual sound i] at conservation
    change total i (paymentCells out picked false)/total i bank =
      1-total i (paymentCells out picked true)/total i bank
    field_simp [(pos i).ne']
    linarith

def payMargin (k : ℕ) (h : ℝ) :=
  (Stage.tolerance k*(h/20)/10)/(4*((k:ℝ)+1))/(128*(k:ℝ))

/-- A measured-payment margin loses at most fourteen powers of the
population scale. The same exponent works for every possible nominated part. -/
theorem payMargin_lower {k d b : ℕ} (hk : 0<k) {h : ℝ}
    (funded : ((1000*(k:ℝ))^d)⁻¹ ≤ h) (precision : d+14≤b) :
    ((1000*(k:ℝ))^b)⁻¹ ≤ payMargin k h := by
  let N : ℝ := 1000*k
  have k1 : 1≤(k:ℝ) := by exact_mod_cast hk
  have k0 : 0<(k:ℝ) := by linarith
  have N1 : 1≤N := by dsimp [N]; linarith
  have N0 : 0<N := by linarith
  have denom : 200*(4*((k:ℝ)+1))*(128*(k:ℝ)) ≤ N^2 := by
    dsimp [N]
    nlinarith only [mul_self_nonneg (k:ℝ),mul_nonneg k0.le (sub_nonneg.mpr k1)]
  have gain : ((N^b)⁻¹:ℝ) ≤ (N^d)⁻¹ / N^14 := by
    rw [←one_div,←one_div,div_div,←pow_add]
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ N1 precision)
  apply gain.trans
  change (N^d)⁻¹ / N^14 ≤ (1/N^12*(h/20)/10)/(4*((k:ℝ)+1))/(128*(k:ℝ))
  have split : N^14=N^12*N^2 := by ring
  rw [split]
  have h0 := (inv_pos.mpr (pow_pos N0 d)).le.trans funded
  have low := div_le_div_of_nonneg_right funded (by positivity : 0 ≤ N^12*N^2)
  apply low.trans
  calc h/(N^12*N^2) ≤ h/(N^12*(200*(4*((k:ℝ)+1))*(128*(k:ℝ)))) :=
        div_le_div_of_nonneg_left h0 (by positivity) (mul_le_mul_of_nonneg_left denom (by positivity))
    _ = _ := by field_simp [N0.ne',k0.ne',show (k:ℝ)+1≠0 by positivity]; ring

/-- A single checked payment, on any returned placement with a supported
price quote, gives a genuine measured chart or a genuine successor market.
The old market only needs a correct physical ledger. -/
theorem payment_result {s : Market n} [NeZero s.k] (v : Fin n → Valuation)
    (old : Recorded v s) (pos : ∀ i, 0 < total i s.bank) (r : Fin s.k)
    (D : Fin s.k → Fin s.k → Prop) {h : ℝ} (hp : 0<h) (h1 : h≤1)
    (quote : FineRetire.Quote s.graph D s.fixedAmount h) :
    let M := quote.match'
    let u : NearCubic.Units (Fin s.k) := ⟨fun i => total i s.bank,pos⟩
    Dialogue.Checked (s.localValues v) (fun out =>
      match out.2 with
      | none => let child := s.afterPay out.1 D M
                Eligible v child ∧ (∀ i, 0 < total i child.bank) ∧ ∀ X, Market.Correct v child X → Market.Correct v s X
      | some wit =>
        let part := paymentCells out.1 wit.2
        Nonempty (ChartSeed Bool (fun i j => s.graph i (M j)) (fun i j => s.fixedAmount i (M j))
          u part (payMargin s.k h)) ∧
        (∀ c, Sound (s.localValues v) (part c)) ∧
        (∀ A : Type, ∀ [AddCommMonoid A], ∀ w : Content A, (∑ c, w.cells (part c)) = w.cells s.bank))
      (s.k*(s.k+1)) (pay s.bank r quote.price (Stage.tolerance s.k) h) := by
  intro M u
  have k1 : 1≤(s.k:ℝ) := by exact_mod_cast s.positive
  have τ0 : 0 < Stage.tolerance s.k := by unfold Stage.tolerance; positivity
  have τ1 : Stage.tolerance s.k ≤ 1 := (div_le_one (by positivity)).mpr (one_le_pow₀ (by linarith : 1 ≤ 1000*(s.k:ℝ)))
  apply (pay_checked (s.localValues v) s.bank old.bankSound pos r quote.price s.graph D s.fixedAmount
    M quote.optimal.1 quote.support τ0.le τ1 hp h1 quote.positive quote.affordable quote.margin).post
  rintro ⟨grants,wit⟩ paid
  cases wit with
  | none =>
    exact ⟨eligible_of_pending (s.afterPay_pending v old.fixedSound pos old.disjoint paid),fun i => (paid.2.2.1 i).1,
      s.afterPay_correct_from_stock v old.fixedSound pos paid⟩
  | some wit =>
    let seed := failed_payment_split (s.localValues v) s.bank r quote.price s.graph D s.fixedAmount M
      τ0 hp pos quote.positive quote.affordable quote.support paid
    refine ⟨?_,pay_cells_sound paid.1 wit.2,fun A inst w => pay_cells_cover paid.1 wit.2 w⟩
    change Nonempty (Seed Bool _ _ (fun i c => total i (paymentCells grants wit.2 c)/total i s.bank) _ _)
    rw [pay_cells_mass paid.1 old.bankSound pos]
    simpa only [Fintype.card_fin,payMargin] using seed

end
end Cake.SingleLog.Markets
