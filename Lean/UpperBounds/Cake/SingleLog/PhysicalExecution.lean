import Cake.SingleLog.PhysicalMenu
import Cake.SingleLog.RoundingPayment

/-! Finish an expensive attempt from the first pass's returned charts.
The payment dialogue, its invoice, and the two physical reassignments are
determined before seeing any unqueried valuations. -/
namespace Cake.SingleLog.PhysicalSplit
open Cake.NearCubic Cake.NearCubic.Matching Cake.NearCubic.Physical Cake.NearCubic.Rounding Cake.SingleLog.Mint
open Cake.SingleLog.Rounding Finset Classical
noncomputable section
variable {a k t n d : ℕ} [NeZero n]

/-- The positive buyers' incumbent base stocks; labels matched to null
buyers are left out of the assignment of the two extra-piece families. -/
def assembleStocks (pieces : Kind k t n → Stock n) (fixed : Fin k → Stock n)
    (label : Fin n ↪ Fin k) (grant : Fin n → Stock n) : Stocks n (Fin n) (Fin t) where
  row := id
  base j := fixed (label j) ++ pieces (baseColor (label j))
  left j := pieces (xColor j)
  right j := pieces (yColor j)
  bank g := pieces (groupColor g)
  auxiliary := pieces auxColor
  payment := grant

inductive FinishResult (pieces : Kind k t n → Stock n) (fixed : Fin k → Stock n)
    (label : Fin n ↪ Fin k) (G : Fin n → Fin n → Prop) (home : Fin n → Fin t)
    (η scale r τ : ℝ) where
  | invalid
  | overflow (e : Signature n) (logs : List (PhysicalTest n))
  | placed (menu : Menu pieces η scale r) (grants : Fin n → Stock n)
      (e : Signature n) (logs : List (PhysicalTest n))
      (out : Placement (assembleStocks pieces fixed label grants) G home menu.first menu.second
        menu.threshold τ (scale^15))

/-- Every choice in this dialogue depends on the input chart records and new
answers. The invalid branches totalize the function on inconsistent records. -/
def finishMint (pieces : Kind k t n → Stock n) (fixed : Fin k → Stock n) (label : Fin n ↪ Fin k)
    (G : Fin n → Fin n → Prop) (home : Fin n → Fin t) (sig : Signature n)
    (w P deg : ℕ) (β r τ : ℝ) :
    Dialogue (Fin n) (FinishResult pieces fixed label G home (coarseAccuracy P deg β) (stageScale P deg) r τ) :=
  match menu? pieces (coarseAccuracy P deg β) (stageScale P deg) r with
  | none => .ret .invalid
  | some M =>
    (paymentPass (pieces auxColor) sig M.invoice r M.positive M.invoice_valid.1 M.invoice_valid.2 w P deg β).bind
      (fun
        | .overflow e logs => .ret (.overflow e logs)
        | .allocated grants e logs =>
          if h : Nonempty (Placement (assembleStocks pieces fixed label grants) G home M.first M.second
                    M.threshold τ ((stageScale P deg)^15)) then
            .ret (.placed M grants e logs (Classical.choice h))
          else .ret .invalid)

/-- Both the sub-bank's physical tiling and the actual assembled assignments'
sound readings survive the second pass. The output itself contains the
group protection and the prescribed child seed. -/
def FinishSpec (v : Fin n → Valuation) (D : Fin a → Cell n) (pieces : Kind k t n → Stock n)
    (fixed : Fin k → Stock n) (label : Fin n ↪ Fin k)
    (G : Fin n → Fin n → Prop) (home : Fin n → Fin t) (sig : Signature n)
    (w : ℕ) (η scale r τ gap : ℝ) : FinishResult pieces fixed label G home η scale r τ → Prop
  | .invalid => False
  | .overflow e logs => TestHistory v gap sig e logs ∧ w < (classes e).card ∧ ValidLogs D logs
  | .placed M grants e logs res =>
    PaymentSpec v D (pieces auxColor) sig M.invoice r w gap η (.allocated grants e logs) ∧
    ∀ j, Sound v (finalStock M.first M.second M.threshold
      (fun j => fixed (label j) ++ pieces (baseColor (label j)))
      (fun j => pieces (xColor j)) (fun j => pieces (yColor j)) grants res.baseMatch res.extraMatch j)

omit [NeZero n] in
private theorem base_actual (pieces : Kind k t n → Stock n) (fixed : Fin k → Stock n)
    (label : Fin n ↪ Fin k) (grant : Fin n → Stock n) (i j : Fin n) :
    (assembleStocks pieces fixed label grant).baseValue i j =
    total i (fixed (label j)) + total i (pieces (baseColor (label j))) := by
  simp [assembleStocks,Stocks.baseValue,total]

/-- A checked second pass and successful-placement constructor. The only
comparison hypotheses below are on the original fractional base grants,
before either pass. -/
theorem finishMint_checked (v : Fin n → Valuation) (D : Fin a → Cell n)
    (pieces : Kind k t n → Stock n) (fixed : Fin k → Stock n) (label : Fin n ↪ Fin k)
    (G : Fin n → Fin n → Prop) (home : Fin n → Fin t) (sig : Signature n)
    (base : Fin a → Fin k → ℝ) (Q : Fin a → ℝ) (rows : Fin d → Fin n)
    (w P deg : ℕ) (β S r m τ ε : ℝ) (degree : 8 ≤ deg) (large : 150*deg ≤ P)
    (buyers : n ≤ P) (budget : w ≤ P) (beta : stageScale P deg^30 ≤ β)
    (banks : 0 < β/(P:ℝ)^3) (bankUnit : β/(P:ℝ)^3 ≤ 1)
    (ample : 100*(k:ℝ) ≤ P) (positive : n ≤ k) (rpos : 0 < r)
    (fits : 2*stageScale P deg ≤ r) (bill : (n:ℝ)*(2*stageScale P deg) ≤ r)
    (τbig : stageScale P deg ≤ τ)
    (sD : ∀ z, Sound v [D z]) (unit : ∀ i, (∑ z, (D z).mass i) = 1)
    (sf : ∀ j, Sound v (fixed j))
    (Qbound : ∀ i, |∑ z, (D z).mass i*Q z| ≤ 1) (mid : |m| ≤ 1)
    (openId : ∀ i, G i i)
    (mint : Minted v D pieces base Q rows S (β/(P:ℝ)^3) r (stageScale P deg) m (coarseAccuracy P deg β) ε)
    (fav : ∀ i j, G i j → home i = home j →
      total i (fixed (label j)) + (∑ z, base z (label j)*(D z).mass i) ≤
      total i (fixed (label i)) + ∑ z, base z (label i)*(D z).mass i)
    (margin : ∀ i j, G i j → home i ≠ home j →
      total i (fixed (label j)) + (∑ z, base z (label j)*(D z).mass i) + 20*(β/(P:ℝ)^3) ≤
      total i (fixed (label i)) + ∑ z, base z (label i)*(D z).mass i) :
    let η := coarseAccuracy P deg β
    let scale := stageScale P deg
    Dialogue.Checked v (FinishSpec v D pieces fixed label G home sig w η scale r τ (scale*η/(2*n)))
      (roundNumber P deg * roundCost n n w 0) (finishMint pieces fixed label G home sig w P deg β r τ) := by
  intro η scale
  let γ := β/(P:ℝ)^3
  have npos : 0 < n := NeZero.pos n
  have pop : (1:ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have prec : Precision (k:ℝ) scale γ := precision_from_power ample pop (by omega) banks
  have size : (n:ℝ) ≤ k := by exact_mod_cast positive
  have ηeq : η = scale^10*γ := rfl
  have η0 : 0 ≤ η := ηeq ▸ mul_nonneg (pow_nonneg prec.positive.le _) prec.bank.le
  obtain ⟨M,menuOk⟩ := menu_available v D pieces base Q rows mint prec size ηeq bankUnit mid Qbound rpos fits bill
  unfold finishMint
  change menu? pieces (coarseAccuracy P deg β) (stageScale P deg) r = some M at menuOk
  rw [menuOk]
  let f := Fintype.equivFin (Kind k t n)
  let charts j := pieces (f.symm j)
  have tiles (x : ℝ) : (∑ j, (atPoint x).cells (charts j)) = ∑ z, (atPoint x).cells [D z] :=
    (Equiv.sum_comp f.symm (fun j => (atPoint x).cells (pieces j))).trans (mint.cover x)
  have sumValue (i : Fin n) := color_mass v D charts sD (fun j => mint.sound _) tiles i
  have auxUnit (i : Fin n) : total i (pieces auxColor) ≤ 1 := by
    have one := (sumValue i).trans (unit i)
    have le := single_le_sum (f := fun j => total i (charts j))
      (fun j _ => total_nonneg v _ (mint.sound _) i) (mem_univ (f (auxColor : Kind k t n)))
    simpa [charts,one] using le.trans_eq one
  have auxSub (x : ℝ) : (atPoint x).cells (pieces auxColor) ≤ ∑ z, (atPoint x).cells [D z] := by
    simpa [charts] using color_subset D charts tiles (f (auxColor : Kind k t n)) x
  have pays := paymentPass_checked v D (pieces auxColor) sig M.invoice r M.positive
    M.invoice_valid.1 M.invoice_valid.2 w P deg β degree large buyers budget beta (mint.sound _) auxUnit auxSub
  apply Dialogue.Checked.bind pays (n:=0)
  intro result good
  cases result with
  | overflow e logs => exact .ret good
  | allocated grants e logs =>
    let stocks := assembleStocks pieces fixed label grants
    have baseNear : NearFavorite (fun i j => G i j ∧ home i=home j) stocks.baseValue (Equiv.refl _) (2*η) := by
      intro i j edge
      change (assembleStocks pieces fixed label grants).baseValue i j ≤ (assembleStocks pieces fixed label grants).baseValue i i+2*η
      rw [base_actual,base_actual]
      linarith [fav i j edge.1 edge.2,(abs_le.mp (mint.baseGrant i (label j))).2,
        (abs_le.mp (mint.baseGrant i (label i))).1]
    have baseMargin : ∀ i j, G i j → home i ≠ home j → stocks.baseValue i j + 20*γ-2*η ≤ stocks.baseValue i i := by
      intro i j e diff
      change (assembleStocks pieces fixed label grants).baseValue i j + 20*(β/(P:ℝ)^3)-2*η ≤ (assembleStocks pieces fixed label grants).baseValue i i
      rw [base_actual,base_actual]
      linarith [margin i j e diff,(abs_le.mp (mint.baseGrant i (label j))).2,
        (abs_le.mp (mint.baseGrant i (label i))).1]
    have cut := M.bounded.trans (mul_le_of_le_one_left η0 (pow_le_one₀ prec.positive.le (by linarith [prec.small]) (n:=3)))
    have placed := place_successful stocks G home openId prec ηeq (by simpa using size)
      τbig M.first M.second cut M.clear le_rfl M.unused rpos fits (by simpa using bill)
      mint.auxiliary good.2.2.2.2 baseNear baseMargin (fun i j => mint.groupBank i (home j))
    dsimp only
    split
    case isFalse bad => exact (bad placed).elim
    apply Dialogue.Checked.ret
    refine ⟨good,?_⟩
    intro j
    apply finalStock_sound <;> try exact fun l => mint.sound _
    · intro l cell mem
      rcases List.mem_append.mp mem with h|h
      · exact sf _ _ h
      · exact mint.sound _ _ h
    · exact good.2.2.2.1

end
end Cake.SingleLog.PhysicalSplit
