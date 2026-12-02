import Cake.SingleLog.BalancedChart
import Cake.SingleLog.PhysicalThreshold
import Cake.SingleLog.RoundingPrecision
import Cake.SingleLog.Mint
import Cake.SingleLog.Amortization

/-! From the actual designated rows' fine rounding error to the number
of positive buyers on each side of the *physical* utility split. -/
namespace Cake.SingleLog.Balanced
open Finset NearCubic NearCubic.Physical NearCubic.Rounding PhysicalSplit
noncomputable section
open Classical
variable {n u : ℕ} {C : Finset (Fin n)} {logs : List (PhysicalTest n)} {gap : ℝ}

def PairStatistic.row {P : RecordedPairs C logs gap u} (S : PairStatistic P) (i : Fin n) :=
  score S.coeff (fun j => total i (logs.get (P.test j)).chart)

/-- The strong common-statistic margin suffices at the same precision
schedule as the two rounding passes, for any u no larger than the stage
parameter. The history gap radius is ξ/(2n). -/
theorem signal_at_scale {P D n u : ℕ} (large : 150*D ≤ P) (degree : 8 ≤ D)
    (buyers : n ≤ P) (pairs : u ≤ P) (hn : 0 < n) (hu : 0 < u) {η : ℝ} (hη : 0 < η) :
    let scale := Rounding.stageScale P D
    let gap := scale*η/(2*(n:ℝ))
    scale^3*η + 2*(scale^5*η) < scale*((2*gap)/(u:ℝ)^2 / 2)/2 := by
  intro scale gap
  have pbig : (12:ℝ) < P := by exact_mod_cast (show 12 < P by omega)
  have ppos : (0:ℝ) < P := by linarith
  have pone : (1:ℝ) ≤ P := by linarith
  have npos : (0:ℝ) < n := by exact_mod_cast hn
  have upos : (0:ℝ) < u := by exact_mod_cast hu
  have scalep : 0 < scale := by dsimp [scale,Rounding.stageScale]; positivity
  have scales : scale ≤ 1 := by
    dsimp [scale,Rounding.stageScale]; exact inv_le_one_of_one_le₀ (one_le_pow₀ pone)
  have small : scale * (P:ℝ)^4 ≤ 1 := by
    change ((P:ℝ)^D)⁻¹ * (P:ℝ)^4 ≤ 1
    rw [inv_mul_eq_div,div_le_one (pow_pos ppos D)]
    exact pow_le_pow_right₀ pone (by omega)
  have tiny : 12*scale*(P:ℝ)^3 < 1 := by
    have less := mul_lt_mul_of_pos_right pbig (mul_pos scalep (pow_pos ppos 3))
    linarith only [less,small]
  have size : (n:ℝ)*(u:ℝ)^2 ≤ (P:ℝ)^3 := by
    have a : (n:ℝ) ≤ P := by exact_mod_cast buyers
    have b : (u:ℝ) ≤ P := by exact_mod_cast pairs
    simpa [pow_succ, mul_comm, mul_assoc, mul_left_comm] using
      mul_le_mul a (pow_le_pow_left₀ upos.le b 2) (sq_nonneg _) ppos.le
  have weight : 12*scale*((n:ℝ)*(u:ℝ)^2) < 1 :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left size (by positivity)) tiny
  have powers : scale^5 ≤ scale^3 := pow_le_pow_of_le_one scalep.le scales (by decide)
  calc
    scale^3*η + 2*(scale^5*η) ≤ 3*(scale^3*η) := by
      linarith only [mul_le_mul_of_nonneg_right powers hη.le]
    _ < scale^2*η/(4*(n:ℝ)*(u:ℝ)^2) := by
      rw [lt_div_iff₀ (by positivity)]
      have strict := mul_lt_mul_of_pos_right weight (mul_pos (pow_pos scalep 2) hη)
      linarith only [strict]
    _ = _ := by dsimp only [gap]; field_simp; ring

/-- Any price threshold in the allowed band preserves both designated side
counts on the actual matched families. The hypothesis on error is discharged
for the paper's rates by `signal_at_scale`. -/
theorem PairStatistic.utility_sides {P : RecordedPairs C logs gap u} (S : PairStatistic P)
    {a b : Fin n → Fin n → ℝ} {d ε scale band c : ℝ}
    (X : Assignment a d) (Y : Assignment b d) (scalePos : 0 < scale)
    (threshold : |c| ≤ band)
    (signal : band + 2*ε < scale*((2*gap)/(u:ℝ)^2 / 2)/2)
    (fineX : ∀ i j, |a (P.buyer i) j - Mint.familyRate scale (S.row (P.buyer i)) S.threshold true| ≤ ε)
    (fineY : ∀ i j, |b (P.buyer i) j - Mint.familyRate scale (S.row (P.buyer i)) S.threshold false| ≤ ε) :
    u ≤ 2*(C.filter (chooseFirst X Y c)).card ∧
      u ≤ 2*(C.filter fun i => ¬chooseFirst X Y c i).card := by
  let m := S.threshold
  let rad := (2*gap)/(u:ℝ)^2 / 2
  have side x := designated_side X Y (P.buyer x) threshold (fineX x) (fineY x)
  have high : (univ.filter (fun x => m + rad ≤ S.row (P.buyer x))).card ≤
      (C.filter (chooseFirst X Y c)).card := by
    apply card_le_card_of_injOn P.buyer
    · intro x hx
      have lead := (mem_filter.mp hx).2
      refine mem_filter.mpr ⟨P.inside x, (side x).1 ?_⟩
      have h := mul_le_mul_of_nonneg_left (show rad ≤ S.row (P.buyer x)-m by linarith) scalePos.le
      change band + 2*ε < scale * (1 + (_-m)/4) - scale * (1 - (_-m)/4)
      change band + 2*ε < scale*rad/2 at signal
      linarith
    · exact fun _ _ _ _ eq => P.buyer.injective eq
  have low : (univ.filter (fun x => S.row (P.buyer x) ≤ m-rad)).card ≤
      (C.filter fun i => ¬chooseFirst X Y c i).card := by
    apply card_le_card_of_injOn P.buyer
    · intro x hx
      have lead := (mem_filter.mp hx).2
      refine mem_filter.mpr ⟨P.inside x, (side x).2 ?_⟩
      have h := mul_le_mul_of_nonneg_left (show rad ≤ m-S.row (P.buyer x) by linarith) scalePos.le
      change band + 2*ε < scale * (1 - (_-m)/4) - scale * (1 + (_-m)/4)
      change band + 2*ε < scale*rad/2 at signal
      linarith
    · exact fun _ _ _ _ eq => P.buyer.injective eq
  exact ⟨S.upper.trans (Nat.mul_le_mul_left _ high), S.lower.trans (Nat.mul_le_mul_left _ low)⟩


/-- The cubic drop is computed on the actual two sets of buyers selected by
the physical assignments. The same threshold also supplies the precise
margin used to build the next fractional seed. -/
theorem PairStatistic.charged_threshold [NeZero n] {k P D : ℕ} {γ : ℝ}
    (large : 150*D ≤ P) (degree : 8 ≤ D) (γpos : 0 < γ)
    (rows : n ≤ k) (growth : 100*k ≤ P) (finish : Signature n)
    (overflow : 8*(k-C.card+1) < (classes finish).card)
    (size : u = (C.image finish).card/2)
    (scale := Rounding.stageScale P D) (η := scale^10*γ)
    (testRadius : gap = scale*η/(2*(n:ℝ)))
    {pairs : RecordedPairs C logs gap u} (S : PairStatistic pairs) {a b : Fin n → Fin n → ℝ}
    {d : ℝ} (X : Assignment a d) (Y : Assignment b d)
    (fineX : ∀ i j, |a (pairs.buyer i) j -
      Mint.familyRate scale (S.row (pairs.buyer i)) S.threshold true| ≤ scale^5*η)
    (fineY : ∀ i j, |b (pairs.buyer i) j -
      Mint.familyRate scale (S.row (pairs.buyer i)) S.threshold false| ≤ scale^5*η)
    (scale_eq : scale = Rounding.stageScale P D := by rfl)
    (eta_eq : η = scale^10*γ := by rfl) :
    ∃ c, |c| ≤ scale^3*η ∧
      (∀ i, scale^4*η ≤ |X.utility i-Y.utility i-c|) ∧
      let high := (C.filter (chooseFirst X Y c)).card
      let low := (C.filter (fun i => ¬chooseFirst X Y c i)).card
      u ≤ 2*high ∧ u ≤ 2*low ∧ k^2 * (classes finish).card ≤
        256*((high+low)^3 - (high^3+low^3)) := by
  subst scale
  subst η
  have counts := overflow_pairs C finish rows overflow
  have hn : 0 < n := NeZero.pos _
  have kn : 1 ≤ (k:ℝ) := by exact_mod_cast (show 1 ≤ k by omega)
  have rp : 100*(k:ℝ) ≤ P := by exact_mod_cast growth
  have prec := precision_from_power rp kn (by omega : 2 ≤ D) γpos
  have np : n ≤ P := by omega
  have up : 0 < u := by omega
  have uk : u ≤ k := by
    have h : (C.image finish).card ≤ C.card := card_image_le
    have sk : C.card ≤ n := by simpa using C.card_le_univ
    omega
  let scale := Rounding.stageScale P D
  let η := scale^10*γ
  have sp : 0 < scale := prec.positive
  have ep : 0 < η := mul_pos (pow_pos sp 10) γpos
  have sig := signal_at_scale large degree np (by omega : u ≤ P) hn up ep
  change scale^3*η + 2*(scale^5*η) < scale*((2*(scale*η/(2*(n:ℝ))))/(u:ℝ)^2/2)/2 at sig
  rw [←testRadius] at sig
  have cr : (Fintype.card (Fin n) : ℝ) ≤ k := by simp; exact_mod_cast rows
  obtain ⟨c,cb,away⟩ := choose_threshold prec cr X Y
  obtain ⟨hi,lo⟩ := S.utility_sides X Y sp cb sig fineX fineY
  let aCount := (C.filter (chooseFirst X Y c)).card
  let bCount := (C.filter fun i => ¬chooseFirst X Y c i).card
  have pop : aCount+bCount = C.card := card_filter_add_card_filter_not ..
  have sk : C.card ≤ k := (by simpa using C.card_le_univ : C.card ≤ n).trans rows
  have classLimit := (classes_le finish).trans rows
  have cover := cover_classes C finish
  have left : u/4+1 ≤ aCount := by change u ≤ 2*aCount at hi; omega
  have right : u/4+1 ≤ bCount := by change u ≤ 2*bCount at lo; omega
  have charge := prescribed_charge (k:=k) (s:=k-C.card) (w:=(classes finish).card)
    (u:=u) (by omega : k-(k-C.card) = aCount+bCount) (Nat.sub_le _ _) classLimit overflow
    (by omega) left right
  exact ⟨c,cb,away,hi,lo,charge⟩

end
end Cake.SingleLog.Balanced
