import Cake.SingleLog.MarketChart
import Cake.SingleLog.MarketPrefix
import Cake.SingleLog.OrdinaryExchange
import Cake.NearCubic.StageSupplyBranch

/-! Turning an observed discrepancy into a physical division. The nominated
interval may cross several connected components of the bank. The readings of
its endpoints are obtained in the local buyers' actual units. -/
namespace Cake.SingleLog.Markets
open NearCubic NearCubic.Physical NearCubic.Stage NearCubic.Slots NearCubic.Dialogue NearCubic.Recursion
open Preparation OrdinaryExchange Finset Classical
noncomputable section
variable {n b : ℕ} {s : Market n}

/-- Two powers of the population scale cover the two losses when the
separation in values is converted to a margin between labels. -/
theorem measured_margin {d b k : ℕ} (hk : 0<k) (level : d+2 ≤ b) (g : ℝ)
    (span : 1/(1000*(k:ℝ))^d ≤ g) :
    ((1000*(k:ℝ))^b)⁻¹ ≤ g/(4*((k:ℝ)+1))/(128*k) := by
  let N := 1000*(k:ℝ)
  have k1 : 1 ≤ (k:ℝ) := by exact_mod_cast hk
  have n1 : 1 ≤ N := by dsimp [N]; linarith
  have den : (4*((k:ℝ)+1))*(128*k) ≤ N^2 := by
    dsimp [N]; nlinarith [mul_nonneg (show (0:ℝ) ≤ k by positivity) (sub_nonneg.mpr k1)]
  change (N^b)⁻¹ ≤ _
  rw [div_div,←one_div]
  apply le_trans _ (div_le_div_of_nonneg_right span (by positivity))
  change 1/N^b ≤ 1/N^d/_
  rw [div_div]
  apply one_div_le_one_div_of_le (by positivity)
  calc N^d*(4*((k:ℝ)+1)*(128*k)) ≤ N^d*N^2 := mul_le_mul_of_nonneg_left den (by positivity)
       _ = N^(d+2) := (pow_add ..).symm
       _ ≤ N^b := pow_le_pow_right₀ n1 level

def binaryPart (stock : Stock s.k × Stock s.k) (c : Bool) := if c then stock.1 else stock.2

/-- All control choices in the division use recorded piece readings. -/
theorem measured_chart (v : Fin n → Valuation) (old : Eligible v s) (positive : ∀ i, 0 < total i s.bank)
    (stock : Stock s.k × Stock s.k) (measure : ∀ c, Sound (s.localValues v) (binaryPart (s:=s) stock c))
    (adds : ∀ i, total i stock.1 + total i stock.2 = total i s.bank)
    {d : ℕ} (level : d+2 ≤ b) (g : ℝ) (lower : 1/(1000*(s.k:ℝ))^d ≤ g)
    (range : ∃ i j, g ≤ total j stock.1/total j s.bank - total i stock.1/total i s.bank) :
    Nonempty (ChartPlan s b (binaryPart (s:=s) stock) Bool) := by
  letI : Nonempty (Fin s.k) := ⟨⟨0,s.positive⟩⟩
  let z := fun i => total i stock.1/total i s.bank
  have z0 (i) : 0 ≤ total i stock.1 := total_nonneg _ _ (measure true) i
  have z1 (i) : 0 ≤ total i stock.2 := total_nonneg _ _ (measure false) i
  have bounds (i) : 0 ≤ z i ∧ z i ≤ 1 :=
    ⟨div_nonneg (z0 i) (positive i).le,(div_le_one (positive i)).mpr (by linarith [adds i,z1 i])⟩
  have g0 : 0 < g := lt_of_lt_of_le (by have := s.positive; positivity) lower
  have pre := Stage.original_discrepancy s.graph s.fixedAmount s.incumbent old.feasible
    (by simpa only [Fintype.card_fin] using old.near) z g0 bounds range
  obtain ⟨M,feas,⟨seed⟩⟩ := pre
  refine ⟨⟨positive,fun i => by simpa [binaryPart,Fintype.sum_bool] using adds i,M,feas,_,
    measured_margin s.positive level g lower,?_⟩⟩
  have eq : (fun i c => total i (binaryPart (s:=s) stock c)/total i s.bank) = Stage.bitMass z := by
    funext i c; cases c
    · change total i stock.2/total i s.bank = 1-total i stock.1/total i s.bank
      field_simp [(positive i).ne']; linarith [adds i]
    · rfl
  rw [eq]
  simpa only [Fintype.card_fin] using seed

def alarmRun (s : Market n) (b : ℕ) (lo hi : ℝ) : StageProgram s :=
  (named s (isolate s.bank lo hi)).bind fun pair => useChart s b (binaryPart (s:=s) pair) Bool

theorem alarmRun_checked (f : Program n) (v : Fin n → Valuation) (old : Eligible v s)
    (positive : ∀ i, 0 < total i s.bank) (lo hi : ℝ) (order : lo≤hi)
    {d : ℕ} (level : d+2 ≤ b) (g : ℝ) (lower : 1/(1000*(s.k:ℝ))^d ≤ g)
    (range : ∃ i j, let value := fun l => (chartPrefix (s.localValues v l) s.bank hi -
      chartPrefix (s.localValues v l) s.bank lo)/total l s.bank
      g ≤ value j-value i)
    {ρ : ℝ} {base fee : ℕ} (large : 512*DivisionData.factor (b:=b) ≤ fee) {o q}
    (path : Completes v (alarmRun s b lo hi) o q) : Checks b f v ρ (2+base) fee (ordinary s) o q := by
  obtain ⟨pair,cost,rest,initial,run,rfl⟩ := (Completes.bind_iff _).mp path
  obtain ⟨portion,price⟩ := (named_path s v _ initial).checked (isolate_checked _ s.bank old.bankSound lo hi order)
  have sound (c) : Sound (s.localValues v) (binaryPart (s:=s) pair c) := by
    cases c; exact portion.rest; exact portion.piece
  have has := measured_chart v old positive pair sound portion.adds level g lower (by simpa only [portion.value] using range)
  have cover (x) : (∑ c,(atPoint x).cells (binaryPart (s:=s) pair c)) = (atPoint x).cells s.bank := by
    simpa [Fintype.sum_bool,binaryPart] using portion.tiles x
  apply checks_prepend (ordinary s) f v (extra:=2) _ (useChart_checked s _ has f v old.recorded sound cover large run)
  change cost ≤ 2*s.k^2
  exact price.trans (Nat.mul_le_mul_left 2 (Nat.le_self_pow (by decide) _))

end
end Cake.SingleLog.Markets
