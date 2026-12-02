import Cake.NearCubic.StagePaidBranch
import Cake.NearCubic.ExchangeRetirement
import Cake.NearCubic.SpatialHistory

/-! A concrete edge-retirement dialogue. Only open edges whose forced cost
is at least the chosen threshold are removed. On clean payment this produces
the actual graph, new physical bank, affordability, witness margins and
certificate count used at the next stage. -/
namespace Cake.NearCubic.Stage
open Physical Dialogue Matching Certificates Exchange Finset
open scoped BigOperators
open Classical
noncomputable section
variable {n : ℕ} [NeZero n]

def marked (G : Fin n → Fin n → Prop) (a : Fin n → Fin n → ℝ) (O : Equiv.Perm (Fin n))
    (u : ℝ) (i j : Fin n) := G i j ∧ LossAtLeast G a O u i j

def remaining (G : Fin n → Fin n → Prop) (a : Fin n → Fin n → ℝ) (O : Equiv.Perm (Fin n))
    (u : ℝ) (i j : Fin n) := G i j ∧ ¬marked G a O u i j

theorem remaining_count (G : Fin n → Fin n → Prop) (a : Fin n → Fin n → ℝ)
    (O : Equiv.Perm (Fin n)) (u : ℝ) (l : ℕ)
    (hits : Fintype.card (Certificate G) ≤ l*(univ.filter (Broken G a O u)).card) :
    l*Fintype.card (Certificate (remaining G a O u)) + Fintype.card (Certificate G) ≤
      l*Fintype.card (Certificate G) := by
  have loss := counts_after_forcing (H := remaining G a O u) (fun _ _ h => h.1) a O
    (fun _ _ h => fun bad => h.2 ⟨h.1,bad⟩)
  calc _ ≤ l*Fintype.card (Certificate (remaining G a O u)) + l*(univ.filter (Broken G a O u)).card :=
         Nat.add_le_add_left hits _
       _ = l*(Fintype.card (Certificate (remaining G a O u)) + (univ.filter (Broken G a O u)).card) :=
         (Nat.mul_add _ _ _).symm
       _ ≤ _ := Nat.mul_le_mul_left _ loss

/-- The explicit payment input for any market with an affordable forcing bill.
This covers both certified exchange branches. -/
theorem priced_retirement (v : Fin n → Valuation) (bank : Stock n) (s : Sound v bank)
    (pos : ∀ i, 0 < total i bank) (r : Fin n)
    (G : Fin n → Fin n → Prop) (a : Fin n → Fin n → ℝ) (O B : Equiv.Perm (Fin n))
    (opt : Optimal G a O) (feas : Feasible G B) {τ u t : ℝ} (hu : 0 < u)
    (τ0 : 0 ≤ τ) (τ1 : τ ≤ 1) (small : u/(n:ℝ) ≤ 1)
    (t0 : 0 ≤ t) (near : NearFavorite G a B t) (bill : (n:ℝ)^3*(t+u/n) ≤ 1/4) :
    ∃ p : Fin n → ℝ, (∀ j, 0 ≤ p j) ∧ Supports G a O p ∧ (∑ j,p j) ≤ 1/4 ∧
      Checked v (PaySpec v bank r p G (marked G a O u) a O τ (u/n)) (n*(n+1)) (pay bank r p τ (u/n)) := by
  obtain ⟨p,p0,sup,cap,margin⟩ := simultaneous_credits G a O B opt feas t0 hu near
  simp only [Fintype.card_fin] at cap margin
  have affordable := cap.trans bill
  have hpos : 0 < u/(n:ℝ) := div_pos hu (by exact_mod_cast NeZero.pos n)
  refine ⟨p,p0,sup,affordable,pay_checked v bank s pos r p G (marked G a O u) a O opt.1 sup
    τ0 τ1 hpos small p0 affordable ?_⟩
  intro i j h
  exact ⟨h.1,margin i j h.1 h.2⟩

/-- Translating a protected clean payment into the spatial invariant. The
physical fixed ledger and bank are measured in raw units; the payment
theorem uses exactly these levels divided by the current bank unit. -/
theorem paid_protection {T B : Type*} [DecidableEq (Fin n)] {x y : ℝ}
    (m : Spatial.Mesh T x y) (v : Fin n → Valuation) (ledger : Spatial.Ledger T (Fin n) B)
    (bank : Stock n) (r : Fin n) (p : Fin n → ℝ) (G D : Fin n → Fin n → Prop)
    (a : Fin n → Fin n → ℝ) (M : Equiv.Perm (Fin n)) {τ h : ℝ} {out : Grants n}
    (good : PaySpec v bank r p G D a M τ h (out,none)) (pos : ∀ i, 0 < total i bank)
    (fixed : ∀ i j, ledger.fixed m (v i) j / total i bank = postFixed bank out a i j)
    (stock : ∀ i j, ledger.bank m (v i) (ledger.home j) / total i bank = share bank out i none) :
    Spatial.Protected m v ledger G (fun i j => G i j ∧ ¬D i j) := by
  obtain ⟨_,openM,_,_,defend⟩ := good
  refine ⟨fun _ _ h => h.1,?_⟩
  intro i j openEdge gone
  have excluded : D i j := by by_contra h; exact gone ⟨openEdge,h⟩
  have covered := defend i j excluded
  rw [← fixed,← fixed,← stock i j] at covered
  refine ⟨M i,openM i,?_⟩
  apply (div_le_div_iff_of_pos_right (pos i)).mp
  rw [add_div]; linarith
end
end Cake.NearCubic.Stage
