import Cake.SingleLog.DivisionController
import Cake.SingleLog.RoundingCost
import Cake.SingleLog.FamilyPass
import Cake.SingleLog.Recursion

/-! The cost of both physical passes and all retained endpoint measurements
in a funded attempt. The same unit pays for the first attempt and the entire
restart sequence. The returned width is measured before the successful pass. -/
namespace Cake.SingleLog.Attempts
open NearCubic NearCubic.Physical NearCubic.Rounding Cake.SingleLog.Mint
noncomputable section

theorem history_length {n : ℕ} {v : Fin n → Valuation} {g : ℝ} {s e logs}
    (h : TestHistory v g s e logs) : logs.length + (classes s).card ≤ (classes e).card := by
  induction h with
  | empty => simp
  | add _ _ _ inc _ ih => simp only [List.length_cons]; omega

def passFactor (L D : ℕ) := 150*D*(L.log2+4)*(6*5+2)
def attemptFactor (L D : ℕ) := 2+4*passFactor L D

theorem cheap_budget {L D n k t w : ℕ} (hL : 0<L) (rows : n≤k) (groups : t≤k)
    (hk : 0<k) (hw : 0<w) :
    Rounding.roundNumber (L*(k+2)) D * Rounding.roundCost n (k+t) w 0 ≤
      (attemptFactor L D * logFactor k * k^2) * w := by
  have a := Rounding.pass_query_bound (D:=D) (A:=5) hL rows (by omega : k+t≤5*k)
    (by omega : 0≤2*w) hk hw
  have b : passFactor L D ≤ attemptFactor L D := by unfold attemptFactor; omega
  calc
    _ ≤ passFactor L D * k^2*w*logFactor k := a
    _ ≤ attemptFactor L D * k^2*w*logFactor k := by gcongr
    _ = _ := by ring

/-- For m starting classes the working budget in both passes is 2m. Rebuilding
the original chart takes at most 2nm more scalar queries. -/
theorem funded_budget {L D n k t m u tests : ℕ} (hL : 0<L)
    (rows : n≤k) (groups : t≤k) (hk : 0<k) (hm : 0<m) (pairs : u≤m) (retained : tests≤m) :
    2*tests*n +
      Rounding.roundNumber (L*(k+2)) D * Rounding.roundCost n (Fintype.card (Kind k t n)) (2*m) (2*u) +
      Rounding.roundNumber (L*(k+2)) D * Rounding.roundCost n n (2*m) 0 ≤
      (attemptFactor L D * logFactor k * k^2) * m := by
  have c : Fintype.card (Kind k t n) ≤ 5*k := by rw [color_count]; omega
  have a := Rounding.pass_query_bound (D:=D) (A:=5) hL rows c
    (by omega : 2*u≤2*(2*m)) hk (by omega)
  have b := Rounding.pass_query_bound (D:=D) (A:=5) hL rows (by omega : n≤5*k)
    (by omega : 0≤2*(2*m)) hk (by omega)
  have log1 : 1 ≤ logFactor k := by simp [logFactor]
  have k2 := Nat.le_self_pow (show 2≠0 by decide) k
  have rebuild : tests*n ≤ k^2*m*logFactor k := calc
    tests*n ≤ m*k^2 := Nat.mul_le_mul retained (rows.trans k2)
    _ = k^2*m := Nat.mul_comm _ _
    _ ≤ _ := Nat.le_mul_of_pos_right _ log1
  change _ ≤ passFactor L D * k^2*(2*m)*logFactor k at a b
  unfold attemptFactor
  nlinarith only [a,b,rebuild]

/-- The end-to-end division bound in the units of the recursive compiler.
On a prepared success `billed` is the cubic decrease of the child's prescribed
division. First-pass successes use the current population split instead. -/
theorem divide_charge {n c : ℕ} {Y : Type} {v : Fin n → Valuation} {g : ℝ}
    (sig : Signature n) {t k s fee : ℕ} (sizes : Fin t → ℕ) (pop : ∑ i, sizes i = k)
    (hs : 0<s) (hsk : s≤k) (outside : ∀ i, sizes i ≤ k-s)
    (cheap : Pieces n c → Prop) (usable : Signature n → List (PhysicalTest n) → Prop)
    (good : Signature n → List (PhysicalTest n) → Y → Prop) (billed : Y → ℕ)
    (first : Dialogue (Fin n) (Rounding.PassResult n c)) (funded : Attempt n Y)
    (initial : ∀ out q, Dialogue.Completes v first out q →
      q ≤ (fee*logFactor k*k^2)*(8*(s+1)) ∧ match out with
        | .allocated p _ _ => cheap p
        | .overflow e logs => TestHistory v g sig e logs ∧ 8*(s+1)<(classes e).card ∧ usable e logs)
    (step : ∀ e logs, usable e logs → ∀ out q, Dialogue.Completes v (funded e logs) out q →
      Report v g e (2*(classes e).card) (good e logs) out ∧ q ≤ (fee*logFactor k*k^2)*(classes e).card)
    (advance : ∀ e logs f tests cost, usable e logs → Dialogue.Completes v (funded e logs) (.overflow f tests) cost →
      TestHistory v g e f tests → 2*(classes e).card < (classes f).card → usable f (logs++tests))
    (charge : ∀ e logs y, good e logs y → k^2*(classes e).card ≤ 256*billed y)
    {out q} (path : Dialogue.Completes v (divide first funded) out q) :
    ∃ result, out=some result ∧ match result with
      | .first p => cheap p ∧ q ≤ 16*fee*logFactor k*decrease k sizes
      | .prepared a => TestHistory v g sig a.signature a.tests ∧
        (∃ e logs, a.width=(classes e).card ∧ good e logs a.value) ∧
        q ≤ 512*fee*logFactor k*billed a.value := by
  obtain ⟨r,eq,ok⟩ := divide_spec sig _ _ cheap usable good first funded initial step advance path
  refine ⟨r,eq,?_⟩
  cases r with
  | first p =>
    obtain ⟨good,bound⟩ := ok
    have pay := Nat.mul_le_mul_left (fee*logFactor k) (first_pass_charge sizes pop hs hsk outside)
    exact ⟨good,by nlinarith only [bound,pay]⟩
  | prepared a =>
    obtain ⟨hist,⟨e,logs,width,good⟩,bound⟩ := ok
    rw [width] at bound
    have pay := Nat.mul_le_mul_left (2*fee*logFactor k) (charge e logs _ good)
    exact ⟨hist,⟨e,logs,width,good⟩,by nlinarith only [bound,pay]⟩

end
end Cake.SingleLog.Attempts
