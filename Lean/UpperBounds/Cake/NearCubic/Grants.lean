import Cake.NearCubic.PhysicalCut
import Cake.NearCubic.Retirement

/-! The successive physical grants of Section 1. The outcome retains the ordered
parts and the leftover bank. Its certificate records the actual physical split at
each step, and all agents' readings, including for agents with null intervals. -/
namespace Cake.NearCubic.Physical
noncomputable section
variable {n : ℕ}

abbrev Stock (n : ℕ) := List (Cell n)
abbrev Grants (n : ℕ) := List (Stock n) × Stock n

def grants (r : Fin n) : List ℝ → Stock n → Dialogue (Fin n) (Grants n)
  | [], bank => .ret ([],bank)
  | a :: amounts, bank => (split r a bank).bind fun lr =>
      (grants r amounts lr.2).bind fun rest => .ret (lr.1 :: rest.1,rest.2)

inductive Distributed (v : Fin n → Valuation) (r : Fin n) :
    List ℝ → Stock n → Grants n → Prop where
  | nil (bank) : Sound v bank → Distributed v r [] bank ([],bank)
  | cons {a amounts bank left right parts rest} :
    spec v r a bank (left,right) → Distributed v r amounts right (parts,rest) →
    Distributed v r (a::amounts) bank (left::parts,rest)

theorem grants_checked (v : Fin n → Valuation) (r : Fin n) (amounts : List ℝ) (bank : Stock n)
    (ledger : Sound v bank) (nn : ∀ a ∈ amounts, 0 ≤ a) (fits : amounts.sum ≤ total r bank) :
    Dialogue.Checked v (Distributed v r amounts bank) (amounts.length*(n+1)) (grants r amounts bank) := by
  induction amounts generalizing bank with
  | nil => exact .ret (.nil _ ledger)
  | cons a as ih =>
    have nn' : ∀ z ∈ as, 0 ≤ z := fun z hz => nn z (List.mem_cons_of_mem _ hz)
    have hsum : 0 ≤ as.sum := List.sum_nonneg nn'
    have aval := nn a (by simp)
    have fitsA : a ≤ total r bank := by simp only [List.sum_cons] at fits; linarith
    rw [List.length_cons, Nat.succ_mul, Nat.add_comm]
    apply (split_checked v r a bank ledger aval fitsA).bind
    rintro ⟨L,R⟩ hsplit
    have right := hsplit.2.1
    have refval := hsplit.2.2.2.1
    have conserve := hsplit.2.2.2.2
    have remains : as.sum ≤ total r R := by
      have hh := conserve r
      simp only [List.sum_cons] at fits
      dsimp only at refval hh
      linarith
    simpa using (ih R right nn' remains).bind
      (fun rest => Dialogue.ret (L::rest.1,rest.2)) (n := 0)
      (p' := Distributed v r (a::as) bank) (by
        rintro ⟨_,_⟩ tail; exact .ret (.cons hsplit tail))

theorem Distributed.ledger {v : Fin n → Valuation} {r : Fin n} {amounts bank out}
    (d : Distributed v r amounts bank out) :
    (∀ p ∈ out.1, Sound v p) ∧ Sound v out.2 := by
  induction d with
  | nil _ h => exact ⟨by simp,h⟩
  | cons h _ ih =>
    exact ⟨fun _ hp => (List.mem_cons.mp hp).elim (fun e => e ▸ h.1) (ih.1 _),ih.2⟩

theorem Distributed.reference {v : Fin n → Valuation} {r : Fin n} {amounts bank out}
    (d : Distributed v r amounts bank out) :
    out.1.map (total r) = amounts := by
  induction d with
  | nil => rfl
  | cons h _ ih => exact List.cons_eq_cons.mpr ⟨h.2.2.2.1,ih⟩

theorem Distributed.conservation {v : Fin n → Valuation} {r : Fin n} {amounts bank out}
    (d : Distributed v r amounts bank out) (i : Fin n) :
    (out.1.map (total i)).sum + total i out.2 = total i bank := by
  induction d with
  | nil => simp
  | cons h _ ih =>
    simp only [List.map_cons,List.sum_cons,add_assoc]
    rw [ih]; exact h.2.2.2.2 i

/-- If the physical amounts track the reference amounts in all rows, a marked
edge is protected by its holder against every possible use of the leftover. -/
theorem grant_comparison {v : Fin n → Valuation} {r : Fin n} {amounts bank out}
    (d : Distributed v r amounts bank out) (i : Fin n) {j m : ℕ}
    (hj : j < out.1.length) (hm : m < out.1.length)
    {oldM oldJ pM pJ common h τ : ℝ} (pos : 0 < h) (lo : 0 ≤ τ) (hi : τ ≤ 1)
    (sizeM : total r out.1[m] = pM + common) (sizeJ : total r out.1[j] = pJ + common)
    (reserve : total r bank - amounts.sum = h/20)
    (em : |total i out.1[m] - total r out.1[m]| ≤ τ*(h/20)/10)
    (ej : |total i out.1[j] - total r out.1[j]| ≤ τ*(h/20)/10)
    (eb : |total i out.2 - total r out.2| ≤ τ*(h/20)/10)
    (support : oldJ + pJ ≤ oldM + pM) :
    0 < total i out.2 ∧
    oldJ + total i out.1[j] - (oldM + total i out.1[m]) ≤ τ * total i out.2 ∧
    (h ≤ oldM + pM - (oldJ + pJ) →
      total i out.2 ≤ oldM + total i out.1[m] - (oldJ + total i out.1[j])) := by
  have cons := d.conservation r
  rw [d.reference] at cons
  have rem : total r out.2 = h/20 := by linarith
  rw [sizeM] at em; rw [sizeJ] at ej; rw [rem] at eb
  exact checked_payment pos lo hi em ej eb support

end
end Cake.NearCubic.Physical
