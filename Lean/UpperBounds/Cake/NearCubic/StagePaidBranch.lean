import Cake.NearCubic.StagePayment
import Cake.NearCubic.PhysicalMedian

/-! The two concrete outcomes of the Lemma 5 grant dialogue. A discrepancy
returns an actual measured subpart for Lemma 4. A clean trial protects every
deleted edge by a surviving matched label against every future allocation. -/
namespace Cake.NearCubic.Stage
open Physical Dialogue Matching Finset
open scoped BigOperators
open Classical
noncomputable section
variable {n : ℕ} [NeZero n]

theorem part_bounds (v : Fin n → Valuation) (bank : Stock n) (r : Fin n)
    {amounts : List ℝ} {out : Grants n} (dist : Distributed v r amounts bank out)
    (pos : ∀ i, 0 < total i bank) (part : Option (Fin n)) :
    ∀ i, 0 ≤ share bank out i part ∧ share bank out i part ≤ 1 := by
  intro i
  have ledger := dist.ledger
  have nn : ∀ z ∈ out.1.map (total i), 0 ≤ z := by
    intro z h; obtain ⟨P,hp,rfl⟩ := List.mem_map.mp h
    exact total_nonneg v P (ledger.1 P hp) i
  have rem := total_nonneg v out.2 ledger.2 i
  have cons := dist.conservation i
  have cap : 0 ≤ total i (payPart out part) ∧ total i (payPart out part) ≤ total i bank := by
    cases part with
    | none => exact ⟨rem,by change total i out.2 ≤ _; linarith [List.sum_nonneg nn]⟩
    | some j =>
      by_cases val : j.val < out.1.length
      · have hm : total i out.1[j.val] ∈ out.1.map (total i) :=
          List.mem_map_of_mem (List.getElem_mem val)
        have cap := List.single_le_sum nn _ hm
        simp only [payPart,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem val,Option.getD_some]
        exact ⟨nn _ hm,by linarith⟩
      · have h := List.getElem?_eq_none (l := out.1) (i := j.val) (by omega)
        simp [payPart,List.getD_eq_getElem?_getD,h,total]
        exact (pos i).le
  exact ⟨div_nonneg cap.1 (pos i).le,(div_le_one (pos i)).mpr cap.2⟩

/-- A failing inspection supplies an explicit fractional proposal on that
grant and its complement in the original bank. -/
theorem failed_payment_split (v : Fin n → Valuation) (bank : Stock n) (r : Fin n) (p : Fin n → ℝ)
    (G D : Fin n → Fin n → Prop) (fixed : Fin n → Fin n → ℝ) (M : Equiv.Perm (Fin n))
    {τ h : ℝ} (τ0 : 0 < τ) (hp : 0 < h) (pos : ∀ i, 0 < total i bank)
    (p0 : ∀ j, 0 ≤ p j) (bill : ∑ j, p j ≤ 1/4) (sup : Supports G fixed M p)
    {out : Grants n} {w : Fin n × Option (Fin n)} (failed : PaySpec v bank r p G D fixed M τ h (out,some w)) :
    let z := fun i => share bank out i w.2
    let d := τ*(h/20)/10
    let k : ℝ := Fintype.card (Fin n)
    Nonempty (Seed Bool (fun i j => G i (M j)) (fun i j => fixed i (M j))
      (bitMass z) τ (d/(4*(k+1))/(128*k))) := by
  let z := fun i => share bank out i w.2
  let d := τ*(h/20)/10
  have dp : 0 < d := by dsimp [d]; positivity
  have fail : d < |z w.1-z r| := failed.2
  have span : ∃ i j, d ≤ z j-z i := by
    rcases lt_abs.mp fail with h|h
    · exact ⟨r,w.1,h.le⟩
    · exact ⟨w.1,r,by linarith⟩
  exact measured_split _ _ (fun j => p (M j)) z dp τ0.le (part_bounds v bank r failed.1 pos _) span
    (fun j => p0 _) (by simpa [Equiv.sum_comp] using bill) (fun i j edge => sup i _ edge)

/-- The final value may incorporate any future placement of the remaining
bank. The previous matched label is still an open witness for each removed edge. -/
theorem clean_payment_retirement (v : Fin n → Valuation) (bank : Stock n) (r : Fin n)
    (p : Fin n → ℝ) (G D : Fin n → Fin n → Prop) (fixed : Fin n → Fin n → ℝ)
    (M : Equiv.Perm (Fin n)) {τ h : ℝ} {out : Grants n}
    (paid : PaySpec v bank r p G D fixed M τ h (out,none)) (final : Fin n → Fin n → ℝ)
    (lower : ∀ i j, postFixed bank out fixed i j ≤ final i j)
    (upper : ∀ i j, final i j ≤ postFixed bank out fixed i j + share bank out i none) :
    Retirement G (fun i j => G i j ∧ ¬D i j) final := by
  obtain ⟨_,stays,_,_,protect⟩ := paid
  refine ⟨fun _ _ e => e.1,?_⟩
  intro i j orig lost
  have removed : D i j := by by_contra h; exact lost ⟨orig,h⟩
  refine ⟨M i,stays i,?_⟩
  linarith [protect i j removed,lower i (M i),upper i j]

end
end Cake.NearCubic.Stage
