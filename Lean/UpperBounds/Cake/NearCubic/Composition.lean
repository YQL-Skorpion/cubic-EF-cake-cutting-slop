import Cake.NearCubic.Recursion
import Cake.NearCubic.Initial
import Cake.NearCubic.CertificateBound

/-! A local interface for completing Theorem 1. Instantiating this structure
requires one common deterministic stage program for all profiles and all
legal replies at the given population size. The recursion, initial
normalization, and passage to the uniform query bound are proved here. -/
namespace Cake.NearCubic
open Dialogue Recursion
noncomputable section

structure LocalStages (n : ℕ) (ρ base fee : ℝ) where
  State : Type
  machine : Machine (Fin n) State (Allocation (Fin n))
  initial : State
  population : machine.buyers initial = n
  initialCount : machine.certs initial = Fintype.card (Certificates.Certificate (fun _ _ : Fin n => True))
  ready : (Fin n → Valuation) → State → Prop
  correct : (Fin n → Valuation) → State → Allocation (Fin n) → Prop
  start : ∀ v, (∀ i, (v i).mass 0 1=1) → ready v initial
  finish : ∀ v X, correct v initial X → Complete X ∧ IsEnvyFree v X
  localStep : ∀ v s, ready v s → ∀ u q, Completes v (machine.stage s) u q →
    Certified machine (ready v) (correct v) ρ base fee s u q

theorem upper_bound_of_local_stages {ρ base fee : ℝ} (hρ : 0<ρ) (hlt : ρ<1) (hb : 0≤base) (hf : 0≤fee)
    (stages : ∀ n, 0<n → Nonempty (LocalStages n ρ base fee)) : NearCubicUpperBound := by
  let C := ⌈base*(10/(-Real.log ρ)+2)+2*fee⌉₊
  let cost := fun n : ℕ => C*n^3*(1+n.log2)^2
  let family n hn := Classical.choice (stages n hn)
  let program := fun n hn => (family n hn).machine.run (family n hn).initial
  have mono : Monotone cost := by
    intro a b hab; dsimp [cost]
    gcongr
    simp only [Nat.log2_eq_log_two]; exact Nat.log_mono_right hab
  have correct (n : ℕ) (hn : 0<n) (v : Fin n → Valuation) (norm : ∀ i, (v i).mass 0 1=1) :
      Checked v (fun X => Complete X ∧ IsEnvyFree v X) (cost n) (program n hn) := by
    let S := family n hn
    apply checked_of_completes
    intro X q done
    obtain ⟨valid,tree⟩ := S.machine.certify v (S.ready v) (S.correct v) hlt (S.localStep v)
      S.initial (S.start v norm) done
    rw [S.population,S.initialCount] at tree
    refine ⟨S.finish v X valid,?_⟩
    exact Certificates.nat_query_bound hn (fun _ _ : Fin n => True) (Equiv.refl _) (fun _ => trivial)
      (fun _ _ => Relation.ReflTransGen.single trivial) hρ hlt hb hf tree
  refine ⟨C+1,?_⟩
  intro n hn
  have valid := Initial.normalized_input hn program cost mono correct
  refine ⟨(Initial.normalize hn program).compile,?_⟩
  intro v h path
  have old := valid v h path
  refine ⟨old.1,fun q ask => (old.2 q ask).trans_le ?_⟩
  have h₁ : n ≤ n^3 := Nat.le_self_pow (by decide) n
  have h₂ : n^3 ≤ n^3*(1+n.log2)^2 := Nat.le_mul_of_pos_right _ (by positivity)
  dsimp [cost]
  nlinarith

end
end Cake.NearCubic
