import Cake.SingleLog.SimultaneousScatter

/-! Inverse-polynomial margins and the certificate decrease for a real
comparable-stock witness. Each chosen pair starts one complete parent on
each side. Only the quiet paid matching is used for the baseline. -/
namespace Cake.SingleLog.Markets.ScatterSupply
open NearCubic NearCubic.Physical NearCubic.Stage NearCubic.Matching NearCubic.Certificates
open NearCubic.Exchange NearCubic.Slots Finset Classical
noncomputable section
variable {n b : ℕ} {s : Market n}
variable (z : ScatterSupply s)

theorem comparable_choice (v : Equiv.Perm (Fin s.k)) (feas : Feasible s.graph v) (k2 : 2≤s.k)
    (level : 3179≤b) {ρ : ℝ} (ratio : 5/6 ≤ ρ)
    (positive : ∀ i,0<total i z.reserve)
    (quiet : ∀ i j, s.graph i j → z.original i j ≤ z.original i (v i) +
        8*(1000*s.k:ℝ)*((1000*(s.k:ℝ))^25*coarseRate (1000*s.k)))
    (width : ∀ i a d j l, |z.value a j i-z.value d l i| ≤ coarseRate (1000*s.k))
    (far : ∀ j, ∃ i, fineRate (1000*s.k) ≤ |z.value false j i-z.value true j i|)
    (sign : ∀ j, (∃ i, 0 ≤ z.value false j i-z.value true j i) ∧
      ∃ i, z.value false j i-z.value true j i ≤ 0) : Nonempty (z.Choice b ρ) := by
  letI : NeZero s.k := ⟨s.positive.ne'⟩
  let k : ℝ := s.k
  let N := 1000*k
  let q := coarseRate N
  let η := fineRate N
  let t := N^25*q
  let u := η/(4*k)/k
  have hk : 2≤k := by dsimp [k]; exact_mod_cast k2
  have N0 : 0<N := by dsimp [N]; linarith
  have q0 : 0≤q := by dsimp [q,coarseRate]; positivity
  have ep : 0<η := by dsimp [η,fineRate,coarseRate]; positivity
  have room := comparable_cash hk (show N=1000*k from rfl)
  obtain ⟨hp,lower,cap⟩ := room
  let minPos (i : Fin s.k) : Bool × Fin s.k :=
    (univ.exists_min_image (fun j : Bool × Fin s.k => z.value j.1 j.2 i) univ_nonempty).choose
  let low (i : Fin s.k) := z.value (minPos i).1 (minPos i).2 i
  have band (a j i) : low i ≤ z.value a j i ∧ z.value a j i ≤ low i+q := by
    refine ⟨(univ.exists_min_image (fun j : Bool × Fin s.k => z.value j.1 j.2 i) univ_nonempty).choose_spec.2
      (a,j) (mem_univ _),?_⟩
    have h := (abs_le.mp (width i a (minPos i).1 j (minPos i).2)).2
    change _ ≤ z.value (minPos i).1 (minPos i).2 i+q
    linarith
  let old := fun i j => z.value false j i+z.value true j i
  have oldBand (i j) : 2*low i ≤ old i j ∧ old i j ≤ 2*(low i+q) := by
    dsimp only [old]
    constructor <;> linarith [(band false j i).1,(band true j i).1,(band false j i).2,(band true j i).2]
  obtain ⟨π,bits,O,p,opt,nn,supp,bill,margin,hits⟩ := comparable_progress s.graph z.base
    (z.value false) (z.value true) old v feas q0 ep (by positivity : 0≤8*N*t) low quiet oldBand
    (band false) (band true) far sign (by simpa only [Fintype.card_fin] using cap)
  simp only [Fintype.card_fin] at margin hits
  let A := placedTable z.base (z.value false) (z.value true) π bits
  let D := Stage.marked s.graph A O u
  have quote : FineRetire.Quote s.graph D A (u/k) :=
    ⟨O,p,opt,nn,supp,bill,fun i j ok => ⟨ok.1,margin i j ok.1 ok.2⟩⟩
  have count := remaining_count s.graph A O u 6 (by simpa only [Fintype.card_fin] using hits)
  have h1 : u/k≤1 := by
    have k1 : 1≤k := by linarith
    have p0 : 0≤8*N*t+4*q+u/k := by positivity
    have power : 1 ≤ k^3 := one_le_pow₀ k1
    have bound := mul_le_mul_of_nonneg_right power p0
    linarith [show 0 ≤ 8*N*t by positivity]
  refine ⟨⟨π,bits,D,u/k,hp,h1,payMargin_lower s.positive (by simpa only [one_div] using lower) level,
    z.table π bits ▸ quote,?_⟩⟩
  have clean : (6:ℝ)*Fintype.card (Certificate (fun i j => s.graph i j ∧ ¬D i j))+s.count≤6*s.count := by
    exact_mod_cast count
  have nonnegative : (0:ℝ)≤s.count := by positivity
  linarith [mul_le_mul_of_nonneg_right ratio nonnegative]

end
end Cake.SingleLog.Markets.ScatterSupply
