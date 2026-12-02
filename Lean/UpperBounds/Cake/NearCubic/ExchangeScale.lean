import Cake.NearCubic.ExchangePrepare

/-! The numerical thresholds and measured discrepancy alternatives in §3.
Physical masses are divided by the particular buyer's original bank value. -/
namespace Cake.NearCubic.Slots
open Physical Dialogue Finset
open Classical
noncomputable section
variable {n : ℕ} [NeZero n]

def coarseRate (N : ℝ) := 1/N^3000
def fineRate (N : ℝ) := coarseRate N/N^160
def mintTolerance (N : ℝ) := 1/N^5000

theorem rates {N : ℝ} (hN : 2 ≤ N) :
    0 < coarseRate N ∧ 0 ≤ fineRate N ∧ 0 ≤ mintTolerance N ∧
    mintTolerance N / coarseRate N = 1/N^2000 ∧
    mintTolerance N / coarseRate N < 1-mintTolerance N := by
  have pos : 0 < N := by linarith
  have eq : N^5000 = N^3000 * N^2000 := (pow_add N 3000 2000)
  have cancel : mintTolerance N / coarseRate N = 1/N^2000 := by
    unfold mintTolerance coarseRate
    rw [eq]
    field_simp
  have big (r : ℕ) (lr : 2 ≤ r) : 4 ≤ N^r := by
    calc (4:ℝ) ≤ N^2 := by nlinarith
         _ ≤ _ := pow_le_pow_right₀ (by linarith) lr
  have tiny (r : ℕ) (lr : 2 ≤ r) : (1:ℝ)/N^r ≤ 1/4 :=
    (div_le_iff₀ (pow_pos pos r)).mpr (by linarith [big r lr])
  refine ⟨by unfold coarseRate; positivity,by unfold fineRate coarseRate; positivity,
    by unfold mintTolerance; positivity,cancel,?_⟩
  rw [cancel]; unfold mintTolerance
  linarith [tiny 5000 (by decide),tiny 2000 (by decide)]

/-- The first phase of §3, with the precise count and rates from the paper.
The output lists `1000*n` consecutive slots. At a nontrivial threshold the
reserve and its vector of actual readings are included in the result. -/
theorem original_prepare (v : Fin n → Valuation) (C : List (Cell n)) (s : Sound v C)
    (bank : ∀ i, 0 < total i C) :
    let m := 1000*n-1
    let N := (1000*n : ℕ)
    Checked v (PrepareSpec v C m (coarseRate N) (fineRate N) (mintTolerance N) n (20*n))
      (2*n*(m+1)+2*n*((((n*m^2)^3).log2)+1))
      (prepareStock C m (coarseRate N) (fineRate N) (mintTolerance N) n (20*n)) := by
  have hn := NeZero.pos n
  have two : (2:ℝ) ≤ ((1000*n : ℕ) : ℝ) := by exact_mod_cast (show 2 ≤ 1000*n by omega)
  obtain ⟨q,η,e,_,cap⟩ := rates two
  exact prepareStock_checked v C s bank _ q η e cap (by omega) (by omega)

/-- A cap-attaining buyer and an oversize debtor certify a relative
disagreement in the whole slot itself. -/
theorem mint_discrepancy {N A B cA cB ε : ℝ} (n0 : 0 < N) (a0 : 0 < A) (b0 : 0 < B)
    (winner : cA=0) (loser : (B/N)*ε < cB) :
    ε/N < (A/N-cA)/A - (B/N-cB)/B := by
  have eq : (A/N-cA)/A - (B/N-cB)/B = cB/B := by rw [winner]; field_simp; ring
  rw [eq]
  apply (lt_div_iff₀ b0).mpr
  linarith [show (ε/N)*B = B/N*ε by ring]

/-- A returned threshold has a positive-reserve witness of size at most
`F_i/N^2000`. Any buyer exceeding the prescribed reserve cap then witnesses
a discrepancy of at least `1/N^1001` in original bank units. -/
theorem reserve_scale {I S : Type*} {N : ℝ} (hN : 2 ≤ N)
    (V : I → ℝ) (positive : ∀ i, 0 < V i) (b : I → ℝ)
    (w : I → S → ℝ) (cost : ∀ i s, 0 ≤ w i s ∧ w i s ≤ (V i/N)*mintTolerance N)
    (touch : ∃ s t i, 0 < |w i s-w i t| ∧ |w i s-w i t| = coarseRate N*b i) :
    ∃ i, 0 < b i ∧ b i ≤ (V i/N)/N^2000 ∧
      ∀ j, 2*(V j/N)/N^1000 < b j → 1/N^1001 < b j/V j - b i/V i := by
  obtain ⟨qpos,_,_,ratio,_⟩ := rates hN
  obtain ⟨s,t,i,pos,eq⟩ := touch
  have n0 : 0 < N := by linarith
  have bi : 0 < b i := by
    have := eq ▸ pos
    exact pos_of_mul_pos_right this qpos.le
  have d : |w i s-w i t| ≤ (V i/N)*mintTolerance N := by
    apply abs_le.mpr
    constructor <;> linarith [(cost i s).1,(cost i s).2,(cost i t).1,(cost i t).2]
  have le : b i ≤ (V i/N)/N^2000 := by
    have h := (le_div_iff₀ qpos).mpr (by linarith [eq] : b i*coarseRate N ≤ (V i/N)*mintTolerance N)
    have form : (V i/N)*mintTolerance N/coarseRate N = (V i/N)*(mintTolerance N/coarseRate N) := by ring
    rw [form,ratio] at h
    simpa only [div_eq_mul_inv,one_mul] using h
  refine ⟨i,bi,le,?_⟩
  intro j hj
  have p1001 : N^1001 = N^1000*N := pow_succ N 1000
  have p2000 : N^1000 ≤ N^2000 := pow_le_pow_right₀ (by linarith) (by decide)
  have ri : b i/V i ≤ 1/N^1001 := by
    apply (div_le_iff₀ (positive i)).mpr
    have weak := div_le_div_of_nonneg_left (div_nonneg (positive i).le n0.le) (pow_pos n0 1000) p2000
    apply le.trans (weak.trans_eq ?_)
    rw [p1001]; ring
  have rj : 2/N^1001 < b j/V j := by
    apply (lt_div_iff₀ (positive j)).mpr
    apply lt_of_eq_of_lt _ hj
    rw [p1001]; ring
  rw [show (2:ℝ)/N^1001 = 2*(1/N^1001) by ring] at rj
  linarith

/-- The measured branch either has a separating reserve in original bank
units or all reserve entries satisfy the input cap for the pricing cases. -/
theorem measured_reserve_alternative {n m : ℕ} [NeZero n]
    (v : Fin n → Valuation) (C : List (Cell n)) (bank : ∀ i, 0 < total i C)
    {out : List (Slice n)} {b : Fin n → ℝ} {x : ℝ} {p : PrivatePlan (Fin m)}
    {N : ℝ} (hN : 2 ≤ N) (Nsize : N = (m+1 : ℕ)) {η : ℝ} {k r : ℕ}
    (ready : PrepareSpec v C m (coarseRate N) η (mintTolerance N) k r (out,.planned (.measured x b p))) :
    (∃ i, 0 < b i ∧ b i ≤ quota C m i/N^2000) ∧
    ((∃ i j, 1/N^1001 < b j/total j C - b i/total i C) ∨ ∀ i, b i ≤ 2*quota C m i/N^1000) := by
  obtain ⟨sz,trace,_,tiny,_,_,_,_,eq⟩ := ready
  have qeq (i) : quota C m i = total i C/N := by simp only [quota,Nsize]
  have cost (i) (s : Fin m) : 0 ≤ stockValues C m out i s ∧
      stockValues C m out i s ≤ total i C/N * mintTolerance N := by
    have smem := slot_mem (out := out) (j := s.succ.val) (by rw [sz]; exact s.succ.isLt)
    refine ⟨((trace.costs _ smem).1 i).1,?_⟩
    rw [← qeq]
    exact le_of_not_gt (tiny (i,s.succ))
  obtain ⟨i,bi,cap,mismatch⟩ := reserve_scale hN (fun i => total i C) bank b
    (stockValues C m out) cost eq
  refine ⟨⟨i,bi,by simpa only [qeq] using cap⟩,?_⟩
  by_cases all : ∀ i, b i ≤ 2*quota C m i/N^1000
  · exact Or.inr all
  · push_neg at all
    obtain ⟨j,large⟩ := all
    exact Or.inl ⟨i,j,mismatch j (by simpa only [qeq] using large)⟩

/-- The observed large debit branch itself certifies a discrepancy in the
same physical slot because another buyer values it at her full quota. -/
theorem observed_mint_discrepancy {n m : ℕ} [NeZero n]
    (v : Fin n → Valuation) (C : List (Cell n)) (bank : ∀ i, 0 < total i C)
    {out : List (Slice n)} {q η ε : ℝ} {k r : ℕ} {a : Fin n × Fin (m+1)}
    (ready : PrepareSpec v C m q η ε k r (out,.discrepancy a)) :
    ∃ h, ε/((m+1 : ℕ) : ℝ) <
      ((sliceAt out a.2.val).next h - (sliceAt out a.2.val).prev h)/total h C -
      ((sliceAt out a.2.val).next a.1 - (sliceAt out a.2.val).prev a.1)/total a.1 C := by
  obtain ⟨_,_,_,large,i,capped⟩ := ready
  refine ⟨i,?_⟩
  have hh := mint_discrepancy (N := ((m+1 : ℕ) : ℝ)) (by positivity) (bank i) (bank a.1) capped large
  unfold Slice.cost quota at hh
  simpa only [sub_sub_cancel] using hh

end
end Cake.NearCubic.Slots
