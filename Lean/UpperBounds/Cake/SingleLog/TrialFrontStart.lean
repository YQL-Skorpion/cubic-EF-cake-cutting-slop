import Cake.SingleLog.TrialFrontForeground
import Cake.SingleLog.TrialFrontRetained

/-! A no-alarm slot-mint report supplies all hypotheses for two real ordinary
payments on a balanced placement in the normalized current bank. -/
namespace Cake.SingleLog.TrialFront
open Cake.NearCubic Cake.NearCubic.Physical Cake.NearCubic.Parking Cake.NearCubic.Slots
open Cake.NearCubic.Stage Cake.NearCubic.Matching Cake.NearCubic.TrialAudit
open Classical Finset
noncomputable section
variable {n m : ℕ} [NeZero n]

abbrev eligible (plan : StockResult n (Fin m)) := usable plan

def reserveCut (C : Parent n) (ss : List (Slots.Slice n)) : StockResult n (Fin m) → Parent n × Parent n
  | .exact _ => ([],parentAt C ss 0)
  | .measured x b _ => recordedCut (parentAt C ss 0) x b

def startData (C : Parent n) (ss : List (Slots.Slice n)) (plan : StockResult n (Fin m))
    (old : Fin n → Fin n → ℝ) (recipient : Fin n) :=
  (selectLayout plan).map fun e => mintData C ss e (reserveCut C ss plan) old recipient

structure Started (C : Parent n) (ss : List (Slots.Slice n)) (plan : StockResult n (Fin m))
    (old : Fin n → Fin n → ℝ) (recipient : Fin n) (D : ParkingData n) : Prop where
  names : ∃ e : Address n ≃ Fin (m+1), LayoutRules plan e ∧
    D=mintData C ss e (reserveCut C ss plan) old recipient

def scale (n : ℕ) : ℝ := 1000*n

private theorem debit_budget {N F : ℝ} (N2 : 2≤N) (Fdef : F=1/N) :
    F*mintTolerance N ≤ F/N^10 ∧ 2*F/N^1000 ≤ F/N^10 ∧ 1/N^12 + N*(F*mintTolerance N) ≤ F/N^8 := by
  have N0 : 0<N := by linarith
  have N1 : 1≤N := by linarith
  have F0 : 0<F := Fdef ▸ one_div_pos.mpr N0
  have mono (a b : ℕ) (ab : a≤b) := pow_le_pow_right₀ N1 ab
  have first : F/N^5000≤F/N^10 := div_le_div_of_nonneg_left F0.le (by positivity) (mono _ _ (by decide))
  have two (k : ℕ) (pos : 1≤k) : 2≤N^k := N2.trans (by simpa using mono _ _ pos)
  have d : 2*F/N^1000≤F/N^10 := by
    rw [show N^1000=N^10*N^990 by ring, div_mul_eq_div_div]
    apply (div_le_iff₀ (pow_pos N0 _)).mpr
    rw [div_mul_eq_mul_div]
    apply (div_le_div_iff_of_pos_right (by positivity)).mpr
    nlinarith only [mul_le_mul_of_nonneg_left (two 990 (by decide)) F0.le]
  have z : N*(F*mintTolerance N)=1/N^5000 := by rw [Fdef]; unfold mintTolerance; field_simp
  have tiny : (1:ℝ)/N^5000≤1/N^12 := one_div_le_one_div_of_le (by positivity) (mono _ _ (by decide))
  refine ⟨by simpa [mintTolerance,div_eq_mul_inv] using first,d,?_⟩
  rw [z,Fdef,div_div,←pow_succ']
  have hump : 1/N^12+1/N^12≤1/N^9 := by
    rw [←two_mul,show N^12=N^9*N^3 by ring,div_mul_eq_div_div]
    rw [mul_div_assoc',div_le_iff₀ (pow_pos N0 _),div_mul_eq_mul_div]
    rw [←mul_div_assoc]
    apply (div_le_div_iff_of_pos_right (by positivity)).mpr
    linarith only [two 3 (by decide)]
  linarith only [hump,tiny]

private theorem residual_cap (v : Fin n → Valuation) (C : Parent n) (ledger : Sound v C)
    (ss : List (Slots.Slice n)) (plan : StockResult n (Fin m)) {N : ℝ}
    (size : (m+1:ℕ)=N) (unit : ∀ i, total i C=1)
    (valid : PrepareSpec v C m (coarseRate N) (fineRate N) (mintTolerance N) n (20*n) (ss,.planned plan))
    (i : Fin n) : total i (residue C ss) ≤ N*((1/N)*mintTolerance N) := by
  let F : ℝ := 1/N
  have qeq : ∀ j, quota C m j=F := fun j => by simp only [quota,unit,size,F]
  have physical := indexed_mint v C ledger valid.1 valid.2.1
  have wm := physical.2.2.2.2 ℝ _ (byValue (v i))
  simp only [cells_actual (physical.1 _),cells_actual physical.2.1,cells_actual ledger,unit] at wm
  have slot := (planned_stock v C ledger plan valid).1 i
  have lower (j : Fin (m+1)) : F-F*mintTolerance N ≤ total i (parentAt C ss j.val) := by
    have h := (slot j).2; rw [qeq] at h; linarith
  have all := sum_le_sum (s:=univ) (fun j _ => lower j)
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,size] at all
  have N0 : N≠0 := by rw [←size]; positivity
  have eq : N*F=1 := by dsimp [F]; field_simp
  change total i (residue C ss) ≤ N*(F*mintTolerance N)
  nlinarith only [all,wm,eq]

structure Equipped (v : Fin n → Valuation) (D : ParkingData n) (G : Fin n → Fin n → Prop)
    (B : Equiv.Perm (Fin n)) : Prop where
  physical : PhysicalReady D v
  small : ∀ i a, 0≤1/scale n-total i (D.stock a) ∧ 1/scale n-total i (D.stock a)≤(1/scale n)/(scale n)^10
  reserve : ∀ i, total i D.reserve≤(1/scale n)/(scale n)^10
  old : NearFavorite G D.base B ((1/scale n)/(scale n)^8)

/-- The selector only uses the recorded decision and numeric ledger. Its
geometric hypotheses follow from the mint, including the cached reserve cut. -/
theorem startData_checked (v : Fin n → Valuation) (C : Parent n) (ledger : Sound v C)
    (unit : ∀ i, total i C=1) (ss : List (Slots.Slice n)) (plan : StockResult n (Fin m))
    (G : Fin n → Fin n → Prop) (old : Fin n → Fin n → ℝ) (B : Equiv.Perm (Fin n))
    (near : NearFavorite G old B (tolerance n)) (recipient : Fin n)
    (size : m+1=1000*n)
    (valid : PrepareSpec v C m (coarseRate (scale n)) (fineRate (scale n)) (mintTolerance (scale n)) n (20*n) (ss,.planned plan))
    (quiet : inspect C (scale n) (.planned plan) = none) :
    ∃ D, startData C ss plan old recipient=some D ∧ Started C ss plan old recipient D ∧ Equipped v D G B := by
  let N := scale n
  have kr : 1≤(n:ℝ) := by exact_mod_cast NeZero.pos n
  have N2 : 2≤N := by dsimp [N,scale]; linarith
  have idx : ((m+1:ℕ):ℝ)=N := by rw [size]; simp [N,scale]
  have F0 : 0<1/N := one_div_pos.mpr (by linarith)
  have quotaEq (i) : quota C m i=1/N := by simp only [quota,unit,idx]
  have budget := debit_budget N2 (show (1/N:ℝ)=1/N from rfl)
  let cut := reserveCut C ss plan
  have mint := indexed_mint v C ledger valid.1 valid.2.1
  have first : Sound v (parentAt C ss 0) := mint.1 0
  have facts : (∃ f : Fin 9 × Fin n ↪ Fin m, ∀ a, eligible plan (f a)) ∧
      Sound v cut.1 ∧ Sound v cut.2 ∧
      Split ((parentAt C ss 0).map Cell.interval) (cut.1.map Cell.interval) (cut.2.map Cell.interval) ∧
      ∀ i, total i cut.1≤(1/N)/N^10 := by
    rcases no_alarm_stock v C size valid quiet with ⟨D,h,layers,_⟩|⟨x,b,p,h,layers,cap,_⟩
    · cases h
      exact ⟨layers,by simp [cut,reserveCut,Sound],first,.start _,fun i => by
        change 0≤(1/N)/N^10; positivity⟩
    · cases h
      have observed := valid.2.2.2.2
      have divided := first_prefix v C ledger valid.1 valid.2.1 x b observed.2.1.le observed.2.2.1
      refine ⟨layers,divided.1,divided.2.1,divided.2.2.1,?_⟩
      intro i
      have eq := (divided.2.2.2 i).1
      have prior := first_prefix_value v C valid.1 valid.2.1 x observed.2.1.le i
      change total i (recordedCut (parentAt C ss 0) x b).1≤_
      rw [eq,←prior,←observed.2.2.1 i]
      exact (by simpa only [quotaEq] using cap i : b i≤2*(1/N)/N^1000).trans budget.2.1
  have hasPairs : Nominated plan := by
    cases plan with
    | exact => trivial
    | measured x b p =>
      have validPlan := valid.2.2.2.2.2.2.2.1
      have enough := validPlan.1
      have detail := validPlan.2
      split at detail
      · exact ⟨_,detail.2.1,enough⟩
      · exact ⟨_,detail.2.1,enough⟩
  obtain ⟨e,selected,allowed⟩ := selectLayout_checked plan size facts.1 hasPairs
  let D := mintData C ss e cut old recipient
  refine ⟨D,by simp [startData,selected,D,cut],⟨e,allowed,rfl⟩,
    mintData_ready v C ledger ss valid.1 valid.2.1 e allowed.1 cut old recipient facts.2.1 facts.2.2.1 facts.2.2.2.1,?_,facts.2.2.2.2,?_⟩
  · intro i a
    have raw := (planned_stock v C ledger plan valid).1 i (e a)
    rw [quotaEq] at raw
    exact ⟨raw.1,raw.2.trans budget.1⟩
  · have rest := leftover_shortfall G old B (fun i => total i (residue C ss)) recipient near
        (fun i => Physical.total_nonneg v _ mint.2.1 i)
        (residual_cap v C ledger ss plan idx unit valid)
    intro i j edge
    exact (rest i j edge).trans (add_le_add le_rfl budget.2.2)

end
end Cake.SingleLog.TrialFront
