import Cake.SingleLog.MarketTrials
import Cake.SingleLog.TrialBackLayers

/-! The charts used for private withdrawals and witness tests are real slots
from the nine protected layers. Their widths therefore satisfy the right
reserve-relative bound on every branch of the physical stock survey. -/
namespace Cake.SingleLog.Markets
open NearCubic Physical Stage Slots Parking TrialAudit TrialList Invoices
open TrialFront TrialBack Finset Classical
noncomputable section
variable {n m : ℕ}

def surveyWidth {k : ℕ} (P : StockResult k (Fin m)) (N : ℝ) : ℝ :=
  match P with
  | .exact _ => 0
  | .measured _ _ p => if p.fine then fineRate N else coarseRate N

def surveyThreshold {k : ℕ} (P : StockResult k (Fin m)) (N : ℝ) : ℝ :=
  match P with
  | .exact _ => 1/N^1500
  | .measured _ _ p => if p.fine then 1/N^1500 else N^25*coarseRate N

private theorem width_budget {k : ℕ} (plan : StockResult k (Fin m)) {N : ℝ} (big : 2≤N) :
    0<surveyThreshold plan N ∧ surveyThreshold plan N≤1/N^1200 ∧
    0≤surveyWidth plan N ∧ surveyWidth plan N ≤ surveyThreshold plan N/N^16 := by
  have N0 : 0<N := by linarith
  have N1 : 1≤N := by linarith
  have mono {i j : ℕ} (le : i≤j) : 1/N^j ≤ 1/N^i :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ N1 le)
  have coarse : N^25*coarseRate N=1/N^2975 := by
    rw [coarseRate,show (3000:ℕ)=25+2975 by decide,pow_add]
    field_simp
  have fine : fineRate N=1/N^3160 := by
    simp only [fineRate,coarseRate,show (3160:ℕ)=3000+160 by decide,pow_add,div_div]
  cases plan with
  | exact A =>
    change 0<1/N^1500 ∧ 1/N^1500≤1/N^1200 ∧ (0:ℝ)≤0 ∧ 0≤(1/N^1500)/N^16
    exact ⟨one_div_pos.mpr (pow_pos N0 _),mono (by decide),le_rfl,div_nonneg (one_div_nonneg.mpr (pow_nonneg N0.le _)) (pow_nonneg N0.le _)⟩
  | measured x b p =>
    cases h : p.fine <;> simp only [surveyThreshold,surveyWidth,h,Bool.false_eq_true,if_false,if_true,coarse,fine]
    · refine ⟨by positivity,mono (by decide),by unfold coarseRate; positivity,?_⟩
      rw [coarseRate,div_div,←pow_add]; exact mono (by decide)
    · refine ⟨by positivity,mono (by decide),by positivity,?_⟩
      rw [div_div,←pow_add]; exact mono (by decide)

theorem reserve_survey_facts {s : Market n} (pos : PositiveBank s) (v : Fin n → Valuation)
    {ls plan D p} (audit : PaidInput s v pos ls plan D p) :
    letI : NeZero s.k := ⟨s.positive.ne'⟩
    let N := scale s.k
    let e := surveyWidth plan N
    let t := surveyThreshold plan N
    let bank := fun i => total i D.reserve
    (0<t ∧ t≤1/N^1200 ∧ 0≤e ∧ e≤t/N^16) ∧
    (∀ i a d, a.1.val<9 → d.1.val<9 →
      |total i (D.stock a)-total i (D.stock d)|≤e*bank i) ∧
    (∀ i j, N^600*(1/N^1001) ≤ total i (D.stock (withdrawalLayer D,j))) := by
  intro N e t bank
  letI : NeZero s.k := ⟨s.positive.ne'⟩
  have k2 : 2≤(s.k:ℝ) := by exact_mod_cast audit.many
  have N2 : 2≤N := by dsimp [N,scale]; linarith
  have N0 : 0<N := by linarith
  have N1 : 1≤N := by linarith
  refine ⟨width_budget _ N2,?_,?_⟩
  · intro i a d smallA smallD
    let C := supplyBank s pos
    let w := (bankUnits s pos).local s.buyer v
    have ledger := supply_sound s pos v (eligible_of_pending audit.original.pending).recorded
    have minted := audit.minted
    have stock := planned_stock w C ledger plan minted
    obtain ⟨eqv,rules,stockEq⟩ := audit.started.names
    obtain ⟨aa,ia,goodA⟩ := rules.1 a smallA
    obtain ⟨dd,id,goodD⟩ := rules.1 d smallD
    have same (h : TrialFront.Address s.k) (j : Fin (slotCount s)) (hj : eqv h=j.succ) :
        stockValues C (slotCount s) ls i j = quota C (slotCount s) i-total i (D.stock h) := by
      rw [stockEq]
      change _=quota C (slotCount s) i-total i (parentAt C ls (eqv h).val)
      rw [hj]; exact stock.2.1 i j
    have equal := same a aa ia
    have equal' := same d dd id
    have dist : diffs (stockValues C (slotCount s) ls) i aa dd =
        |total i (D.stock a)-total i (D.stock d)| := by
      rw [diffs,equal,equal',show (quota C (slotCount s) i-total i (D.stock a))-
        (quota C (slotCount s) i-total i (D.stock d)) = -(total i (D.stock a)-total i (D.stock d)) by ring,abs_neg]
    cases plan with
    | exact cover =>
      have raw := minted.2.2.2.2.2 aa dd goodA goodD i
      change _ ≤ 0*bank i
      rw [←dist,diffs,raw,sub_self,abs_zero,zero_mul]
    | measured x readings priv =>
      have reads := minted.2.2.2.2
      have cut := first_prefix w C ledger minted.1 minted.2.1 x readings reads.2.1.le reads.2.2.1
      have mass (j) : total j D.reserve = readings j := by
        rw [stockEq]
        exact ((cut.2.2.2 j).1.trans (first_prefix_value w C minted.1 minted.2.1 x reads.2.1.le j).symm).trans
          (reads.2.2.1 j).symm
      have works := reads.2.2.2.1.2
      have code : slotScale s=N := by simp [slotScale,N,scale]
      cases h : priv.fine <;> simp only [h,Bool.false_eq_true,if_false,if_true] at works
      · have bound := works.2.2.2 i aa dd goodA.1 goodD.1
        rw [dist,code,←mass] at bound
        exact (show _ ≤ (if priv.fine then fineRate N else coarseRate N)*total i D.reserve by simpa only [h,Bool.false_eq_true,if_false] using bound)
      · have bound := works.2.2 i aa dd goodA.1 goodD.1
        rw [dist,code,←mass] at bound
        exact (show _ ≤ (if priv.fine then fineRate N else coarseRate N)*total i D.reserve by simpa only [h,if_true] using bound)
  · intro i j
    have pay := (audit.equipped.small i (withdrawalLayer D,j)).2
    have low : N^600*(1/N^1001)=1/N^401 := by
      rw [show (1001:ℕ)=600+401 by decide,pow_add]
      field_simp
    have fifteen : 2≤N^10 := N2.trans (by simpa using pow_le_pow_right₀ N1 (by decide : 1≤10))
    have tiny : (1/N)/N^10 ≤ (1/N)/2 := div_le_div_of_nonneg_left (by positivity) (by norm_num) fifteen
    have cap : (1:ℝ)/N^401 ≤ (1/N)/2 := by
      have mono := pow_le_pow_right₀ N1 (by decide : 2≤401)
      apply (div_le_div_iff₀ (by positivity) (by norm_num : (0:ℝ)<2)).mpr
      rw [one_mul,one_div_mul_eq_div]
      apply (le_div_iff₀ N0).mpr
      nlinarith only [mono,mul_le_mul_of_nonneg_right N2 N0.le]
    rw [low]; exact cap.trans (by linarith)

end
end Cake.SingleLog.Markets
