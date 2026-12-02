import Cake.NearCubic.Pricing
import Cake.NearCubic.Matching

/-! The affine pricing plans of Proposition 10. Labels are indexed by their
holder at the baseline matching. A chart statistic with value x is evaluated
at its mean for each buyer; affine rates commute with that average. -/

namespace Cake.NearCubic.Financing
open scoped BigOperators
open Cake.NearCubic.Pricing
noncomputable section

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- An explicit, pointwise feasible fractional payment, with the within- and
cross-group comparisons required before physical group rounding. -/
structure SplitPayment (previous : α → α → ℝ) (mean : α → ℝ)
    (live : α → α → Prop) (lowX highX tau beta : ℝ) where
  high : Finset α
  high_nonempty : high.Nonempty
  low_nonempty : ∃ i, i ∉ high
  rate : α → ℝ → ℝ
  affine : ∀ j, ∃ a b : ℝ, ∀ x, rate j x = a + b*x
  nonnegative : ∀ j x, lowX ≤ x → x ≤ highX → 0 ≤ rate j x
  total : ∀ x, (∑ j, rate j x) = 1-beta
  withinGroup : ∀ i j, live i j → (i ∈ high ↔ j ∈ high) →
    previous i j + rate j (mean i) ≤ previous i i + rate i (mean i) + tau*beta
  crossGroup : ∀ i j, live i j → ¬(i ∈ high ↔ j ∈ high) →
    previous i j + rate j (mean i) + 4*beta ≤ previous i i + rate i (mean i)

private theorem sum_ite_constant (s : Finset α) (x y : ℝ) :
    (∑ j : α, if j ∈ s then x else y) =
     (s.card : ℝ)*x + ((Fintype.card α : ℝ)-s.card)*y := by
  classical
  calc
    _ = (∑ j ∈ s, x) + ∑ j ∈ Finset.univ \ s, y := by
      have allsum := Finset.sum_sdiff (f := fun j => if j ∈ s then x else y) (Finset.subset_univ s)
      rw [← allsum, add_comm]
      congr 1
      · exact Finset.sum_congr rfl (fun j hj => if_pos hj)
      · exact Finset.sum_congr rfl (fun j hj => if_neg (Finset.mem_sdiff.mp hj).2)
    _ = _ := by
      simp [Finset.card_sdiff_of_subset (Finset.subset_univ s), Nat.cast_sub (Finset.card_le_univ s)]

/-- Two-sided rate when the existing bill underspends the bank. The two
coefficients have equal and opposite aggregate effect. -/
def underspend_payment (hset : Finset α) (high_ne : hset.Nonempty)
    (low_ne : ∃ i, i ∉ hset) (v : α → α → ℝ) (p z : α → ℝ)
    (live : α → α → Prop) {mid lam oldErr tau beta gap : ℝ}
    (mid0 : 0 ≤ mid) (mid1 : mid ≤ 1) (hlam : 0 < lam) (hbeta : 0 < beta)
    (_gap0 : 0 < gap) (price0 : ∀ j, 0 ≤ p j) (bill : ∑ j, p j ≤ 1-lam)
    (spare : 4*beta ≤ lam)
    (old : ∀ i j, live i j → v i j + p j ≤ v i i + p i + oldErr)
    (hi : ∀ i ∈ hset, mid+gap ≤ z i)
    (lo : ∀ i ∉ hset, z i ≤ mid-gap)
    (enough : oldErr ≤ tau * beta)
    (margin : oldErr + 4 * beta ≤ lam * gap / (8 * Fintype.card α)) :
    SplitPayment v z live 0 1 tau beta := by
  let k : ℝ := Fintype.card α
  let h : ℝ := hset.card
  let l := k-h
  have hk : 1 ≤ k := by
    obtain ⟨a,_⟩ := high_ne
    letI : Nonempty α := ⟨a⟩
    change 1 ≤ (Fintype.card α : ℝ)
    exact_mod_cast Fintype.card_pos
  have hkpos : 0 < k := by linarith
  have hh : 0 ≤ h := Nat.cast_nonneg _
  have hhk : h ≤ k := by dsimp [h,k]; exact_mod_cast Finset.card_le_univ hset
  have hl : 0 ≤ l := by dsimp [l]; linarith
  let slope (j : α) := if j ∈ hset then lam*l/(8*k^2) else -(lam*h/(8*k^2))
  let common := (1-beta-∑ j, p j)/k
  let rate (j : α) (x : ℝ) := p j + common + slope j * (x-mid)
  have slopes : ∑ j, slope j = 0 := by
    change (∑ j, if j ∈ hset then _ else _) = _
    rw [sum_ite_constant]
    change h * _ + l * _ = 0
    ring
  have dif : lam*l/(8*k^2) - (-(lam*h/(8*k^2))) = lam/(8*k) := by
    dsimp [l]; field_simp; ring
  have sm (j : α) : |slope j| ≤ lam/(8*k) := by
    have hlek : l ≤ k := by dsimp [l]; linarith
    have pos : 0 < 8*k^2 := by positivity
    have hkdiv : lam/(8*k) = lam*k/(8*k^2) := by field_simp
    rw [hkdiv]
    dsimp [slope]
    split_ifs
    · rw [abs_of_nonneg (by positivity)]
      exact div_le_div_of_nonneg_right (by nlinarith [mul_nonneg hlam.le (sub_nonneg.mpr hlek)]) pos.le
    · rw [abs_neg, abs_of_nonneg (by positivity)]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hhk hlam.le) pos.le
  have cm : lam/(8*k) ≤ common := by
    dsimp [common]
    apply (div_le_div_iff₀ (by positivity) hkpos).mpr
    nlinarith [mul_le_mul_of_nonneg_right bill hkpos.le,
      mul_le_mul_of_nonneg_right spare hkpos.le, mul_nonneg hbeta.le hkpos.le]
  refine ⟨hset,high_ne,low_ne,rate,?_,?_,?_,?_,?_⟩
  · intro j; exact ⟨p j+common-slope j*mid,slope j,fun x => by dsimp [rate]; ring⟩
  · intro j x hx hX
    have absx : |x-mid| ≤ 1 := abs_le.mpr ⟨by linarith,by linarith⟩
    have ab : |slope j*(x-mid)| ≤ lam/(8*k) := by
      rw [abs_mul]
      simpa using mul_le_mul (sm j) absx (abs_nonneg _) (by positivity : 0 ≤ lam/(8*k))
    dsimp [rate]; linarith [neg_abs_le (slope j*(x-mid)),price0 j]
  · intro x
    simp only [rate,Finset.sum_add_distrib,← Finset.sum_mul,slopes,zero_mul,add_zero,
      Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    change (∑ j, p j) + k * common = 1-beta
    dsimp [common]; field_simp; ring
  · intro i j hij same
    have eqs : slope i = slope j := by simp only [slope, same]
    dsimp [rate]; rw [eqs]; linarith [old i j hij]
  · intro i j hij diff
    dsimp [rate]
    by_cases ih : i ∈ hset
    · have jh : j ∉ hset := fun jj => diff ⟨fun _ => jj,fun _ => ih⟩
      have step := mul_le_mul_of_nonneg_left (show gap ≤ z i-mid by linarith [hi i ih])
        (show 0 ≤ lam/(8*k) by positivity)
      have fee : lam * gap / (8*k) = lam/(8*k)*gap := by ring
      change oldErr + 4*beta ≤ lam*gap/(8*k) at margin
      rw [fee, ← dif] at margin; rw [← dif] at step
      simp only [slope,if_pos ih,if_neg jh]; nlinarith [old i j hij]
    · have jh : j ∈ hset := by by_contra jj; exact diff ⟨fun h => (ih h).elim,fun h => (jj h).elim⟩
      have step := mul_le_mul_of_nonneg_left (show gap ≤ mid-z i by linarith [lo i ih])
        (show 0 ≤ lam/(8*k) by positivity)
      have fee : lam * gap / (8*k) = lam/(8*k)*gap := by ring
      change oldErr + 4*beta ≤ lam*gap/(8*k) at margin
      rw [fee, ← dif] at margin; rw [← dif] at step
      simp only [slope,if_neg ih,if_pos jh]; nlinarith [old i j hij]

omit [DecidableEq α] in
/-- Make a nonnegative price system exhaust the unit budget. An underspend
moves every price equally. An overspend moves each price by at most the
excess, and halves no price when that excess is at most one. -/
theorem normalize_prices [Nonempty α] (p : α → ℝ) {excess : ℝ}
    (pos : ∀ j, 0 ≤ p j) (e0 : 0 ≤ excess) (e1 : excess ≤ 1)
    (bound : ∑ j, p j ≤ 1+excess) :
    ∃ p' : α → ℝ, (∀ j, p j / 2 ≤ p' j) ∧ (∑ j, p' j) = 1 ∧
      ∀ i j, p' j-p' i ≤ p j-p i+excess := by
  let k : ℝ := Fintype.card α
  let total := ∑ j, p j
  have hk : 0 < k := by dsimp [k]; exact_mod_cast Fintype.card_pos
  by_cases under : total ≤ 1
  · refine ⟨fun j => p j+(1-total)/k, ?_, ?_, ?_⟩
    · intro j; linarith [pos j, div_nonneg (sub_nonneg.mpr under) hk.le]
    · simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
      change total + k * ((1-total)/k) = 1
      field_simp; ring
    · intro i j; linarith
  · have ht : 0 < total := by linarith
    have raw (j : α) : p j ≤ total := Finset.single_le_sum (fun a _ => pos a) (Finset.mem_univ j)
    have ratio (j : α) : p j-excess ≤ p j/total ∧ p j/total ≤ p j := by
      constructor
      · apply (le_div_iff₀ ht).mpr
        have hs : total-1 ≤ excess := by dsimp [total] at *; linarith
        have h1 := mul_le_mul_of_nonneg_right (raw j) (by linarith : 0 ≤ total-1)
        have h2 := mul_le_mul_of_nonneg_left hs ht.le
        nlinarith
      · apply (div_le_iff₀ ht).mpr
        nlinarith [mul_nonneg (pos j) (by linarith : 0 ≤ total-1)]
    refine ⟨fun j => p j/total,?_,?_,?_⟩
    · intro j; apply (le_div_iff₀ ht).mpr
      have hc : total ≤ 2 := by dsimp [total] at *; linarith
      nlinarith [mul_le_mul_of_nonneg_left hc (pos j)]
    · rw [← Finset.sum_div]; exact div_self ht.ne'
    · intro i j; linarith [(ratio i).1,(ratio j).2]

omit [Fintype α] in
/-- Choose the selected low holders of the manuscript. Only a single low
holder with near-zero statistic can be given a nonpreferred low score. -/
theorem select_low_holders (P H : Finset α) (z : α → ℝ) {err : ℝ}
    (out : ∀ i ∉ P, |z i| ≤ err) (fallback : ∃ a ∈ P, a ∉ H ∧ |z a| ≤ err) :
    ∃ S : Finset α, S.Nonempty ∧ S ⊆ P ∧ Disjoint H S ∧
      ∀ i ∉ H, ∀ ratio : ℝ, 0 ≤ ratio →
        (if i ∈ S then -ratio*z i else 0) = max 0 (-ratio*z i) ∨ |z i| ≤ err := by
  classical
  let neg := P.filter (fun i => i ∉ H ∧ z i < 0)
  have exactChoice (i : α) (r : ℝ) (hr : 0 ≤ r) (hi : i ∉ H) (hp : i ∈ P) :
      (if i ∈ neg then -r*z i else 0) = max 0 (-r*z i) := by
    by_cases hn : z i < 0
    · have mem : i ∈ neg := Finset.mem_filter.mpr ⟨hp,hi,hn⟩
      rw [if_pos mem,max_eq_right]; nlinarith [mul_nonpos_of_nonneg_of_nonpos hr hn.le]
    · have mem : i ∉ neg := fun h => hn (Finset.mem_filter.mp h).2.2
      rw [if_neg mem,max_eq_left]; nlinarith [mul_nonneg hr (le_of_not_gt hn)]
  by_cases hN : neg.Nonempty
  · refine ⟨neg,hN,Finset.filter_subset _ _,Finset.disjoint_left.mpr (fun _ hH h => (Finset.mem_filter.mp h).2.1 hH),?_⟩
    intro i hi r hr; by_cases hp : i ∈ P
    · exact Or.inl (exactChoice i r hr hi hp)
    · exact Or.inr (out i hp)
  · obtain ⟨a,ap,ah,az⟩ := fallback
    have empty : neg = ∅ := Finset.not_nonempty_iff_eq_empty.mp hN
    refine ⟨{a},Finset.singleton_nonempty _,Finset.singleton_subset_iff.mpr ap,?_,?_⟩
    · simpa using ah
    · intro i hi r hr
      by_cases hia : i = a
      · subst i; exact Or.inr az
      · by_cases hp : i ∈ P
        · exact Or.inl (by simpa [empty,hia] using exactChoice i r hr hi hp)
        · exact Or.inr (out i hp)

/-- Explicit three-score payment for the near-full branch. The numerical
margins are in units of the enlarged bank. The chart input is the signed
withdrawal fraction, so its range is contained in [-2,2]. -/
theorem nearfull_payment (P H : Finset α) (v : α → α → ℝ) (p z : α → ℝ)
    (live : α → α → Prop) {c gap err lam oldErr tau : ℝ}
    (hk : 2 ≤ (Fintype.card α : ℝ)) (high_ne : H.Nonempty) (inP : H ⊆ P)
    (lowP : ∃ i ∈ P, i ∉ H ∧ |z i| ≤ err) (outP : ∀ i ∉ P, |z i| ≤ err)
    (hc : gap ≤ c) (hc2 : c ≤ 2) (hg : 0 < gap) (he : 0 ≤ err) (hl : 0 < lam)
    (hi : ∀ i ∈ H, c+gap ≤ z i) (lo : ∀ i ∉ H, z i ≤ c-gap)
    (price0 : ∀ j, 0 ≤ p j) (priceP : ∀ j ∈ P, lam/2 ≤ p j) (bill : ∑ j, p j = 1)
    (old : ∀ i j, live i j → v i j + p j ≤ v i i + p i + oldErr)
    (within : let θ := lam/(32*(Fintype.card α : ℝ));
      θ * (Fintype.card α * err) + oldErr ≤ tau*(θ*gap/16))
    (margin : let θ := lam/(32*(Fintype.card α : ℝ));
      4*(θ*gap/16) + oldErr ≤ θ*(gap-(Fintype.card α)*err)) :
    Nonempty (SplitPayment v z live (-2) 2 tau ((lam/(32*(Fintype.card α : ℝ)))*gap/16)) := by
  classical
  obtain ⟨S,sne,SinP,disj,chosen⟩ := select_low_holders P H z outP lowP
  let k : ℝ := Fintype.card α
  let h : ℝ := H.card
  let l : ℝ := S.card
  let r := h/l
  let θ := lam/(32*k)
  let b := θ*gap/16
  have K : 0 < k := by dsimp [k]; linarith
  have H1 : 1 ≤ h := by dsimp [h]; exact_mod_cast Finset.card_pos.mpr high_ne
  have L1 : 1 ≤ l := by dsimp [l]; exact_mod_cast Finset.card_pos.mpr sne
  have Hk : h ≤ k := by dsimp [h,k]; exact_mod_cast Finset.card_le_univ H
  have hpos : 0 < h := by linarith
  have lpos : 0 < l := by linarith
  have rpos : 0 ≤ r := by dsimp [r]; positivity
  have rk : r ≤ k := by
    apply (div_le_iff₀ lpos).mpr
    nlinarith [mul_le_mul_of_nonneg_left L1 K.le]
  have θpos : 0 < θ := by dsimp [θ]; positivity
  have θid : θ * (32*k) = lam := by dsimp [θ]; field_simp
  have cc : 0 ≤ c := by linarith
  have hcpos : 0 ≤ h*c/k := by positivity
  let score (j : α) (x : ℝ) := (if j ∈ H then x-c else 0)+(if j ∈ S then -r*x else 0)
  let payment (j : α) (x : ℝ) := p j + θ*(score j x + h*c/k) - b/k
  have dj (i : α) (hI : i ∈ H) : i ∉ S := fun hs => Finset.disjoint_left.mp disj hI hs
  have highS (j : α) (x : ℝ) (hj : j ∈ H) : score j x = x-c := by simp [score,hj,dj j hj]
  have lowS (j : α) (x : ℝ) (hj : j ∉ H) : score j x = (if j ∈ S then -r*x else 0) := by simp [score,hj]
  have lowAltern (j : α) (x : ℝ) (hj : j ∉ H) : score j x ≤ max 0 (-r*x) := by
    rw [lowS j x hj]; split_ifs
    · exact le_max_right _ _
    · exact le_max_left _ _
  have lguar (i : α) (hi' : i ∉ H) :
      max 0 (-r*z i)-r*err ≤ score i (z i) ∧ gap-r*err ≤ score i (z i)-(z i-c) := by
    apply low_score_guarantees rpos he (lo i hi')
    · rw [lowS i _ hi']; split_ifs
      · exact Or.inr rfl
      · exact Or.inl rfl
    · simpa only [lowS i _ hi'] using chosen i hi' r rpos
  have budget (x : ℝ) : (∑ j, score j x) + k*(h*c/k) = 0 := by
    simp only [score,Finset.sum_add_distrib,sum_ite_constant,mul_zero,add_zero]
    exact score_budget lpos K
  have bf : b/k ≤ θ := by
    apply (div_le_iff₀ K).mpr; dsimp [b]; change 2 ≤ k at hk
    nlinarith [mul_le_mul_of_nonneg_left (show gap ≤ 2 by linarith) θpos.le,
      mul_le_mul_of_nonneg_left hk θpos.le]
  have scoreFloor (j : α) (x : ℝ) (xmin : -2 ≤ x) (xmax : x ≤ 2) : -2*k ≤ score j x := by
    by_cases jH : j ∈ H
    · rw [highS _ _ jH]; change 2 ≤ k at hk; linarith
    · rw [lowS _ _ jH]; split_ifs
      · nlinarith [mul_le_mul_of_nonneg_left xmax rpos]
      · linarith
  have low_ne : ∃ i, i ∉ H := by obtain ⟨i,_,hi',_⟩ := lowP; exact ⟨i,hi'⟩
  have errbound := mul_le_mul_of_nonneg_right rk he
  change θ*(k*err) + oldErr ≤ tau*b at within
  change 4*b + oldErr ≤ θ*(gap-k*err) at margin
  change Nonempty (SplitPayment v z live (-2) 2 tau b)
  refine ⟨⟨H,high_ne,low_ne,payment,?_,?_,?_,?_,?_⟩⟩
  · intro j; use payment j 0, payment j 1-payment j 0
    intro x; simp only [payment,score]; split_ifs <;> ring
  · intro j x xmin xmax
    by_cases jP : j ∈ P
    · have s := mul_le_mul_of_nonneg_left (scoreFloor j x xmin xmax) θpos.le
      have leftover : 0 ≤ θ*(k-1) := mul_nonneg θpos.le (by change 2 ≤ k at hk; linarith)
      dsimp only [payment]
      nlinarith [priceP j jP,mul_nonneg θpos.le hcpos]
    · have jH : j ∉ H := fun a => jP (inP a)
      have jS : j ∉ S := fun a => jP (SinP a)
      have billed : b/k ≤ θ*(h*c/k) := by
        apply (div_le_iff₀ K).mpr
        have id : θ*(h*c/k)*k = θ*(h*c) := by field_simp
        rw [id]; dsimp [b]
        nlinarith [mul_le_mul_of_nonneg_left (show gap ≤ h*c by nlinarith [mul_le_mul_of_nonneg_right H1 cc]) θpos.le,
          mul_pos θpos hg]
      simp only [payment,score,if_neg jH,if_neg jS,zero_add]; linarith [price0 j]
  · intro x
    simp only [payment,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,
      Finset.sum_const,Finset.card_univ,nsmul_eq_mul,bill]
    change 1 + θ * ((∑ j, score j x)+k*(h*c/k)) - k*(b/k) = 1-b
    rw [budget x]; field_simp; ring
  · intro i j ij same
    by_cases iH : i ∈ H
    · have jH := same.mp iH
      simp only [payment,highS i _ iH, highS j _ jH]
      nlinarith [old i j ij, mul_nonneg θpos.le (mul_nonneg K.le he)]
    · have jH : j ∉ H := fun jj => iH (same.mpr jj)
      have s := mul_le_mul_of_nonneg_left (show score j (z i) - k*err ≤ score i (z i) by linarith [(lguar i iH).1,lowAltern j (z i) jH]) θpos.le
      dsimp only [payment]; nlinarith [old i j ij]
  · intro i j ij diff
    by_cases iH : i ∈ H
    · have jH : j ∉ H := fun jj => diff ⟨fun _ => jj,fun _ => iH⟩
      have s := mul_le_mul_of_nonneg_left (show score j (z i)+gap ≤ score i (z i) by
        rw [highS i _ iH]; linarith [lowAltern j (z i) jH,high_score_margin cc hg.le rpos (hi i iH)]) θpos.le
      dsimp only [payment]; nlinarith [old i j ij,mul_nonneg θpos.le (mul_nonneg K.le he)]
    · have jH : j ∈ H := by by_contra jj; exact diff ⟨fun hh => (iH hh).elim,fun hh => (jj hh).elim⟩
      have s := mul_le_mul_of_nonneg_left (show gap-k*err ≤ score i (z i)-score j (z i) by
        rw [highS j _ jH]; linarith [(lguar i iH).2]) θpos.le
      dsimp only [payment]; nlinarith [old i j ij]

omit [DecidableEq α] in
/-- `card α+1` open intervals of radius `gap` centered `2*gap` apart
cannot each contain a row statistic. The use of open intervals preserves
equality at an endpoint. -/
theorem clear_threshold (q : α → ℝ) {a gap : ℝ} (hg : 0 < gap) :
    ∃ c : ℝ, a ≤ c ∧ c ≤ a+(2*(Fintype.card α)+1)*gap ∧ ∀ i, gap ≤ |q i-c| := by
  classical
  let center (j : Fin (Fintype.card α+1)) : ℝ := a+(2*j.val+1)*gap
  have sep (j l : Fin (Fintype.card α+1)) (hj : j.val < l.val) : center j + 2*gap ≤ center l := by
    have steps : (j.val : ℝ)+1 ≤ (l.val : ℝ) := by exact_mod_cast hj
    dsimp [center]; nlinarith [mul_le_mul_of_nonneg_right steps hg.le]
  by_contra! blocked
  have block (j : Fin (Fintype.card α+1)) : ∃ i, |q i-center j| < gap := by
    apply blocked (center j)
    · dsimp [center]; exact le_add_of_nonneg_right (by positivity)
    · have leN : (j.val : ℝ) ≤ Fintype.card α := by exact_mod_cast Nat.le_of_lt_succ j.isLt
      dsimp [center]; nlinarith [mul_le_mul_of_nonneg_right leN hg.le]
  choose f hf using block
  have dist (j l : Fin (Fintype.card α+1)) (same : f j = f l) : ¬j.val < l.val := by
    intro ord
    have left := abs_lt.mp (hf j); have right := abs_lt.mp (hf l); rw [same] at left
    linarith [sep j l ord]
  have inj : Function.Injective f := by
    intro j l e
    apply Fin.ext
    exact Nat.le_antisymm (Nat.le_of_not_gt (dist l j e.symm)) (Nat.le_of_not_gt (dist j l e))
  have eq := Fintype.card_le_of_injective f inj
  simp at eq

/-- Input for the three-score plan: the high set lies in `P` and leaves
one low holder in `P`. The margin is the paper's `D/(4*(k+1))`. -/
theorem choose_high (P : Finset α) (q : α → ℝ) {D err : ℝ} (Dpos : 0 < D)
    (peak : ∃ i, q i = D) (outside : ∀ i ∉ P, |q i| ≤ err)
    (witness : ∃ i ∈ P, |q i| ≤ err) (small : err < D/4) :
    let g := D/(4*((Fintype.card α : ℝ)+1));
    ∃ (c : ℝ) (H : Finset α), D/4 ≤ c ∧ c ≤ 3*D/4 ∧ g ≤ c ∧ H.Nonempty ∧ H ⊆ P ∧
      (∃ i ∈ P, i ∉ H ∧ |q i| ≤ err) ∧ (∀ i ∈ H, c+g ≤ q i) ∧ (∀ i ∉ H, q i ≤ c-g) := by
  classical
  let k : ℝ := Fintype.card α
  let g := D/(4*(k+1))
  have kpos : 0 ≤ k := Nat.cast_nonneg _
  have gp : 0 < g := by dsimp [g]; positivity
  have gid : g*(4*(k+1))=D := by dsimp [g]; field_simp
  obtain ⟨c,ca,cb,away⟩ := clear_threshold q (a := D/4) gp
  change c ≤ D/4+(2*k+1)*g at cb
  have cD : c ≤ 3*D/4 := by nlinarith
  let H := Finset.univ.filter (fun i => c < q i)
  have spec (i : α) : i ∈ H ↔ c < q i := by simp [H]
  have hlarge (i : α) (hi : i ∈ H) : c+g ≤ q i := by
    have lt := (spec i).mp hi
    have ab := away i; rw [abs_of_nonneg (by linarith)] at ab; linarith
  have hsmall (i : α) (hi : i ∉ H) : q i ≤ c-g := by
    have le := le_of_not_gt (fun ci => hi ((spec i).mpr ci))
    have ab := away i; rw [abs_of_nonpos (by linarith)] at ab; linarith
  refine ⟨c,H,ca,cD,?_,?_,?_,?_,hlarge,hsmall⟩
  · nlinarith [mul_nonneg kpos gp.le]
  · obtain ⟨i,ip⟩ := peak; exact ⟨i,(spec _).mpr (by linarith)⟩
  · intro i hi; by_contra no; have ou := (abs_le.mp (outside i no)).2; linarith [hlarge i hi]
  · obtain ⟨i,ip,iz⟩ := witness
    exact ⟨i,ip,(fun ih => by have up := (abs_le.mp iz).2; linarith [hlarge i ih]),iz⟩

/-- All numerical tolerances in the near-full branch at the manuscript's
printed scale. The within-group estimate includes the extra factor `2*k`
needed by the positive/null version of the group split. -/
theorem nearfull_amounts {k N d gap : ℝ} (hk : 2 ≤ k) (hn : N = 1000*k)
    (hd : 1/N^20 ≤ d) (hg : d/(16*k) ≤ gap) :
    let θ := (d/N^40)/(32*k)
    let err := 4*k*(d/N^40)
    let oldErr := (4*k+1)*(2/N^500)
    let b := θ*gap/16
    θ*(k*err)+oldErr ≤ ((1/N^12)/(2*k))*b ∧
      4*b+oldErr ≤ θ*(gap-k*err) := by
  let θ := (d/N^40)/(32*k)
  let err := 4*k*(d/N^40)
  let old := (4*k+1)*(2/N^500)
  let b := θ*gap/16
  let den := 128*k*N^12
  change θ*(k*err)+old ≤ ((1/N^12)/(2*k))*b ∧ 4*b+old ≤ θ*(gap-k*err)
  have nk : k ≤ N := by linarith
  have n1 : 1 ≤ N := by linarith
  have n0 : 0 < N := by linarith
  have k0 : 0 < k := by linarith
  have d0 : 0 < d := lt_of_lt_of_le (by positivity) hd
  have g0 : 0 < gap := lt_of_lt_of_le (by positivity) hg
  have th0 : 0 < θ := by dsimp [θ]; positivity
  have den0 : 0 < den := by dsimp [den]; positivity
  have den16 : 16 ≤ den := by dsimp [den]; nlinarith [one_le_pow₀ n1 (n := 12), mul_le_mul_of_nonneg_left (one_le_pow₀ n1 (n := 12)) k0.le]
  have cst : (655360:ℝ) ≤ N^2 := by nlinarith [sq_nonneg (N-1000)]
  have cap (m : ℕ) : 655360*k^4*N^m ≤ N^(m+6) := by
    calc
      _ ≤ N^2*N^4*N^m := by gcongr
      _ = _ := by rw [pow_add]; ring
  have cap0 : 655360*k^4 ≤ N^6 := by simpa using cap 0
  have cap1 : 8192*k^4 ≤ N^28 := calc
    _ ≤ 655360*k^4 := by gcongr; norm_num
    _ ≤ N^6 := cap0
    _ ≤ N^28 := pow_le_pow_right₀ n1 (by norm_num)
  have ratio1 : k*err*den ≤ d/(16*k) := by
    dsimp [err,den]; apply (le_div_iff₀ (by positivity)).mpr
    field_simp [ne_of_gt n0]; nlinarith only [cap1]
  have highcap : 655360*k^4 ≤ N^408 := cap0.trans (pow_le_pow_right₀ n1 (by norm_num))
  have num2 : (10*k/N^500)*den ≤ 1/(512*k^2*N^80) := by
    dsimp [den]; apply (le_div_iff₀ (by positivity)).mpr
    field_simp [ne_of_gt n0]; nlinarith only [highcap]
  have den80 : (1/N^20)*(1/N^20)/(512*k^2*N^40) = 1/(512*k^2*N^80) := by
    field_simp
  have base2 : 1/(512*k^2*N^80) ≤ θ*gap := by
    rw [← den80]
    calc
      _ ≤ (d*d)/(512*k^2*N^40) := by gcongr
      _ = θ*(d/(16*k)) := by dsimp [θ]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hg th0.le
  have oldbound : old ≤ 10*k/N^500 := by
    dsimp [old]; rw [mul_div_assoc']; apply div_le_div_of_nonneg_right (by linarith) (by positivity)
  have one : (θ*(k*err))*den ≤ θ*gap := by
    calc
      _ = θ*(k*err*den) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (ratio1.trans hg) th0.le
  have two : old*den ≤ θ*gap :=
    ((mul_le_mul_of_nonneg_right oldbound den0.le).trans num2).trans base2
  have t16 : (θ*(k*err)+old)*den ≤ 2*(θ*gap) := by nlinarith only [one,two]
  have amount : θ*(k*err)+old ≤ (2*(θ*gap))/den := (le_div_iff₀ den0).mpr t16
  have fund : 2*(θ*gap)/den ≤ ((1/N^12)/(2*k))*b := by
    dsimp [den,b]; field_simp; nlinarith only [mul_pos th0 g0]
  have tiny : 2*(θ*gap)/den ≤ (θ*gap)/4 := by
    apply (div_le_iff₀ den0).mpr
    nlinarith only [mul_le_mul_of_nonneg_right den16 (mul_pos th0 g0).le,mul_pos th0 g0]
  refine ⟨amount.trans fund,?_⟩
  dsimp [b]; nlinarith only [amount.trans tiny,mul_pos th0 g0]

/-- Numerical checks for invoking the single-pair exchange or freezing a
null group in the small-oscillation branch of Proposition 10. -/
theorem flat_amounts {k N e t d : ℝ} (hk : 2 ≤ k) (hN : N=1000*k) (ht : 0 < t)
    (ht' : t ≤ 1/N^1200) (he : e ≤ t/N^16) (hd : d < 1/N^20) :
    let short := 1/N^500+2*e+4*d
    let g := t/2
    short ≤ 1/N^12 ∧ 20*k*e ≤ g/(4*k) ∧
    k^3*(short+2*(1/N^600)+10*e+g/(16*k^2)) ≤ 1/4 := by
  have N1 : 1 ≤ N := by linarith
  have N0 : 0 < N := by linarith
  have K0 : 0 < k := by linarith
  have nk : k ≤ N := by linarith
  have monot (a b : ℕ) (hab : a ≤ b) : 1/N^b ≤ 1/N^a :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ N1 hab)
  have eT : e ≤ t := by
    apply he.trans; apply (div_le_iff₀ (by positivity)).mpr
    nlinarith [mul_le_mul_of_nonneg_left (one_le_pow₀ N1 (n := 16)) ht.le]
  have e20 : e ≤ 1/N^20 := (eT.trans ht').trans (monot 20 1200 (by decide))
  have cap : 160*k^2 ≤ N^16 := calc
    _ ≤ N^3 := by nlinarith [mul_le_mul_of_nonneg_left (by linarith : 160 ≤ N) (sq_nonneg N),sq_nonneg (N-k),mul_nonneg (sub_nonneg.mpr nk) (by linarith : 0 ≤ N+k)]
    _ ≤ _ := pow_le_pow_right₀ N1 (by norm_num)
  have a : 7/N^20 ≤ 1/N^12 := by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    calc
      _ ≤ N*N^12 := by gcongr; linarith
      _ = N^13 := by ring
      _ ≤ _ := by simpa using pow_le_pow_right₀ N1 (show 13 ≤ 20 by decide)
  have v : (t/2)/(16*k^2) ≤ 1/N^20 := by
    have sm : (t/2)/(16*k^2) ≤ t := by
      apply (div_le_iff₀ (by positivity)).mpr
      nlinarith [mul_le_mul_of_nonneg_left (show 1 ≤ k^2 by nlinarith [sq_nonneg (k-1)]) ht.le]
    exact (sm.trans ht').trans (monot 20 1200 (by decide))
  have v2 : k^3*(21/N^20) ≤ 1/4 := by
    rw [mul_div_assoc']; apply (div_le_iff₀ (by positivity)).mpr
    have s : 84*k^3 ≤ N^20 := calc
      _ ≤ N*N^3 := by gcongr; linarith
      _ = N^4 := by ring
      _ ≤ _ := pow_le_pow_right₀ N1 (by norm_num)
    linarith
  refine ⟨?_,?_,?_⟩
  · rw [show 7/N^20=7*(1/N^20) by ring] at a
    linarith only [a,e20,hd,monot 20 500 (by decide)]
  · apply (le_div_iff₀ (by positivity)).mpr
    have pp := mul_le_mul_of_nonneg_left he (show 0 ≤ 80*k^2 by positivity)
    have last : (80*k^2)*(t/N^16) ≤ t/2 := by
      rw [mul_div_assoc']; apply (div_le_iff₀ (by positivity)).mpr
      nlinarith only [mul_le_mul_of_nonneg_right cap ht.le]
    nlinarith only [pp,last]
  · apply le_trans (mul_le_mul_of_nonneg_left _ (show 0 ≤ k^3 by positivity)) v2
    rw [show 21/N^20=21*(1/N^20) by ring]
    linarith only [e20,hd,v,monot 20 500 (by decide),monot 20 600 (by decide),show 0 ≤ 1/N^20 by positivity]

/-- Pull a plan back to a concrete chart feature, e.g. the unsigned statistic
`1_R + 1_C/k` when its sign and centering were chosen numerically. -/
def SplitPayment.affineChart {v : α → α → ℝ} {z : α → ℝ} {live : α → α → Prop}
    {x0 x1 y0 y1 tau beta a m : ℝ}
    (payment : SplitPayment v (fun i => a+m*z i) live y0 y1 tau beta)
    (inside : ∀ x, x0 ≤ x → x ≤ x1 → y0 ≤ a+m*x ∧ a+m*x ≤ y1) :
    SplitPayment v z live x0 x1 tau beta where
  high := payment.high
  high_nonempty := payment.high_nonempty
  low_nonempty := payment.low_nonempty
  rate j x := payment.rate j (a+m*x)
  affine j := by
    obtain ⟨u,w,eq⟩ := payment.affine j
    exact ⟨u+w*a,w*m,fun x => by rw [eq]; ring⟩
  nonnegative j x lo hi := payment.nonnegative j _ (inside _ lo hi).1 (inside _ lo hi).2
  total x := payment.total _
  withinGroup := payment.withinGroup
  crossGroup := payment.crossGroup

omit [Fintype α] [DecidableEq α] in
/-- A spread of d in one withdrawal column supplies one of the two signs,
with peak between d/2 and 2, even if all signed components have the same sign. -/
theorem orient_column (x : α → ℝ) {p d : ℝ} (p0 : 0 ≤ p) (p2 : p ≤ 2)
    (x0 : ∀ i, 0 ≤ x i) (x1 : ∀ i, x i ≤ 1) (span : ∃ i j, d ≤ x i-x j) :
    ∃ m : ℝ, (m=1 ∨ m = -1) ∧ ∃ i, d/2 ≤ -m*p+m*x i ∧ -m*p+m*x i ≤ 2 ∧
      ∀ x : ℝ, 0 ≤ x → x ≤ 1 → -2 ≤ -m*p+m*x ∧ -m*p+m*x ≤ 2 := by
  obtain ⟨i,j,sp⟩ := span
  by_cases h : d/2 ≤ x i-p
  · exact ⟨1,Or.inl rfl,i,by linarith,by linarith [x1 i],by intro x lo hi; constructor <;> linarith⟩
  · exact ⟨-1,Or.inr rfl,j,by linarith,by linarith [x0 j],by intro x lo hi; constructor <;> linarith⟩

/-- A numerical bound for the row-rigidity error used before selecting a
threshold or finding a low holder inside P. -/
theorem rigidity_amounts {k N d D : ℝ} (hk : 2 ≤ k) (hn : N=1000*k)
    (hd : 1/N^20 ≤ d) (peak : d/2 ≤ D) (d1 : d ≤ 1) :
    let lam := d/N^40; let eps := 2/N^500
    0 < lam ∧ eps ≤ lam ∧ 2*k*eps ≤ 1 ∧ (k+1)*lam < 1 ∧ 4*k*lam < D/4 := by
  have n1 : 1 ≤ N := by linarith
  have n0 : 0 < N := by linarith
  have k0 : 0 < k := by linarith
  have d0 : 0 < d := lt_of_lt_of_le (by positivity) hd
  have up (m : ℕ) (hm : 1 ≤ m) : N ≤ N^m := by simpa using pow_le_pow_right₀ n1 hm
  have ep : 2/N^500 ≤ (1/N^20)/N^40 := by field_simp; nlinarith [up 440 (by decide)]
  refine ⟨by positivity,ep.trans (div_le_div_of_nonneg_right hd (by positivity)),?_,?_,?_⟩
  · rw [mul_div_assoc']; apply (div_le_iff₀ (by positivity)).mpr; nlinarith [up 500 (by decide)]
  · rw [mul_div_assoc']; apply (div_lt_iff₀ (by positivity)).mpr
    nlinarith [mul_le_mul_of_nonneg_left d1 (show 0 ≤ k+1 by linarith),up 40 (by decide)]
  · rw [mul_div_assoc']; apply (div_lt_iff₀ (by positivity)).mpr
    nlinarith only [mul_lt_mul_of_pos_right (show 32*k < N^40 by linarith [up 40 (by decide)]) d0,
      mul_le_mul_of_nonneg_right peak (show 0 ≤ N^40 by positivity)]

/-- Both large-spread rates leave an inverse-polynomial physical reserve. -/
theorem split_reserve_floor {k N d g : ℝ} (hk : 2 ≤ k) (hn : N=1000*k)
    (hd : 1/N^20 ≤ d) (hg : d/(16*k) ≤ g) :
    1/N^100 ≤ (d/N^40/(32*k))*g/16 ∧ 1/N^100 ≤ (d/N^40)*d/(1000*k^2) := by
  have kn : 0 < k := by linarith
  have n1 : 1 ≤ N := by linarith
  have n0 : 0 < N := by linarith
  have dp : 0 ≤ d := (show 0 ≤ 1/N^20 by positivity).trans hd
  have cap : 8192*k^2 ≤ N^20 := calc
    _ ≤ N^2*N^2 := by gcongr <;> nlinarith [sq_nonneg (N-1000)]
    _ = N^4 := by ring
    _ ≤ N^20 := pow_le_pow_right₀ n1 (by norm_num)
  have bb : 1/N^100 ≤ (1/N^20)/N^40/(32*k)*((1/N^20)/(16*k))/16 := by
    field_simp; nlinarith only [cap]
  have first : 1/N^100 ≤ (d/N^40/(32*k))*(d/(16*k))/16 := bb.trans (by gcongr)
  refine ⟨first.trans (by gcongr),first.trans ?_⟩
  field_simp; nlinarith [sq_nonneg d]

/-- Find the two paying groups and verify every tolerance in the underspend
case, starting only from a measured column spread and the baseline bill. -/
theorem underspend_column (v : α → α → ℝ) (p x : α → ℝ) (live : α → α → Prop)
    {N d : ℝ} (hk : 2 ≤ (Fintype.card α : ℝ)) (hn : N=1000*(Fintype.card α : ℝ))
    (hd : 1/N^20 ≤ d) (d1 : d ≤ 1) (x0 : ∀ i, 0 ≤ x i) (x1 : ∀ i, x i ≤ 1)
    (span : ∃ i j, d ≤ x i-x j) (p0 : ∀ i, 0 ≤ p i) (bill : ∑ i, p i ≤ 1-d/N^40)
    (base : ∀ i j, live i j → v i j+p j ≤ v i i+p i+2/N^500) :
    ∃ b : ℝ, 1/N^100 ≤ b ∧ 0 < b ∧ Nonempty (SplitPayment v x live 0 1 ((1/N^12)/(2*Fintype.card α)) b) := by
  classical
  let k : ℝ := Fintype.card α
  let lam := d/N^40
  let g := d/(4*(k+1))
  let eps := 2/N^500
  let b := lam*d/(1000*k^2)
  have k0 : 0 < k := by change 2 ≤ k at hk; linarith
  have N0 : 0 < N := by change N=1000*k at hn; linarith
  have N1 : 1 ≤ N := by linarith
  have d0 : 0 < d := lt_of_lt_of_le (by positivity) hd
  have L0 : 0 < lam := by dsimp [lam]; positivity
  have gp : 0 < g := by dsimp [g]; positivity
  have b0 : 0 < b := by dsimp [b]; positivity
  have e0 : 0 < eps := by dsimp [eps]; positivity
  have k1 : 1 ≤ k := by change 2 ≤ k at hk; linarith
  obtain ⟨i,j,sp⟩ := span
  obtain ⟨c,ca,cb,away⟩ := clear_threshold x (a:=x j+g) gp
  change c ≤ x j+g+(2*k+1)*g at cb
  have gid : g*(4*(k+1))=d := by dsimp [g]; field_simp
  have c0 : 0 ≤ c := by linarith [x0 j]
  have c1 : c ≤ 1 := by nlinarith [x1 i]
  let H := Finset.univ.filter (fun i => c < x i)
  have mem (i : α) : i ∈ H ↔ c < x i := by simp [H]
  have hi (i : α) (hi : i ∈ H) : c+g ≤ x i := by
    have gt := (mem i).mp hi; have ab := away i; rw [abs_of_nonneg (by linarith)] at ab; linarith
  have lo (i : α) (hi : i ∉ H) : x i ≤ c-g := by
    have gt := le_of_not_gt (fun cc => hi ((mem i).mpr cc)); have ab := away i
    rw [abs_of_nonpos (by linarith)] at ab; linarith
  have numer := (nearfull_amounts hk hn hd (le_refl (d/(16*k)))).1
  change (lam/(32*k))*(k*(4*k*lam))+(4*k+1)*eps ≤ (1/N^12/(2*k))*(lam/(32*k)*(d/(16*k))/16) at numer
  have bcap : lam/(32*k)*(d/(16*k))/16 ≤ b := by dsimp [b]; field_simp; nlinarith [mul_pos L0 d0]
  have enough : eps ≤ (1/N^12/(2*k))*b := calc
    _ ≤ (lam/(32*k))*(k*(4*k*lam))+(4*k+1)*eps := by
      nlinarith [mul_nonneg (show 0 ≤ lam/(32*k) by positivity) (show 0 ≤ k*(4*k*lam) by positivity), mul_nonneg k0.le e0.le]
    _ ≤ _ := numer.trans (mul_le_mul_of_nonneg_left bcap (by positivity))
  have epsb : eps ≤ b := enough.trans (by
    calc
      _ ≤ 1*b := mul_le_mul_of_nonneg_right (by apply (div_le_iff₀ (by positivity)).mpr; nlinarith [one_div_le_one_div_of_le (by norm_num : (0:ℝ)<1) (one_le_pow₀ N1 (n:=12))]) b0.le
      _ = b := one_mul _)
  have g8 : d/(8*k) ≤ g := by apply (div_le_iff₀ (by positivity)).mpr; nlinarith [mul_le_mul_of_nonneg_right k1 gp.le]
  have m : eps+4*b ≤ lam*g/(8*k) := calc
    _ ≤ 5*b := by linarith
    _ ≤ lam*(d/(8*k))/(8*k) := by dsimp [b]; field_simp; nlinarith [mul_pos L0 d0]
    _ ≤ _ := by gcongr
  have spare : 4*b ≤ lam := by
    dsimp [b]; field_simp
    nlinarith [mul_le_mul_of_nonneg_left d1 L0.le,mul_le_mul_of_nonneg_left (show 1 ≤ k^2 by nlinarith [sq_nonneg (k-1)]) L0.le]
  refine ⟨b,(split_reserve_floor hk hn hd (le_refl (d/(16*k)))).2,b0,⟨underspend_payment H ⟨i,(mem i).mpr (by nlinarith)⟩ ⟨j,fun h => by linarith [(mem j).mp h]⟩ v p x live c0 c1 L0 b0 gp p0 bill spare base hi lo enough m⟩⟩

/-- Complete large-oscillation branch on the physical remainder valuation
`f-r`. Columns have been placed on the old labels of their new matched
holders. A least price is all that is required of that matching. -/
theorem spread_payment [Nonempty α] (old f r : α → α → ℝ) (live : α → α → Prop)
    (p : α → ℝ) (s : α) {N d : ℝ} (hk : 2 ≤ (Fintype.card α : ℝ))
    (hn : N=1000*(Fintype.card α : ℝ)) (hd : 1/N^20 ≤ d)
    (r0 : ∀ i j, 0 ≤ r i j) (rsum : ∀ i, ∑ j, r i j = 1) (fε : ∀ i j, |f i j| ≤ 2/N^500)
    (range : ∃ i h, d ≤ r i s-r h s)
    (baseline : ∀ i j, live i j → old i j ≤ old i i+2/N^500)
    (p0 : ∀ i, 0 ≤ p i) (zero : ∃ i, p i=0)
    (support : ∀ i j, f i j-r i j+p j ≤ f i i-r i i+p i)
    (least : ∀ q : α → ℝ, (∀ j, 0 ≤ q j) →
      (∀ i j, f i j-r i j+q j ≤ f i i-r i i+q i) → ∀ j, p j ≤ q j) :
    ∃ b : ℝ, 1/N^100 ≤ b ∧ 0 < b ∧ Nonempty (SplitPayment (fun i j => old i j+(f i j-r i j))
      (fun i => r i s) live 0 1 ((1/N^12)/(2*Fintype.card α)) b) := by
  classical
  let k : ℝ := Fintype.card α
  let lam := d/N^40
  let eps := 2/N^500
  let u (i : α) := f i i-r i i+p i
  let v (i j : α) := old i j+(f i j-r i j)
  have k2 : 2 ≤ k := hk
  have kp : 0 < k := by linarith
  have N0 : 0 < N := by change N=1000*k at hn; linarith
  have dpos : 0 < d := lt_of_lt_of_le (by positivity) hd
  have rp1 (i j : α) : r i j ≤ 1 := by
    rw [← rsum i]; exact Finset.single_le_sum (fun a _ => r0 i a) (Finset.mem_univ _)
  have d1 : d ≤ 1 := by obtain ⟨i,h,ih⟩ := range; linarith [rp1 i s,r0 h s]
  have par := rigidity_amounts hk hn hd (D:=d/2) le_rfl d1
  change 0 < lam ∧ eps ≤ lam ∧ 2*k*eps ≤ 1 ∧ (k+1)*lam < 1 ∧ 4*k*lam < d/2/4 at par
  obtain ⟨lp,ep,exp,kLam,_⟩ := par
  have e0 : 0 ≤ eps := by dsimp [eps]; positivity
  obtain ⟨a,pa⟩ := zero
  have bill := price_bill_at_zero_holder p (r a) (f a) a pa (r0 a) (rsum a) (fε a) (support a)
  change ∑ j, p j ≤ 1+2*k*eps at bill
  have base (i j : α) (op : live i j) : v i j+p j ≤ v i i+p i+eps := by
    dsimp [v,eps]; linarith [baseline i j op,support i j]
  by_cases under : ∑ j, p j ≤ 1-lam
  · exact underspend_column v p (fun i => r i s) live hk hn hd d1 (fun i => r0 i s)
      (fun i => rp1 i s) range p0 under base
  have billLo : 1-lam ≤ ∑ j, p j := (lt_of_not_ge under).le
  let P := Finset.univ.filter (fun j => lam ≤ p j)
  have Pmem (j : α) : j ∈ P ↔ lam ≤ p j := by simp [P]
  have dne : P.Nonempty := by
    by_contra none
    have each (j : α) : p j ≤ lam := (lt_of_not_ge fun hh => none ⟨j,(Pmem _).mpr hh⟩).le
    have sum := Finset.sum_le_sum (s:=Finset.univ) (fun j _ => each j)
    simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at sum
    change ∑ j, p j ≤ k*lam at sum; nlinarith
  have vout (i j : α) (jP : j ∉ P) : f i j-r i j+p j ≤ lam+eps := by
    have pp : p j < lam := lt_of_not_ge fun h => jP ((Pmem j).mpr h)
    linarith [r0 i j,(abs_le.mp (fε i j)).2]
  have inner := least_support_has_low_holder P dne (fun i j => f i j-r i j) p lp p0
    (fun j hj => (Pmem j).mp hj) vout support least
  have rig (i : α) (low : u i ≤ lam+eps) : |r i s-p s| ≤ 4*k*lam :=
    low_utility_price_rigidity p (r i) (f i) s lp.le ep (rsum i) billLo
      (fun j => (abs_le.mp (fε i j)).1) low (support i)
  have p2 : p s ≤ 2 := by
    have one := Finset.single_le_sum (fun j (_ : j ∈ (Finset.univ : Finset α)) => p0 j) (Finset.mem_univ s)
    linarith
  obtain ⟨m,sign,highest,pk,_,domain⟩ := orient_column (fun i => r i s) (p0 s) p2
    (fun i => r0 i s) (fun i => rp1 i s) range
  let z (i : α) := -m*p s+m*r i s
  have absEq (i : α) : |z i|=|r i s-p s| := by
    rcases sign with one | neg
    · simp [z,one,sub_eq_add_neg,add_comm]
    · dsimp [z]; rw [neg,show - -1*p s+ -1*r i s= -(r i s-p s) by ring,abs_neg]
  have outside (i : α) (hp : i ∉ P) : |z i| ≤ 4*k*lam := by rw [absEq]; exact rig i (vout i i hp)
  obtain ⟨ilen,ii,ilow⟩ := inner
  have iz : |z ilen| ≤ 4*k*lam := by rw [absEq]; exact rig _ ilow
  obtain ⟨imax,_,largest⟩ := Finset.univ.exists_max_image z Finset.univ_nonempty
  let D := z imax
  have Dge : d/2 ≤ D := pk.trans (largest highest (Finset.mem_univ _))
  have D2 : D ≤ 2 := (domain (r imax s) (r0 _ _) (rp1 _ _)).2
  have small := (rigidity_amounts hk hn hd Dge d1).2.2.2.2
  let g := D/(4*(k+1))
  obtain ⟨c,H,_,cb,gc,Hne,Hin,fallback,high,low⟩ := choose_high P z (show 0<D by linarith)
    ⟨imax,rfl⟩ outside ⟨ilen,ii,iz⟩ small
  have gpos : 0 < g := by dsimp [g]; apply div_pos (by linarith) (by positivity)
  have gmin : d/(16*k) ≤ g := by
    apply (div_le_iff₀ (by positivity)).mpr
    have eqn : g*(4*(k+1))=D := by dsimp [g]; field_simp
    nlinarith [mul_le_mul_of_nonneg_right (by linarith : 1 ≤ k) gpos.le]
  obtain ⟨p',half,total,diff⟩ := normalize_prices p p0 (show 0 ≤ 2*k*eps by positivity) exp bill
  have amounts := nearfull_amounts hk hn hd gmin
  have bp (i j : α) (ij : live i j) : v i j+p' j ≤ v i i+p' i+(4*k+1)*eps := by
    nlinarith [diff i j,base i j ij,mul_nonneg kp.le e0]
  obtain ⟨pay⟩ := nearfull_payment P H v p' z live hk Hne Hin fallback outside gc
    (by linarith) gpos (by positivity) lp high low
    (fun j => (show 0 ≤ p j/2 by linarith [p0 j]).trans (half j))
    (fun j jP => (div_le_div_of_nonneg_right ((Pmem j).mp jP) (by norm_num : (0:ℝ)≤2)).trans (half j))
    total bp amounts.1 amounts.2
  exact ⟨_,(split_reserve_floor hk hn hd gmin).1,by positivity,⟨pay.affineChart domain⟩⟩

/-- The complete numerical outcome of the financing operation on the
unplaced physical withdrawal remainders. The small-range alternative has all
three bounds needed by the already-priced single-pair procedure. In the
large-range alternative the protocol chooses the remainder placement and
returns an explicit feasible plan on one original physical feature. -/
theorem financed_remainders [Nonempty α] (old f r : α → α → ℝ) (live : α → α → Prop)
    (anchor s : α) {N d e t : ℝ} (hk : 2 ≤ (Fintype.card α : ℝ))
    (hn : N=1000*(Fintype.card α : ℝ)) (tp : 0<t) (tbound : t ≤ 1/N^1200)
    (ebound : e ≤ t/N^16) (r0 : ∀ i j, 0 ≤ r i j) (rsum : ∀ i, ∑ j, r i j = 1)
    (fbound : ∀ i j, |f i j| ≤ e) (osc : ∀ i h j, |r i j-r h j| ≤ d)
    (range : ∃ i h, d ≤ r i s-r h s) (witness : ∀ j, ∃ i, r i j=r i anchor)
    (baseline : ∀ i j, live i j → old i j ≤ old i i+1/N^500) :
    (let k : ℝ := Fintype.card α; let short := 1/N^500+2*e+4*d; let g := t/2
     (∀ i j, live i j → old i j+(f i j-r i j) ≤ old i i+(f i i-r i i)+short) ∧
     short ≤ 1/N^12 ∧ 20*k*e ≤ g/(4*k) ∧ k^3*(short+2*(1/N^600)+10*e+g/(16*k^2)) ≤ 1/4) ∨
    (∃ (M : Equiv.Perm α) (b : ℝ), 1/N^100 ≤ b ∧ 0 < b ∧ Nonempty (SplitPayment
      (fun i j => old i j+(f i (M j)-r i (M j))) (fun i => r i s) live 0 1
      ((1/N^12)/(2*Fintype.card α)) b)) := by
  classical
  let k : ℝ := Fintype.card α
  have n1 : 1 ≤ N := by linarith
  have n0 : 0 < N := by linarith
  by_cases flat : d < 1/N^20
  · left
    refine ⟨?_,flat_amounts hk hn tp tbound ebound flat⟩
    intro i j ij
    have ei := abs_le.mp (fbound i i)
    have ej := abs_le.mp (fbound i j)
    have ri := abs_le.mp (equal_witnesses_give_flat_rows r anchor osc witness i i)
    have rj := abs_le.mp (equal_witnesses_give_flat_rows r anchor osc witness i j)
    linarith [baseline i j ij]
  · right
    have large : 1/N^20 ≤ d := le_of_not_gt flat
    let G : α → α → Prop := fun _ _ => True
    let a := fun i j => f i j-r i j
    let idM : Equiv.Perm α := Equiv.refl α
    have idopen : Matching.Feasible G idM := fun _ => trivial
    obtain ⟨M,optim⟩ := Matching.optimal_exists G a idopen
    have r1 (i j : α) : r i j ≤ 1 := by rw [← rsum i]; exact Finset.single_le_sum (fun j _ => r0 i j) (Finset.mem_univ _)
    have e0 : 0 ≤ e := le_trans (abs_nonneg _) (fbound s s)
    have near : Matching.NearFavorite G a idM (2*e+1) := by
      intro i j _; dsimp [a,idM]; linarith [(abs_le.mp (fbound i j)).2,(abs_le.mp (fbound i i)).1,r0 i j,r1 i i]
    obtain ⟨p,p0,sup,_,least⟩ := Matching.supporting_matching G a M idM optim idopen (by linarith) near
    obtain ⟨j₀,pzero⟩ := Matching.least_has_zero G a M p p0 sup least
    have eps : e ≤ 2/N^500 := by
      have et : e ≤ t := ebound.trans (by apply (div_le_iff₀ (by positivity)).mpr; nlinarith [mul_le_mul_of_nonneg_left (one_le_pow₀ n1 (n:=16)) tp.le])
      have tiny := one_div_le_one_div_of_le (show 0<N^500 by positivity) (pow_le_pow_right₀ n1 (show 500 ≤ 1200 by decide))
      exact (et.trans tbound).trans (tiny.trans (div_le_div_of_nonneg_right (by norm_num) (by positivity)))
    let f' := fun i j => f i (M j)
    let r' := fun i j => r i (M j)
    let p' := fun j => p (M j)
    let s' := M.symm s
    have eqs : ∀ i, r' i s'=r i s := by simp [r',s']
    have support' (i j : α) : f' i j-r' i j+p' j ≤ f' i i-r' i i+p' i := sup i (M j) trivial
    have least' (q : α → ℝ) (q0 : ∀ j, 0 ≤ q j)
        (qs : ∀ i j, f' i j-r' i j+q j ≤ f' i i-r' i i+q i) (j : α) : p' j ≤ q j := by
      have supports : Matching.Supports G a M (fun j => q (M.symm j)) := by
        intro i j _; simpa [a,f',r'] using qs i (M.symm j)
      simpa [p'] using least (fun j => q (M.symm j)) (fun j => q0 _) supports (M j)
    have rows (i : α) : ∑ j, r' i j=1 := by simpa [r',Equiv.sum_comp] using rsum i
    have span : ∃ i h, d ≤ r' i s'-r' h s' := by simpa [eqs] using range
    obtain ⟨b,floor,b0,pay⟩ := spread_payment old f' r' live p' s' hk hn large (fun i j => r0 i _) rows
      (fun i j => (fbound i (M j)).trans eps) span
      (fun i j ij => (baseline i j ij).trans (add_le_add (le_refl _) (div_le_div_of_nonneg_right (show (1:ℝ) ≤ 2 by norm_num) (show 0 ≤ N^500 by positivity))))
      (fun j => p0 _) ⟨M.symm j₀,by simpa [p'] using pzero⟩ support' least'
    exact ⟨M,b,floor,b0,by simpa only [eqs,f',r'] using pay⟩

end
end Cake.NearCubic.Financing
