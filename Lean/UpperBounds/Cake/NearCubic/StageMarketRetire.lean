import Cake.NearCubic.StageMarket
import Cake.NearCubic.StagePaidBranch

/-! A successful payment extends the fixed stocks by *actual grants*, and
the recursive market uses the actual new reserve. Physical conservation and
cross-date envy witnesses lift a real child answer back to the parent. -/
namespace Cake.NearCubic.Stage
open Classical Finset Physical Matching Certificates
open scoped BigOperators
noncomputable section
variable {n k : ℕ}

theorem distributed_content {v : Fin k → Valuation} {r : Fin k} {amounts bank out}
    (d : Distributed v r amounts bank out) {A : Type*} [AddCommMonoid A] (w : Content A) :
    (out.1.map w.cells).sum + w.cells out.2 = w.cells bank := by
  induction d with
  | nil => simp
  | cons h _ ih =>
    simp only [List.map_cons,List.sum_cons,add_assoc]
    rw [ih]; exact h.2.2.1.conserves w

namespace Market
def afterPay (s : Market n) (out : Grants s.k) (D : Fin s.k → Fin s.k → Prop)
    (M : Equiv.Perm (Fin s.k)) : Market n where
  k := s.k
  positive := s.positive
  buyer := s.buyer
  label := s.label
  fixed j := s.fixed j ++ payPart out (some j)
  bank := out.2
  graph i j := s.graph i j ∧ ¬D i j
  incumbent := M

theorem content_nonneg (v : Valuation) (C : List (Cell k)) : 0 ≤ (byValue v).cells C := by
  induction C with
  | nil => exact le_rfl
  | cons c cs ih => exact add_nonneg (v.mass_nonneg _ _) ih

theorem grant_content {v : Fin k → Valuation} {bank : Stock k} {p : Fin k → ℝ}
    {r : Fin k} {h : ℝ} {out : Grants k} (d : Distributed v r (grantAmounts (total r bank) p h) bank out)
    {A : Type*} [AddCommMonoid A] (w : Content A) :
    (∑ j : Fin k, w.cells (payPart out (some j))) + w.cells out.2 = w.cells bank := by
  have len : out.1.length=k := by simpa [grantAmounts] using congrArg List.length d.reference
  have pack : List.ofFn (fun j : Fin k => payPart out (some j)) = out.1 := by
    apply List.ext_getElem
    · simpa using len.symm
    · intro i hi hj; simp [payPart,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hj]
  calc _ = ((List.ofFn (fun j : Fin k => payPart out (some j))).map w.cells).sum + w.cells out.2 := by
               rw [List.map_ofFn,Fin.sum_ofFn]; rfl
         _ = _ := by rw [pack]; exact distributed_content d w

theorem grant_sound {v : Fin k → Valuation} {bank : Stock k} {p : Fin k → ℝ}
    {r : Fin k} {h : ℝ} {out : Grants k} (d : Distributed v r (grantAmounts (total r bank) p h) bank out)
    (j : Fin k) : Sound v (payPart out (some j)) := by
  have len : out.1.length=k := by simpa [grantAmounts] using congrArg List.length d.reference
  have hit : j.val<out.1.length := by rw [len]; exact j.isLt
  simpa only [payPart,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hit,Option.getD_some]
    using d.ledger.1 _ (List.getElem_mem hit)

theorem afterPay_sheet (s : Market n) {v : Fin s.k → Valuation} {r : Fin s.k} {p : Fin s.k → ℝ} {h : ℝ} {out : Grants s.k}
    (d : Distributed v r (grantAmounts (total r s.bank) p h) s.bank out)
    (D : Fin s.k → Fin s.k → Prop) (M : Equiv.Perm (Fin s.k))
    {A : Type*} [AddCommMonoid A] (w : Content A) : (s.afterPay out D M).sheet w = s.sheet w := by
  change (∑ j, w.cells (s.fixed j ++ payPart out (some j))) + w.cells out.2 = _
  simp only [Content.cells_append,sum_add_distrib,add_assoc,grant_content d w]; rfl

theorem afterPay_amount (s : Market n) {out : Grants s.k} (D : Fin s.k → Fin s.k → Prop)
    (M : Equiv.Perm (Fin s.k)) (i j : Fin s.k) (pos : 0<total i s.bank) :
    (s.afterPay out D M).fixedAmount i j = postFixed s.bank out s.fixedAmount i j/share s.bank out i none := by
  change total i (s.fixed j ++ payPart out (some j)) / total i out.2 = _
  have append : total i (s.fixed j ++ payPart out (some j)) = total i (s.fixed j) + total i (payPart out (some j)) := by simp [total]
  rw [append]
  simp only [postFixed,fixedAmount,share,payPart,←add_div,div_div_div_cancel_right₀ pos.ne']

theorem afterPay_ready_from_stock (s : Market n) (v : Fin n → Valuation) (fixedSound : ∀ j, Sound (s.localValues v) (s.fixed j))
    (bankPositive : ∀ i, 0<total i s.bank) (disjoint : ∀ x, s.sheet (atPoint x) ≤ 1)
    {D : Fin s.k → Fin s.k → Prop} {M : Equiv.Perm (Fin s.k)} {out : Grants s.k}
    {r : Fin s.k} {p : Fin s.k → ℝ} {h : ℝ}
    (paid : PaySpec (s.localValues v) s.bank r p s.graph D s.fixedAmount M (tolerance s.k) h (out,none))
    (el : Elementary (fun i j => s.graph i j ∧ ¬D i j)) : Ready v (s.afterPay out D M) := by
  obtain ⟨d,stays,pos,near,safe⟩ := paid
  constructor
  · intro j c hc i
    rcases List.mem_append.mp hc with before|after
    · exact fixedSound j c before i
    · exact grant_sound d j c after i
  · exact d.ledger.2
  · exact fun _ i => (pos i).1
  · exact stays
  · intro i j edge
    rw [afterPay_amount s D M i j (bankPositive i),afterPay_amount s D M i _ (bankPositive i)]
    exact near i j edge
  · exact el
  · intro q; rw [afterPay_sheet s d D M]; exact disjoint q

theorem afterPay_correct_from_stock (s : Market n) (v : Fin n → Valuation) (fixedSound : ∀ j, Sound (s.localValues v) (s.fixed j))
    (bankPositive : ∀ i, 0<total i s.bank)
    {D : Fin s.k → Fin s.k → Prop} {M : Equiv.Perm (Fin s.k)} {out : Grants s.k}
    {r : Fin s.k} {p : Fin s.k → ℝ} {h : ℝ}
    (paid : PaySpec (s.localValues v) s.bank r p s.graph D s.fixedAmount M (tolerance s.k) h (out,none))
    (X : Allocation (Fin n)) (child : Correct v (s.afterPay out D M) X) : Correct v s X := by
  obtain ⟨d,stays,pos,near,safe⟩ := paid
  obtain ⟨geom,N,feas,bounds,favorites⟩ := child
  have fixed (w : Valuation) (j : Fin s.k) :
      (byValue w).cells ((s.afterPay out D M).fixed j) =
      (byValue w).cells (s.fixed j) + (byValue w).cells (payPart out (some j)) := Content.cells_append _ _ _
  refine ⟨⟨geom.bounded,geom.merged,geom.separate,fun q => (geom.conserves q).trans (afterPay_sheet s d D M _)⟩,
    N,fun i => (feas i).1,?_,?_⟩
  · intro w j
    obtain ⟨lo,hi⟩ := bounds w j
    rw [fixed] at lo hi
    have totalC := grant_content d (byValue w)
    have part := single_le_sum (s := univ) (f := fun j : Fin s.k => (byValue w).cells (payPart out (some j)))
        (fun i _ => content_nonneg w _) (mem_univ j)
    change _ ≤ _ ∧ _ ≤ _
    exact ⟨(le_add_of_nonneg_right (content_nonneg w _)).trans lo,hi.trans (by dsimp [afterPay]; linarith)⟩
  · intro i j edge
    by_cases removed : D i j
    · let w := s.localValues v i
      have gap := safe i j removed
      have phys : (byValue w).cells out.2 + ((byValue w).cells (s.fixed j)+(byValue w).cells (payPart out (some j))) ≤
          (byValue w).cells (s.fixed (M i))+(byValue w).cells (payPart out (some (M i))) := by
        have actual (a : Fin s.k) := cells_actual (fixedSound a) i
        have grants (a : Fin s.k) := cells_actual (grant_sound d a) i
        change total i out.2/total i s.bank ≤ _ at gap
        simp only [postFixed,fixedAmount,share] at gap
        change (byValue (s.localValues v i)).cells out.2 + _ ≤ _
        simp only [w,cells_actual d.ledger.2 i,actual,grants]
        apply (div_le_div_iff_of_pos_right (bankPositive i)).mp
        simp only [add_div]; linarith
      obtain ⟨_,hi⟩ := bounds w j
      obtain ⟨lo,_⟩ := bounds w (M i)
      rw [fixed] at hi lo
      change _ ≤ _ + (byValue w).cells out.2 at hi
      exact (hi.trans ((by linarith : _ ≤ (byValue w).cells (s.fixed (M i)) +
          (byValue w).cells (payPart out (some (M i)))))).trans (lo.trans (favorites i (M i) (stays i)))
    · exact favorites i j ⟨edge,removed⟩

theorem afterPay_ready (s : Market n) (v : Fin n → Valuation) (old : Ready v s) (large : 1<s.k)
    {D : Fin s.k → Fin s.k → Prop} {M : Equiv.Perm (Fin s.k)} {out : Grants s.k}
    {r : Fin s.k} {p : Fin s.k → ℝ} {h : ℝ}
    (paid : PaySpec (s.localValues v) s.bank r p s.graph D s.fixedAmount M (tolerance s.k) h (out,none))
    (el : Elementary (fun i j => s.graph i j ∧ ¬D i j)) : Ready v (s.afterPay out D M) :=
  afterPay_ready_from_stock s v old.fixedSound (old.bankPositive large) old.disjoint paid el

theorem afterPay_correct (s : Market n) (v : Fin n → Valuation) (old : Ready v s) (large : 1<s.k)
    {D : Fin s.k → Fin s.k → Prop} {M : Equiv.Perm (Fin s.k)} {out : Grants s.k}
    {r : Fin s.k} {p : Fin s.k → ℝ} {h : ℝ}
    (paid : PaySpec (s.localValues v) s.bank r p s.graph D s.fixedAmount M (tolerance s.k) h (out,none))
    (X : Allocation (Fin n)) (child : Correct v (s.afterPay out D M) X) : Correct v s X :=
  afterPay_correct_from_stock s v old.fixedSound (old.bankPositive large) paid X child

end Market
end
end Cake.NearCubic.Stage
