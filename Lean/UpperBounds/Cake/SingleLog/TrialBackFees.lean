import Cake.SingleLog.TrialBackSurvey

/-! Run all shortfall and marked-margin probes of the two calibrated
trials. Only their selected witnesses, and the previously found small-pair
witness if present, are put on the cross-read list. -/
namespace Cake.SingleLog.TrialBack
open Cake.NearCubic Physical Witness Invoices TrialAudit TrialList
noncomputable section
variable {n m : ℕ} [NeZero n]

def feesForBoth (G : Fin n → Fin n → Prop) (mark : Bool → Fin n → Fin n → Prop)
    (p : Bool → Paid n m) (r : Fin n) (other : Bool → PrivateParent n → PrivateParent n)
    (N : ℕ) (b : Fin n → ℝ) (Z : Bool → Fin n → Piece (PrivateParent n))
    (first : Bool → Option (Fin n × Pair n)) : Dialogue (Fin n) (Audited n) :=
  (plainAudit G p r other).bind fun shorts =>
    (fees G (mark false) (p false) r (other false) N b (Z false)).bind fun a =>
      (fees G (mark true) (p true) r (other true) N b (Z true)).bind fun d =>
        .ret {shorts with fees := fun t => if t then d else a, first := first}

def feeCost (n N : ℕ) := n*(2*(Nat.log 2 (N^3020)+2)+(4*N+16))

theorem feesForBoth_recorded (v : Fin n → Valuation) (G : Fin n → Fin n → Prop)
    (mark : Bool → Fin n → Fin n → Prop) (p : Bool → Paid n m) (r : Fin n)
    (other : Bool → PrivateParent n → PrivateParent n) {N : ℕ}
    (cap : Bool → ℝ) (row : Bool → Fin n → ℝ) (off : Bool → Fin n → Fin n → ℝ)
    (valid : ∀ t, Valid v G (p t) r (other t) N (cap t) (row t) (off t))
    (b : Fin n → ℝ) (Z : Bool → Fin n → Piece (PrivateParent n))
    (hk : 2≤(n:ℝ)) (hn : (N:ℝ)=1000*(n:ℝ)) (bp : ∀ i, 0<b i)
    (good : ∀ t i, Good v r i (p t).stock (Z t i)) (H : ∀ t i, 0<ref (Z t i))
    (cal : ∀ t i, b i ≤ val (Z t i)) (Hcap : ∀ t i, ref (Z t i) ≤ cap t)
    (promise : ∀ t i j, G i j → mark t i j → (1/(N:ℝ)^3000)*ref (Z t i)/(N:ℝ)^20 ≤
      (-(p t).menu.cost (p t).posted i ((p t).assignment i)+(p t).price ((p t).assignment i)) -
      (-(p t).menu.cost (p t).posted i j+(p t).price j))
    (first : Bool → Option (Fin n × Pair n))
    (firstOK : ∀ t i w, first t=some (i,w) → GoodPair v (p t) r i w ∧
      ((1/(N:ℝ)^3000)/(N:ℝ)^35)*b i < |val w.1-val w.2|) :
    Dialogue.Checked v (fun s => TestSpec v p r G mark s b N (1/(N:ℝ)^3000) ∧ s.first=first)
      ((n*(4*N+14)+n*(4*N+14))+(feeCost n N+feeCost n N))
      (feesForBoth G mark p r other N b Z first) := by
  have enough : 4≤N := by exact_mod_cast (show (4:ℝ)≤N by linarith)
  apply (plainAudit_checked v G p r other enough cap row off valid b (1/(N:ℝ)^3000)).bind
  intro shorts hs
  apply (fees_checked v G (mark false) (p false) r (other false) (valid false)
    b (Z false) hk hn bp (good false) (H false) (cal false) (Hcap false) (promise false)).bind
  intro a ha
  apply (fees_checked v G (mark true) (p true) r (other true) (valid true)
    b (Z true) hk hn bp (good true) (H true) (cal true) (Hcap true) (promise true)).bind (n:=0)
  intro d hd
  apply Dialogue.Checked.ret
  refine ⟨⟨hs.1,?_,firstOK⟩,rfl⟩
  intro t; cases t
  · exact ha
  · exact hd


theorem feesForBoth_checked (v : Fin n → Valuation) (G : Fin n → Fin n → Prop)
    (mark : Bool → Fin n → Fin n → Prop) (p : Bool → Paid n m) (r : Fin n)
    (other : Bool → PrivateParent n → PrivateParent n) {N : ℕ}
    (cap : Bool → ℝ) (row : Bool → Fin n → ℝ) (off : Bool → Fin n → Fin n → ℝ)
    (valid : ∀ t, Valid v G (p t) r (other t) N (cap t) (row t) (off t))
    (b : Fin n → ℝ) (Z : Bool → Fin n → Piece (PrivateParent n))
    (hk : 2≤(n:ℝ)) (hn : (N:ℝ)=1000*(n:ℝ)) (bp : ∀ i, 0<b i)
    (good : ∀ t i, Good v r i (p t).stock (Z t i)) (H : ∀ t i, 0<ref (Z t i))
    (cal : ∀ t i, b i ≤ val (Z t i)) (Hcap : ∀ t i, ref (Z t i) ≤ cap t)
    (promise : ∀ t i j, G i j → mark t i j → (1/(N:ℝ)^3000)*ref (Z t i)/(N:ℝ)^20 ≤
      (-(p t).menu.cost (p t).posted i ((p t).assignment i)+(p t).price ((p t).assignment i)) -
      (-(p t).menu.cost (p t).posted i j+(p t).price j))
    (first : Bool → Option (Fin n × Pair n))
    (firstOK : ∀ t i w, first t=some (i,w) → GoodPair v (p t) r i w ∧
      ((1/(N:ℝ)^3000)/(N:ℝ)^35)*b i < |val w.1-val w.2|) :
    Dialogue.Checked v (fun s => TestSpec v p r G mark s b N (1/(N:ℝ)^3000))
      ((n*(4*N+14)+n*(4*N+14))+(feeCost n N+feeCost n N))
      (feesForBoth G mark p r other N b Z first) := by
  exact (feesForBoth_recorded v G mark p r other cap row off valid b Z hk hn bp good H cal Hcap promise first firstOK).post
    (fun _ h => h.1)

end
end Cake.SingleLog.TrialBack
