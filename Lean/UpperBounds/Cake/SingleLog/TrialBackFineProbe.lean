import Cake.NearCubic.FineMenu
import Cake.SingleLog.TrialBackFees

/-! Before scattering the fine foreground pairs, inspect cached private
invoices. A small reference distance produces an actual measured pair to
put into the trial audit. Its absence proves the signed oscillations needed
by the nominal scattering and payment routine. -/
namespace Cake.SingleLog.TrialBack
open Cake.NearCubic Physical Witness Trial Invoices TrialAudit CrossRead FineMenu
open Classical
noncomputable section
variable {n m : ℕ} [NeZero n]

def fineProbe (p : Paid n m) (left right : Fin n → Fin m) (r : Fin n)
    (other : PrivateParent n → PrivateParent n) (N : ℕ) (b : Fin n → ℝ)
    (Z : Fin n → Piece (PrivateParent n)) (H : ℝ) : Dialogue (Fin n) (Option (Fin n × Pair n)) :=
  let q := 1/(N:ℝ)^3000
  match smallIndex p.amounts p.posted left right b q (q*H/(N:ℝ)^6) with
  | some (s,i) =>
    let X := actualRange p.amounts p.posted i (left s) (right s)
    (FineTests.small p.stock r i other N (Z i) X).bind fun pair => .ret (some (i,pair))
  | none => .ret none

theorem fineProbe_checked (v : Fin n → Valuation) (p : Paid n m) (left right : Fin n → Fin m)
    (r : Fin n) (other : PrivateParent n → PrivateParent n) (N : ℕ) (b : Fin n → ℝ)
    (Z : Fin n → Piece (PrivateParent n)) (H : ℝ) (hk : 2≤(n:ℝ)) (hn : (N:ℝ)=1000*(n:ℝ))
    (bp : ∀ i, 0<b i) (Hp : 0<H) (cal : ∀ i, val (Z i) ≤ 4*(n:ℝ)*b i)
    (length : ∀ i, ref (Z i)=H) (validZ : ∀ i, Good v r i p.stock (Z i))
    (real : ∀ i j, RealInvoice v i r p.template (p.amounts i j) (p.posted i j))
    (ordered : ∀ i j h, p.amounts i j≤p.amounts i h → (p.posted i j).price≤(p.posted i h).price)
    (nonneg : ∀ i j, 0≤p.amounts i j)
    (far : ∀ s, ∃ i, (1/(N:ℝ)^3000)*b i ≤ |p.amounts i (left s)-p.amounts i (right s)|)
    (zeroL : ∀ s, ∃ i, p.amounts i (left s)=0) (zeroR : ∀ s, ∃ i, p.amounts i (right s)=0)
    (apart : ∀ a, a≠other a) (fits : ∀ a, H≤total r (p.stock (other a)))
    (ledgers : ∀ a, Sound v (p.stock a)) :
    let q := 1/(N:ℝ)^3000
    Dialogue.Checked v (fun out =>
      match out with
      | some (i,w) => GoodPair v p r i w ∧ (q/(N:ℝ)^35)*b i < |val w.1-val w.2|
      | none => ∀ s, ∃ i j, q*H/(N:ℝ)^6 ≤
        |(gain p.posted left s i-gain p.posted right s i)-(gain p.posted left s j-gain p.posted right s j)|)
      ((2*Nat.log 2 (N^3006)+2)+2) (fineProbe p left right r other N b Z H) := by
  intro q
  have N0 : 0<(N:ℝ) := by linarith
  have N1 : 1≤(N:ℝ) := by linarith
  have qp : 0<q := by dsimp [q]; positivity
  have q1 : q≤1 := (div_le_one (by positivity)).mpr (one_le_pow₀ N1)
  let g := q*H/(N:ℝ)^6
  have gH : g≤H := (div_le_self (mul_nonneg qp.le Hp.le) (one_le_pow₀ N1)).trans (by
    simpa using mul_le_mul_of_nonneg_right q1 Hp.le)
  have sel := smallIndex_spec p.amounts p.posted left right b q g bp qp far zeroL zeroR nonneg ordered
  unfold fineProbe
  change Dialogue.Checked v _ _ (match smallIndex p.amounts p.posted left right b q g with
      | some (s,i) => (FineTests.small p.stock r i other N (Z i) (actualRange p.amounts p.posted i (left s) (right s))).bind fun w => .ret (some (i,w))
      | none => .ret none)
  cases eq : smallIndex p.amounts p.posted left right b q g with
  | none => rw [eq] at sel; exact .ret sel
  | some si =>
    obtain ⟨s,i⟩ := si
    rw [eq] at sel
    let X := actualRange p.amounts p.posted i (left s) (right s)
    have part := range_spec v p.template p.money r i p.amounts p.posted (left s) (right s) (real i)
    have tiny : ref X ≤ q*ref (Z i)/(N:ℝ)^6 := by rw [length,part.2.1]; exact sel.2.le
    have test := FineTests.small_checked v p.stock r i other N hk hn (bp i) (Z i) X
      (validZ i) part.1 (by rw [length]; exact Hp) (cal i) (by rw [part.2.2]; exact sel.1)
      tiny apart (by rw [part.2.1]; exact sel.2.le.trans (gH.trans (fits _))) ledgers
    apply test.bind (n:=0)
    rintro w ⟨ga,gb,dis,ref,lg⟩
    exact .ret ⟨⟨ga,gb,dis,ref⟩,lg⟩

end
end Cake.SingleLog.TrialBack
