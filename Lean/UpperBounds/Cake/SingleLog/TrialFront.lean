import Cake.NearCubic.ParkingTrial
import Cake.NearCubic.TrialAudit

/-! One ordinary parking trial, with the full data needed for the physical
shortfall audit. All choices in the dialogue are functions of recorded values. -/
namespace Cake.SingleLog.TrialFront
open Cake.NearCubic Cake.NearCubic.Physical Cake.NearCubic.Trial
open Cake.NearCubic.Parking Cake.NearCubic.TrialAudit Cake.NearCubic.Invoices
open Cake.NearCubic.Matching Cake.NearCubic.Pricing
open Classical Finset
noncomputable section
variable {n d h : ℕ} {S : Type} [Fintype S] [NeZero n]

abbrev Requests (S : Type) [Fintype S] (n h : ℕ) := Fin (Fintype.card (Request S n h))
abbrev InvoicesFor (S : Type) [Fintype S] (n h : ℕ) := Fin n → Requests S n h → Invoice

/-- The placement may scatter foreground slots after their invoices are known. -/
structure Setup (S : Type) [Fintype S] (n d h : ℕ) where
  baseline : Fin n → Fin n → ℝ
  rowMax : Fin n → ℝ
  slots : S → List (Cell n)
  crop : Fin h → Fin n → List (Cell n)
  template : List (Cell n)
  money : Fin n → List (Cell n)
  parking : InvoicesFor S n h → Fin d × Fin n ≃ S
  kept : InvoicesFor S n h → Fin d → Fin n → List (Cell n)

variable (s : Setup S n d h)

def deficit (i j : Fin n) := s.rowMax i - s.baseline i j

def requests (F : ℝ) := amounts (fun _ => F) s.slots (deficit s) s.crop (F/(1000*(n:ℝ))^3)

def spare (r : Fin n) : PrivateParent n → PrivateParent n
  | none => some r
  | some _ => none

def record (F : ℝ) (tab : InvoicesFor S n h) (assignment : Equiv.Perm (Fin n))
    (price : Fin n → ℝ) (cuts : CutTable n) : Paid n (Fintype.card (Request S n h)) :=
  ⟨s.template,s.money,menu (s.parking tab),requests s F,tab,before s.baseline (s.kept tab),assignment,price,cuts⟩

structure Ready (v : Fin n → Valuation) (G : Fin n → Fin n → Prop)
    (B : Equiv.Perm (Fin n)) (r : Fin n) (F : ℝ) : Prop where
  positive : 0<F
  small : ∀ i z, 0≤F-total i (s.slots z) ∧ F-total i (s.slots z)≤F/(1000*(n:ℝ))^10
  withdrawal : ∀ i a j, 0≤total i (s.crop a j) ∧ total i (s.crop a j)≤F/(1000*(n:ℝ))^10
  old : ∀ i, deficit s i (B i) ≤ F/(1000*(n:ℝ))^8
  openMax : ∀ i j, G i j → 0 ≤ deficit s i j
  feasible : Feasible G B
  count : d+h≤1000*n
  templateSound : Sound v s.template
  moneySound : ∀ j, Sound v (s.money j)
  templateFits : ∀ i, F/2 ≤ total i s.template
  moneyFits : ∀ j, F/2 ≤ total r (s.money j)
  parts : ∀ tab i j, (∑ a, total i (s.kept tab a j))+(∑ a, total i (s.crop a j)) =
    ∑ a, total i (s.slots (s.parking tab (a,j)))

private theorem mass_nonnegative {A : Type*} (f : A → ℝ) (nn : ∀ a, 0≤f a) :
    ∀ l, 0≤listMass f l
  | [] => le_rfl
  | a::l => add_nonneg (nn a) (mass_nonnegative f nn l)

private theorem price_room {F N k : ℝ} (F0 : 0<F) (k1 : 1≤k) (Ndef : N=1000*k) :
    k*(3*F/N^8) < F/N^3-F/N^11 ∧ F/N^3+F/N^11≤F/2 := by
  have N1 : 1≤N := by linarith
  have N0 : 0<N := by linarith
  have mono (a b : ℕ) (ab : a≤b) := pow_le_pow_right₀ N1 ab
  have err : F/N^11≤F/N^8 := div_le_div_of_nonneg_left F0.le (by positivity) (mono _ _ (by decide))
  have power : 3*k+1<N^5 := lt_of_lt_of_le (by linarith : 3*k+1<N) (by simpa using mono 1 5 (by decide))
  have budget : (3*k+1)*F/N^8 < F/N^3 := by
    rw [show N^8=N^3*N^5 by ring, div_mul_eq_div_div]
    apply (div_lt_iff₀ (by positivity : 0<N^5)).mpr
    rw [div_mul_eq_mul_div]
    exact (div_lt_div_iff_of_pos_right (by positivity)).mpr (by nlinarith only [mul_lt_mul_of_pos_right power F0])
  have N3 : 4≤N^3 := le_trans (by linarith : 4≤N) (by simpa using mono 1 3 (by decide))
  have low : F/N^3≤F/4 := div_le_div_of_nonneg_left F0.le (by norm_num) N3
  have err3 : F/N^11≤F/N^3 := div_le_div_of_nonneg_left F0.le (by positivity) (mono _ _ (by decide))
  constructor
  · linarith only [err,show k*(3*F/N^8)+F/N^8 < F/N^3 by convert budget using 1; ring]
  · linarith

/-- An actual cyclic payment can also be audited when the nominal optimum
and prices were selected by the fine-case scattering argument. -/
theorem record_valid (v : Fin n → Valuation) (G : Fin n → Fin n → Prop) (B O : Equiv.Perm (Fin n))
    (r : Fin n) (F : ℝ) (ok : Ready s v G B r F) (tab : InvoicesFor S n h)
    (price : Fin n → ℝ) (cuts : CutTable n)
    (truth : ∀ i a, RealInvoice v i r s.template (requests s F i a) (tab i a))
    (ordered : ∀ i j l, requests s F i j ≤ requests s F i l → (tab i j).price≤(tab i l).price)
    (agree : ∀ i a, |(tab i a).price - requests s F i a|≤F/(1000*(n:ℝ))^11)
    (optimal : Optimal G (fun i j => -(menu (h:=h) (s.parking tab)).cost tab i j) O)
    (supports : Supports G (fun i j => -(menu (h:=h) (s.parking tab)).cost tab i j) O price)
    (split : ∀ j, spec v r (flow price (j.val+1)) (s.money j) (cuts j))
    (flows : ∀ j : Fin n, flow price (j.val+1)≤F/2) :
    Valid v G (record s F tab O price cuts) r (spare r) (1000*n) (F/2)
      (fun i => s.rowMax i+d*F) (deficit s) := by
  let N : ℝ := 1000*n
  let x := requests s F
  let book := fun tbl : InvoicesFor S n h => menu (h:=h) (s.parking tbl)
  let M := book tab
  have k1 : 1≤(n:ℝ) := by exact_mod_cast NeZero.pos n
  have N2 : 2≤N := by dsimp [N]; linarith
  have N1 : 1≤N := by linarith
  have ready := menu_ready (d:=d) F N s.slots s.crop (deficit s) B ok.positive N1 ok.small ok.withdrawal ok.old
  have count (i j : Fin n) : ((M.debits i j).length:ℝ)≤N := by
    change (((menu (h:=h) (s.parking tab)).debits i j).length:ℝ)≤1000*(n:ℝ)
    rw [menu_length]; exact_mod_cast ok.count
  have price0 (i a) : 0 ≤ (tab i a).price := (truth i a).2.2 ▸ prefix_nonneg ..
  have nonneg (i j) : 0≤M.cost tab i j :=
    add_nonneg (price0 ..) (mass_nonnegative _ (price0 i) _)
  have cheap := cheap_menu M tab x B N2 ok.positive count (ready.old (s.parking tab)) (ready.small (s.parking tab)) agree
  have offset (i j) (edge : G i j) :
      x i (M.offset i j) = min (F/N^3) (deficit s i j) := by
    simp [x,M,book,requests,amounts,menu,N,max_eq_right (ok.openMax i j edge)]
  have priceLower (i j) (edge : G i j) : min (F/N^3) (deficit s i j)-F/N^11 ≤ M.cost tab i j := by
    have q := (abs_le.mp (agree i (M.offset i j))).1
    change -(F/N^11) ≤ (tab i (M.offset i j)).price - x i (M.offset i j) at q
    rw [offset i j edge] at q
    unfold Menu.cost
    linarith only [q,mass_nonnegative _ (price0 i) (M.debits i j)]
  have room := price_room ok.positive k1 (show N=1000*n from rfl)
  have unclipped := assigned_unclipped O B (fun i j _ => nonneg i j)
    optimal ok.feasible cheap (deficit s) priceLower room.1
  refine ⟨?_,?_,?_,?_,truth,split,?_,optimal.1,?_,?_,supports,?_,?_,?_,ordered,?_⟩
  · linarith [ok.positive]
  · intro z; cases z with | none => exact ok.templateSound | some j => exact ok.moneySound j
  · intro z; cases z with | none => exact ok.moneyFits r | some j => exact ok.templateFits r
  · intro z; cases z <;> simp [spare]
  · exact invoice_identity (s.parking tab) (fun _ => F) s.slots (s.kept tab) s.crop s.baseline s.rowMax _ (ok.parts tab)
  · intro i; exact (offset i _ (optimal.1 i)).trans (unclipped i)
  · intro i j e; exact (offset i j e).le.trans (min_le_right ..)
  · intro i a; change (tab i a).price≤F/2
    linarith only [(abs_le.mp (agree i a)).2,show x i a≤F/N^3 from ready.fits i a,room.2]
  · exact flows
  · intro i j; exact (menu_length (s.parking tab) i j).le.trans ok.count
  · intro i j
    change |(tab i j).price - requests s F i j| ≤ (2*(F/2))/((1000*n : ℕ):ℝ)^11
    push_cast
    rw [show 2*(F/2)=F by ring]; exact agree i j


/-- Run the ordinary trial, retaining the unclipped assigned offset, all true
invoices and the cyclic flow bounds needed in the localization argument. -/
theorem checked (v : Fin n → Valuation) (G : Fin n → Fin n → Prop)
    (B : Equiv.Perm (Fin n)) (r : Fin n) (F : ℝ) (ok : Ready s v G B r F) :
    let N : ℝ := 1000*n
    let x := requests s F
    let book := fun tab => menu (h:=h) (s.parking tab)
    Dialogue.Checked v (fun out => match out with
      | Report.difference i a pos => x i a=chartPrefix (v i) s.template pos ∧
        F/N^11 < |chartPrefix (v r) s.template pos-chartPrefix (v i) s.template pos|
      | .malformed => False
      | .paid M tab O p cuts => M=book tab ∧
        Valid v G (record s F tab O p cuts) r (spare r) (1000*n) (F/2)
          (fun i => s.rowMax i+d*F) (deficit s))
      (n*(Fintype.card (Request S n h)*2)+n*(n+1))
      (payTrial G B r s.template s.money x book N F) := by
  intro N x book
  have k1 : 1≤(n:ℝ) := by exact_mod_cast NeZero.pos n
  have N2 : 2≤N := by dsimp [N]; linarith
  have N1 : 1≤N := by linarith
  have fits := physical_fits k1 (show N=1000*n from rfl) ok.positive
  have ready := menu_ready (d:=d) F N s.slots s.crop (deficit s) B ok.positive N1 ok.small ok.withdrawal ok.old
  have count (tab : InvoicesFor S n h) (i j : Fin n) : (((book tab).debits i j).length:ℝ)≤N := by
    change (((menu (h:=h) (s.parking tab)).debits i j).length:ℝ)≤1000*(n:ℝ)
    rw [menu_length]; exact_mod_cast ok.count
  apply (invoiceTable_checked v r s.template ok.templateSound x ready.nonneg
    (fun i a => (ready.fits i a).trans (fits.1.trans (ok.templateFits i)))).bind
  intro tab truth
  cases test : badInvoice tab x (F/N^11) with
  | some pair =>
    rcases pair with ⟨i,a⟩
    have raw : F/N^11 < |(tab i a).price-x i a| := by
      unfold badInvoice at test
      split at test
      next h =>
        injection test with eq
        have observed := Classical.choose_spec h
        rw [eq] at observed
        exact observed
      next => contradiction
    apply Dialogue.Checked.ret
    exact ⟨(truth.1 i a).2.1.symm,by simpa [(truth.1 i a).2.1,(truth.1 i a).2.2] using raw⟩
  | none =>
    have agree (i a) : |(tab i a).price-x i a|≤F/N^11 := by
      unfold badInvoice at test
      split at test
      next => contradiction
      next h => exact le_of_not_gt fun z => h ⟨(i,a),z⟩
    let M := book tab
    have price0 (i a) : 0 ≤ (tab i a).price := (truth.1 i a).2.2 ▸ prefix_nonneg .. 
    have nonneg (i j) : 0≤M.cost tab i j :=
      add_nonneg (price0 ..) (mass_nonnegative _ (price0 i) _)
    have cheap := cheap_menu M tab x B N2 ok.positive (count tab) (ready.old (s.parking tab)) (ready.small (s.parking tab)) agree
    have cap0 : 0≤3*F/N^8 := by have := ok.positive; positivity
    have ticket := plain_price_exists G (M.cost tab) B cap0 (fun i j _ => nonneg i j) ok.feasible cheap
    apply (runPriced_checked G (M.cost tab) (fun _ _ => False) _ 0 r s.money v ok.moneySound
      (fun j => fits.2.trans (ok.moneyFits j)) ticket).bind (n:=0)
    rintro _ ⟨p,cuts,rfl,split⟩
    apply Dialogue.Checked.ret
    exact ⟨rfl,record_valid s v G B p.assignment r F ok tab p.price cuts truth.1 truth.2.2 agree
      p.optimal p.support split (fun j => ((flow_bounds p.price (NeZero.pos n) p.nonnegative p.priceCap _).2.trans fits.2))⟩

end
end Cake.SingleLog.TrialFront
