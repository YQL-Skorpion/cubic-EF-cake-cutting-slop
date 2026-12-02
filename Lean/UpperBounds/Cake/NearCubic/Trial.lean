import Cake.NearCubic.LineChart
import Cake.NearCubic.Gather
import Cake.NearCubic.Matching
import Cake.NearCubic.Forcing
import Cake.NearCubic.Pricing

/-! A trial's observable reference-unit invoices and the cyclic realization
of numerical supporting credits using ordinary Robertson--Webb queries. -/
namespace Cake.NearCubic.Trial
open scoped BigOperators
open Cake.NearCubic.Physical
noncomputable section

variable {n m : ℕ}

/-- Both fields are explicit responses. The position is saved to localize a
later discrepancy, the common-reference reading prices the current trial. -/
structure Invoice where
  point : ℝ
  price : ℝ

def invoice (i ref : Fin n) (C : List (Cell n)) (target : ℝ) : Dialogue (Fin n) Invoice :=
  if target=0 then .ret ⟨0,0⟩ else
    (mark i C target).bind fun x => (readPrefix ref C x).bind fun val => .ret ⟨x,val⟩

def RealInvoice (v : Fin n → Valuation) (i ref : Fin n) (C : List (Cell n)) (target : ℝ) (out : Invoice) :=
  0 ≤ out.point ∧ chartPrefix (v i) C out.point=target ∧ chartPrefix (v ref) C out.point=out.price

theorem invoice_checked (v : Fin n → Valuation) (i ref : Fin n) (C : List (Cell n))
    (ledger : Sound v C) (x : ℝ) (x0 : 0 ≤ x) (fits : x ≤ total i C) :
    Dialogue.Checked v (RealInvoice v i ref C x) 2 (invoice i ref C x) := by
  by_cases zero : x=0
  · subst x; simp only [invoice,if_true]; exact .ret ⟨le_rfl,prefix_zero ..,prefix_zero ..⟩
  · rw [invoice,if_neg zero]
    apply (mark_checked v i C ledger x x0 fits).bind (n:=1)
    rintro pos ⟨p0,mark⟩
    simpa using (readPrefix_checked v ref C ledger pos).bind (fun val => Dialogue.ret (Invoice.mk pos val)) (n:=0)
      (p':=RealInvoice v i ref C x) (by rintro _ rfl; exact .ret ⟨p0,mark,rfl⟩)

/-- Reuse the same physical answer on repeated targets. This matters on a
plateau of the requesting buyer, where another valid answer can have a
different reference price. -/
private def canonical (x : Fin m → ℝ) (j : Fin m) : Fin m :=
  (Finset.univ.filter (fun a => x a=x j)).min' ⟨j,by simp⟩

private theorem canonical_target (x : Fin m → ℝ) (j : Fin m) : x (canonical x j)=x j :=
  by
    let S := Finset.univ.filter (fun a => x a=x j)
    have ok : canonical x j ∈ S := Finset.min'_mem S _
    exact (Finset.mem_filter.mp ok).2

private theorem canonical_eq (x : Fin m → ℝ) {j l : Fin m} (same : x j=x l) :
    canonical x j=canonical x l := by simp [canonical,same]

def invoiceTable (r : Fin n) (C : List (Cell n)) (x : Fin n → Fin m → ℝ) :
    Dialogue (Fin n) (Fin n → Fin m → Invoice) :=
  (Dialogue.gather n (fun i => Dialogue.gather m (invoice i r C ∘ x i))).bind fun raw =>
    .ret (fun i j => raw i (canonical (x i) j))

theorem invoiceTable_checked (v : Fin n → Valuation) (r : Fin n) (C : List (Cell n))
    (ledger : Sound v C) (x : Fin n → Fin m → ℝ) (nonneg : ∀ i j, 0 ≤ x i j)
    (fits : ∀ i j, x i j ≤ total i C) :
    Dialogue.Checked v (fun out => (∀ i j, RealInvoice v i r C (x i j) (out i j)) ∧
      (∀ i j l, x i j ≤ x i l → (out i j).point ≤ (out i l).point) ∧
      (∀ i j l, x i j ≤ x i l → (out i j).price ≤ (out i l).price)) (n*(m*2)) (invoiceTable r C x) := by
  let inv := fun i => Dialogue.gather m (invoice i r C ∘ x i)
  have checked := Dialogue.gather_checked v n (m*2) inv (fun i out => ∀ j, RealInvoice v i r C (x i j) (out j))
    (fun i => Dialogue.gather_checked v m 2 _ _ (fun j => invoice_checked v i r C ledger _ (nonneg i j) (fits i j)))
  apply checked.bind (n:=0)
  intro raw real
  let tab := fun i j => raw i (canonical (x i) j)
  have exactVal (i j) : RealInvoice v i r C (x i j) (tab i j) := by
    have info := real i (canonical (x i) j)
    rwa [canonical_target (x i) j] at info
  have ord (i j l) (le : x i j ≤ x i l) : (tab i j).point ≤ (tab i l).point := by
    rcases le.eq_or_lt with e | strict
    · simp [tab,canonical_eq (x i) e]
    · by_contra! wrong
      have comp := prefix_mono (v i) C wrong.le
      linarith [(exactVal i j).2.1,(exactVal i l).2.1]
  apply Dialogue.Checked.ret
  refine ⟨exactVal,ord,?_⟩
  intro i j l h
  have le := prefix_mono (v r) C (ord i j l h)
  rwa [(exactVal i j).2.2,(exactVal i l).2.2] at le

/-- Transfer at the boundary immediately before index t: the mean price for
all labels already passed, and their own prices for all labels remaining.
Thus t=0 and t=n have equal flows, closing the cycle. -/
def avg (p : Fin n → ℝ) : ℝ := (∑ j, p j)/n

def flow (p : Fin n → ℝ) (t : ℕ) : ℝ := ∑ j, if j.val<t then avg p else p j

theorem flow_closed (p : Fin n → ℝ) (hn : 0<n) : flow p n=flow p 0 := by
  have nz : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  simp only [flow,Nat.not_lt_zero,if_false]
  simp [avg]; field_simp

theorem flow_step (p : Fin n → ℝ) (j : Fin n) : flow p j.val - flow p (j.val+1) = p j-avg p := by
  classical
  unfold flow; rw [← Finset.sum_sub_distrib]
  have single (i : Fin n) : (if i.val<j.val then avg p else p i) - (if i.val<j.val+1 then avg p else p i) =
      (if i=j then p j-avg p else 0) := by
    by_cases eq : i=j
    · subst i; simp
    · have ne : i.val ≠ j.val := fun e => eq (Fin.ext e)
      by_cases lt : i.val<j.val
      · simp [eq,lt,show i.val<j.val+1 by omega]
      · simp [eq,lt,show ¬i.val<j.val+1 by omega]
  simp_rw [single]; simp

theorem flow_bounds (p : Fin n → ℝ) (hn : 0<n) {cap : ℝ} (p0 : ∀ j, 0 ≤ p j)
    (pmax : ∀ j, p j ≤ cap) (t : ℕ) : 0 ≤ flow p t ∧ flow p t ≤ n*cap := by
  have pos : (0:ℝ)<n := by exact_mod_cast hn
  have avg0 : 0 ≤ avg p := div_nonneg (Finset.sum_nonneg (fun j _ => p0 j)) pos.le
  have avgb : avg p ≤ cap := by
    apply (div_le_iff₀ pos).mpr
    have le := Finset.sum_le_sum (s:=Finset.univ) (fun j _ => pmax j)
    simpa [mul_comm] using le
  constructor
  · exact Finset.sum_nonneg (fun i _ => by split_ifs; exacts [avg0,p0 i])
  · calc
      _ ≤ ∑ _j : Fin n, cap := Finset.sum_le_sum (fun j _ => by split_ifs; exacts [avgb,pmax j])
      _ = _ := by simp

/-- Physical implementation. Outgoing prefixes and parent remainders stay
in the ledger; their reference reads exactly implement the cyclic prices. -/
def cyclic (r : Fin n) (C : Fin n → List (Cell n)) (p : Fin n → ℝ) :=
  Dialogue.gather n (fun j => split r (flow p (j.val+1)) (C j))

theorem cyclic_checked (v : Fin n → Valuation) (r : Fin n) (C : Fin n → List (Cell n)) (p : Fin n → ℝ)
    (hn : 0<n) (ledger : ∀ j, Sound v (C j)) {cap : ℝ} (p0 : ∀ j, 0 ≤ p j)
    (pmax : ∀ j, p j ≤ cap) (fits : ∀ j, n*cap ≤ total r (C j)) :
    Dialogue.Checked v (fun out => ∀ j, spec v r (flow p (j.val+1)) (C j) (out j))
      (n*(n+1)) (cyclic r C p) :=
  Dialogue.gather_checked v n (n+1) _ _ (fun j => split_checked v r _ _ (ledger j)
    (flow_bounds p hn p0 pmax _).1 ((flow_bounds p hn p0 pmax _).2.trans (fits j)))

open Cake.NearCubic.Matching

/-- Data needed after pricing a menu. Both price support and the choice of
matching only use the queried numerical table `cost`. -/
structure Priced {n : ℕ} (G : Fin n → Fin n → Prop) (cost : Fin n → Fin n → ℝ)
    (marked : Fin n → Fin n → Prop) (cap slackFloor : ℝ) where
  assignment : Equiv.Perm (Fin n)
  price : Fin n → ℝ
  optimal : Optimal G (fun i j => -cost i j) assignment
  nonnegative : ∀ j, 0 ≤ price j
  priceCap : ∀ j, price j ≤ cap
  support : Supports G (fun i j => -cost i j) assignment price
  margins : ∀ i j, G i j → marked i j → slackFloor ≤ slack (fun i j => -cost i j) assignment price i j

/-- Every assigned edge is individually cheap in any minimum-cost complete
matching. All debit costs are nonnegative. -/
theorem assigned_cost (G : Fin n → Fin n → Prop) (cost : Fin n → Fin n → ℝ)
    (M B : Equiv.Perm (Fin n)) {bound : ℝ} (c0 : ∀ i j, G i j → 0 ≤ cost i j)
    (opt : Optimal G (fun i j => -cost i j) M) (okB : Feasible G B)
    (cheap : ∀ i, cost i (B i) ≤ bound) (i : Fin n) : cost i (M i) ≤ n*bound := by
  have opt' := opt.2 B okB
  simp only [welfare,Finset.sum_neg_distrib,neg_le_neg_iff] at opt'
  have sum := Finset.sum_le_sum (s:=Finset.univ) (fun j _ => cheap j)
  exact ((Finset.single_le_sum (fun j _ => c0 j _ (opt.1 j)) (Finset.mem_univ i)).trans opt').trans (by simpa using sum)

/-- The clipping cap can only occur on an unassigned alternative. -/
theorem assigned_unclipped {G : Fin n → Fin n → Prop} {cost : Fin n → Fin n → ℝ}
    (M B : Equiv.Perm (Fin n)) {bound cap err : ℝ} (c0 : ∀ i j, G i j → 0 ≤ cost i j)
    (opt : Optimal G (fun i j => -cost i j) M) (okB : Feasible G B)
    (cheap : ∀ i, cost i (B i) ≤ bound) (d : Fin n → Fin n → ℝ)
    (priced : ∀ i j, G i j → min cap (d i j)-err ≤ cost i j) (room : n*bound < cap-err) :
    ∀ i, min cap (d i (M i))=d i (M i) := by
  intro i; apply min_eq_right
  by_contra! far
  have bad := priced i (M i) (opt.1 i)
  rw [min_eq_left far.le] at bad
  linarith [assigned_cost G cost M B c0 opt okB cheap i]

/-- Ordinary trial, without previously promised marked margins. -/
theorem plain_price_exists [NeZero n] (G : Fin n → Fin n → Prop) (cost : Fin n → Fin n → ℝ)
    (B : Equiv.Perm (Fin n)) {bound : ℝ} (b0 : 0 ≤ bound)
    (c0 : ∀ i j, G i j → 0 ≤ cost i j) (feas : Feasible G B) (cheap : ∀ i, cost i (B i) ≤ bound) :
    Nonempty (Priced G cost (fun _ _ => False) (n^2*bound) 0) := by
  obtain ⟨M,best⟩ := optimal_exists G (fun i j => -cost i j) feas
  have near : NearFavorite G (fun i j => -cost i j) B bound := by intro i j ij; linarith [cheap i,c0 i j ij]
  obtain ⟨p,pos,sup,pricecap,_⟩ := supporting_matching G (fun i j => -cost i j) M B best feas b0 near
  exact ⟨M,p,best,pos,by simpa using pricecap,sup,by simp⟩

/-- A fine trial can protect every strongly forced numerical edge at once.
The conservative individual price cap comes from the whole bill; it still
fits the actual parents by the next bound. -/
theorem marked_price_exists [NeZero n] (G : Fin n → Fin n → Prop) (cost : Fin n → Fin n → ℝ)
    (B M : Equiv.Perm (Fin n)) (marks : Fin n → Fin n → Prop) {bound u : ℝ}
    (b0 : 0 ≤ bound) (up : 0 < u) (c0 : ∀ i j, G i j → 0 ≤ cost i j) (feas : Feasible G B)
    (opt : Optimal G (fun i j => -cost i j) M) (cheap : ∀ i, cost i (B i) ≤ bound)
    (forced : ∀ i j, G i j → marks i j → LossAtLeast G (fun i j => -cost i j) M u i j) :
    Nonempty (Priced G cost marks (n^3*(bound+u/n)) (u/n)) := by
  have near : NearFavorite G (fun i j => -cost i j) B bound := by intro i j ij; linarith [cheap i,c0 i j ij]
  obtain ⟨p,p0,sup,cap,sl⟩ := simultaneous_credits G (fun i j => -cost i j) M B opt feas b0 up near
  refine ⟨M,p,opt,p0,?_,sup,?_⟩
  · intro i; exact (Finset.single_le_sum (fun j _ => p0 j) (Finset.mem_univ i)).trans (by simpa using cap)
  · intro i j ij mark; simpa using sl i j ij (forced i j ij mark)

/-- These choices are valuation-independent. Malformed inputs return `none`
and run no queries. Every valid candidate is defined entirely by a finite
queried menu and graph, and therefore so is this deterministic choice. -/
def priceSelection (G : Fin n → Fin n → Prop) (cost : Fin n → Fin n → ℝ)
    (marked : Fin n → Fin n → Prop) (cap slackFloor : ℝ) : Option (Equiv.Perm (Fin n) × (Fin n → ℝ)) := by
  classical
  exact if h : Nonempty (Priced G cost marked cap slackFloor) then
    let x := Classical.choice h
    some (x.assignment,x.price)
  else none

theorem selected {G : Fin n → Fin n → Prop} {cost : Fin n → Fin n → ℝ}
    {marked : Fin n → Fin n → Prop} {cap floor : ℝ} (valid : Nonempty (Priced G cost marked cap floor)) :
    ∃ s : Priced G cost marked cap floor, priceSelection G cost marked cap floor=some (s.assignment,s.price) := by
  exact ⟨Classical.choice valid,by simp [priceSelection,valid]⟩

/-- Cash bound for the clipped, bumped trial; replacing the maximum price
by the full support bill still leaves the outgoing transfers below F/2. -/
theorem cyclic_room {k N F H q : ℝ} (k2 : 2 ≤ k) (hn : N=1000*k)
    (F0 : 0<F) (H0 : 0≤H) (HF : H≤F) (_q0 : 0≤q) (q1 : q≤1) :
    k* (k^3*(3*F/N^8+(q*H/N^14)/k)) < F/2 ∧ k*(3*F/N^8) < F/N^3-F/N^11 := by
  have n1 : 1 ≤ N := by linarith
  have n0 : 0 < N := by linarith
  have k0 : 0 < k := by linarith
  have kh : k ≤ N := by linarith
  have qh : q*H ≤ F := (mul_le_of_le_one_left H0 q1).trans HF
  have qh' : (q*H/N^14)/k ≤ F/N^8 := calc
    _ ≤ (F/N^14)/k := by gcongr
    _ ≤ F/N^14 := by apply (div_le_iff₀ k0).mpr; nlinarith [mul_le_mul_of_nonneg_left (show 1 ≤ k by linarith) (show 0 ≤ F/N^14 by positivity)]
    _ ≤ _ := div_le_div_of_nonneg_left F0.le (by positivity) (pow_le_pow_right₀ n1 (by decide))
  have cap : 8*k^4 < N^8 := calc
    _ < N^2*N^4 := by apply mul_lt_mul_of_lt_of_le_of_pos_of_nonneg (by nlinarith [sq_nonneg (N-1000)]) (by gcongr) (by positivity) (by positivity)
    _ = N^6 := by ring
    _ ≤ _ := pow_le_pow_right₀ n1 (by decide)
  have L : k*(k^3*(4*F/N^8)) < F/2 := by field_simp; nlinarith only [cap]
  constructor
  · apply lt_of_le_of_lt _ L
    gcongr; rw [show 4*F/N^8 = 3*F/N^8+F/N^8 by ring]; linarith
  · have gap : 6*k < N^5 := by have z := pow_le_pow_right₀ n1 (show 1 ≤ 5 by decide); simp at z; linarith
    have step : k*(3*F/N^8) < (F/N^3)/2 := by field_simp; nlinarith only [gap]
    have diff : F/N^11 ≤ (F/N^3)/2 := by
      field_simp; have z := pow_le_pow_right₀ n1 (show 1 ≤ 8 by decide); simp at z; linarith
    linarith

private def previous (j : Fin n) : Fin n :=
  ⟨if j.val=0 then n-1 else j.val-1,by split_ifs <;> have := j.isLt <;> omega⟩

private def following (j : Fin n) : Fin n :=
  ⟨if j.val+1=n then 0 else j.val+1,by split_ifs <;> have := j.isLt <;> omega⟩

def predecessor (n : ℕ) : Equiv.Perm (Fin n) where
  toFun := previous
  invFun := following
  left_inv j := by apply Fin.ext; dsimp [following,previous]; split_ifs <;> have := j.isLt <;> omega
  right_inv j := by
    apply Fin.ext
    by_cases h : j.val+1=n
    · simp [following,previous,h]; omega
    · simp [following,previous,h]

theorem previous_flow (p : Fin n → ℝ) (j : Fin n) : flow p ((predecessor n j).val+1)=flow p j.val := by
  change flow p ((if j.val=0 then n-1 else j.val-1)+1)=flow p j.val
  have jn := j.isLt
  split_ifs with j0
  · rw [j0,show n-1+1=n by omega]; exact flow_closed p (by omega)
  · congr 1; omega

abbrev CutTable (n : ℕ) := Fin n → List (Cell n) × List (Cell n)

/-- Nonprivate parts stay on their own label. Label j gets its own cropped
payment parent and the incoming prefix from its predecessor. -/
def paidParents (out : CutTable n) (j : Fin n) : List (Cell n) := (out j).2 ++ (out (predecessor n j)).1

def actualTable (fixed : Fin n → Fin n → ℝ) (out : CutTable n) (i j : Fin n) : ℝ :=
  fixed i j + total i (out (predecessor n j)).1 - total i (out j).1

theorem paid_layout (v : Fin n → Valuation) (r : Fin n) (C : Fin n → List (Cell n))
    (p : Fin n → ℝ) (out : CutTable n) (fixed : Fin n → Fin n → ℝ)
    (cut : ∀ j, spec v r (flow p (j.val+1)) (C j) (out j)) :
    (∀ j, Sound v (paidParents out j)) ∧
    (∀ i j, actualTable fixed out i j = fixed i j-total i (C j)+total i (paidParents out j)) ∧
    (∀ j, actualTable fixed out r j = fixed r j+(p j-avg p)) ∧
    ∀ i, (∑ j, total i (paidParents out j))=∑ j, total i (C j) := by
  have outR (j : Fin n) := (cut j).2.2.2.1
  have incoming (j : Fin n) : total r (out (predecessor n j)).1=flow p j.val :=
    (outR _).trans (previous_flow _ _)
  have sums (i j : Fin n) : total i (paidParents out j)=total i (out j).2 + total i (out (predecessor n j)).1 := by simp [paidParents,total]
  refine ⟨?_,?_,?_,?_⟩
  · intro j z hz i
    exact (List.mem_append.mp hz).elim (fun h => (cut j).2.1 z h i) (fun h => (cut _).1 z h i)
  · intro i j; rw [sums]; dsimp only [actualTable]; linarith [(cut j).2.2.2.2 i]
  · intro j; rw [actualTable,incoming,outR]; linarith [flow_step p j]
  · intro i; simp_rw [sums]; rw [Finset.sum_add_distrib,Equiv.sum_comp (predecessor n) (fun j => total i (out j).1)]
    have eq := Finset.sum_congr (s₁:=Finset.univ) (s₂:=Finset.univ) rfl (fun j _ => (cut j).2.2.2.2 i)
    rw [Finset.sum_add_distrib] at eq; linarith

/-- Choose numerical prices and execute a trial. All free operations depend
only on the recorded data and feasible graph. The output retains the cuts
so that the arrangement can be replayed or a different trial kept. -/
def runPriced (G : Fin n → Fin n → Prop) (cost : Fin n → Fin n → ℝ)
    (marks : Fin n → Fin n → Prop) (cap floor : ℝ) (r : Fin n) (C : Fin n → List (Cell n)) :
    Dialogue (Fin n) (Option (Equiv.Perm (Fin n) × (Fin n → ℝ) × CutTable n)) :=
  match priceSelection G cost marks cap floor with
  | none => .ret none
  | some (M,p) => (cyclic r C p).bind (fun cuts => .ret (some (M,p,cuts)))

theorem runPriced_checked (G : Fin n → Fin n → Prop) (cost : Fin n → Fin n → ℝ)
    (marks : Fin n → Fin n → Prop) (cap floor : ℝ) (r : Fin n) (C : Fin n → List (Cell n))
    (v : Fin n → Valuation) (ledger : ∀ j, Sound v (C j)) (fits : ∀ j, n*cap ≤ total r (C j))
    (valid : Nonempty (Priced G cost marks cap floor)) :
    Dialogue.Checked v (fun x => ∃ s : Priced G cost marks cap floor, ∃ cuts : CutTable n,
      x=some (s.assignment,s.price,cuts) ∧ ∀ j, spec v r (flow s.price (j.val+1)) (C j) (cuts j))
      (n*(n+1)) (runPriced G cost marks cap floor r C) := by
  obtain ⟨s,chosen⟩ := selected valid
  rw [runPriced,chosen]
  apply (cyclic_checked v r C s.price (by have := r.isLt; omega) ledger s.nonnegative s.priceCap fits).bind (n:=0)
  intro cuts good; exact .ret ⟨s,cuts,rfl,good⟩

open Cake.NearCubic.Pricing

structure Menu (n m : ℕ) where
  /-- An index into the requesting row's template requests. -/
  offset : Fin n → Fin n → Fin m
  /-- One index for each physical parent cost or provisional withdrawal. -/
  debits : Fin n → Fin n → List (Fin m)

def Menu.cost (M : Menu n m) (tab : Fin n → Fin m → Invoice) (i j : Fin n) :=
  (tab i (M.offset i j)).price + listMass (fun z => (tab i z).price) (M.debits i j)

private theorem mass_le (f : Fin m → ℝ) (L : List (Fin m)) (cap : ℝ) (hf : ∀ x ∈ L, f x ≤ cap) :
    listMass f L ≤ L.length * cap := by
  induction L with
  | nil => simp [listMass]
  | cons z zs ih =>
    have first := hf z (by simp)
    have rest := ih (fun j hj => hf j (List.mem_cons_of_mem _ hj))
    simp only [listMass,List.length_cons,Nat.cast_succ]; linarith

private theorem mass_nonneg (f : Fin m → ℝ) (L : List (Fin m)) (hf : ∀ x, 0 ≤ f x) :
    0 ≤ listMass f L := by induction L with | nil => rfl | cons a as ih => exact add_nonneg (hf _) ih

/-- No measured invoice disagreement implies a cheap original matching for
any of the balanced placements. This yields the printed budget directly. -/
theorem cheap_menu (M : Menu n m) (tab : Fin n → Fin m → Invoice) (x : Fin n → Fin m → ℝ)
    (B : Equiv.Perm (Fin n)) {N F : ℝ} (np : 2 ≤ N) (F0 : 0<F)
    (count : ∀ i j, ((M.debits i j).length:ℝ) ≤ N) (old : ∀ i, x i (M.offset i (B i)) ≤ F/N^8)
    (small : ∀ i j, ∀ z ∈ M.debits i j, x i z ≤ F/N^10)
    (agree : ∀ i z, |(tab i z).price-x i z| ≤ F/N^11) : ∀ i, M.cost tab i (B i) ≤ 3*F/N^8 := by
  intro i
  have np' : 0<N := by linarith
  have err : F/N^11 ≤ F/N^10 := div_le_div_of_nonneg_left F0.le (by positivity) (pow_le_pow_right₀ (by linarith : 1 ≤ N) (by decide))
  have single (z : Fin m) : (tab i z).price ≤ x i z+F/N^11 := by linarith [(abs_le.mp (agree i z)).2]
  have bill := mass_le (fun z => (tab i z).price) (M.debits i (B i)) (2*F/N^10) (by
    intro z hz
    have de := small i (B i) z hz
    rw [show 2*F/N^10=F/N^10+F/N^10 by ring]; linarith [single z])
  have raw := bill.trans (mul_le_mul_of_nonneg_right (count i (B i)) (show 0 ≤ 2*F/N^10 by positivity))
  have debitcap : N*(2*F/N^10) ≤ F/N^8 := by field_simp; linarith
  have toll : F/N^11 ≤ F/N^8 := div_le_div_of_nonneg_left F0.le (by positivity) (pow_le_pow_right₀ (by linarith : 1 ≤ N) (by decide))
  dsimp [Menu.cost]; rw [show 3*F/N^8=F/N^8+F/N^8+F/N^8 by ring]; linarith [raw.trans debitcap,old i,single (M.offset i (B i))]

/-- Record one of the discrepant template prefix outcomes. Its geometry is
already in the table, requiring no repeated queries on this branch. -/
def badInvoice (tab : Fin n → Fin m → Invoice) (x : Fin n → Fin m → ℝ) (tol : ℝ) : Option (Fin n × Fin m) := by
  classical
  exact if h : ∃ z : Fin n × Fin m, tol < |(tab z.1 z.2).price-x z.1 z.2| then some (Classical.choose h) else none

private theorem badInvoice_spec (tab : Fin n → Fin m → Invoice) (x : Fin n → Fin m → ℝ) (tol : ℝ) :
    match badInvoice tab x tol with
    | some z => tol < |(tab z.1 z.2).price-x z.1 z.2|
    | none => ∀ i z, |(tab i z).price-x i z| ≤ tol := by
  classical
  by_cases pos : ∃ z : Fin n × Fin m, tol < |(tab z.1 z.2).price-x z.1 z.2|
  · simpa [badInvoice,pos] using Classical.choose_spec pos
  · simp only [badInvoice,dif_neg pos]; exact fun i j => le_of_not_gt (fun h => pos ⟨(i,j),h⟩)

inductive Report (n m : ℕ) where
  | difference (i : Fin n) (request : Fin m) (position : ℝ)
  | paid (menu : Menu n m) (invoices : Fin n → Fin m → Invoice) (M : Equiv.Perm (Fin n)) (price : Fin n → ℝ) (cuts : CutTable n)
  | malformed

/-- A whole ordinary payment trial, from raw debit and offset requests to
its actual cut ledger. The permitted balanced parking can be chosen from
the numerical invoices (the `layout` argument). -/
def payTrial (G : Fin n → Fin n → Prop) (_B : Equiv.Perm (Fin n)) (r : Fin n)
    (template : List (Cell n)) (C : Fin n → List (Cell n)) (x : Fin n → Fin m → ℝ)
    (layout : (Fin n → Fin m → Invoice) → Menu n m) (N F : ℝ) : Dialogue (Fin n) (Report n m) :=
  (invoiceTable r template x).bind fun tab =>
    match badInvoice tab x (F/N^11) with
    | some (i,z) => .ret (.difference i z (tab i z).point)
    | none =>
      let menu := layout tab
      let k : ℝ := n
      (runPriced G (menu.cost tab) (fun _ _ => False) (k^2*(3*F/N^8)) 0 r C).bind fun out =>
        match out with
        | some (M,p,cuts) => .ret (.paid menu tab M p cuts)
        | none => .ret .malformed

/-- Ordinary trial's observable outcomes and complete cost. The matching B
is used to certify the output, whereas the strategy itself chooses the
optimum solely from the queried menu. -/
theorem payTrial_checked [NeZero n] (v : Fin n → Valuation) (G : Fin n → Fin n → Prop)
    (B : Equiv.Perm (Fin n)) (r : Fin n) (template : List (Cell n))
    (C : Fin n → List (Cell n)) (x : Fin n → Fin m → ℝ)
    (layout : (Fin n → Fin m → Invoice) → Menu n m) (N F : ℝ) (np : 2 ≤ N) (F0 : 0<F)
    (sound : Sound v template) (ledger : ∀ j, Sound v (C j)) (x0 : ∀ i j, 0 ≤ x i j)
    (xfits : ∀ i j, x i j ≤ total i template) (fits : ∀ j, n*(n^2*(3*F/N^8)) ≤ total r (C j))
    (feas : Feasible G B)
    (count : ∀ tab i j, (((layout tab).debits i j).length:ℝ) ≤ N)
    (old : ∀ tab i, x i ((layout tab).offset i (B i)) ≤ F/N^8)
    (small : ∀ tab i j, ∀ z ∈ (layout tab).debits i j, x i z ≤ F/N^10) :
    Dialogue.Checked v (fun result => match result with
      | .difference i z pos => x i z=chartPrefix (v i) template pos ∧ F/N^11 < |chartPrefix (v r) template pos-chartPrefix (v i) template pos|
      | .paid M tab O p out => M=layout tab ∧ (∀ i j, RealInvoice v i r template (x i j) (tab i j)) ∧
        Optimal G (fun i j => -M.cost tab i j) O ∧ (∀ j, 0 ≤ p j) ∧ Supports G (fun i j => -M.cost tab i j) O p ∧
        ∀ j, spec v r (flow p (j.val+1)) (C j) (out j)
      | .malformed => False) (n*(m*2)+n*(n+1)) (payTrial G B r template C x layout N F) := by
  apply (invoiceTable_checked v r template sound x x0 xfits).bind
  intro tab complete
  have exactI := complete.1
  have bad := badInvoice_spec tab x (F/N^11)
  cases eq : badInvoice tab x (F/N^11) with
  | some z =>
    obtain ⟨i,j⟩ := z
    rw [eq] at bad
    apply Dialogue.Checked.ret
    exact ⟨(exactI i j).2.1.symm,by simpa [(exactI i j).2.1,(exactI i j).2.2] using bad⟩
  | none =>
    rw [eq] at bad
    let M := layout tab
    have nonneg (i j : Fin n) : 0 ≤ M.cost tab i j := by
      have prices (a : Fin m) : 0 ≤ (tab i a).price := (exactI i a).2.2 ▸ prefix_nonneg (v r) template (tab i a).point
      exact add_nonneg (prices _) (mass_nonneg _ _ prices)
    have cheap := cheap_menu M tab x B np F0 (count tab) (old tab) (small tab) bad
    have ready := plain_price_exists G (M.cost tab) B (show 0 ≤ 3*F/N^8 by positivity) (fun i j _ => nonneg i j) feas cheap
    apply (runPriced_checked G (M.cost tab) (fun _ _ => False) _ 0 r C v ledger fits ready).bind (n:=0)
    rintro _ ⟨s,cuts,rfl,checked⟩
    exact .ret ⟨rfl,exactI,s.optimal,s.nonnegative,s.support,checked⟩

end
end Cake.NearCubic.Trial
