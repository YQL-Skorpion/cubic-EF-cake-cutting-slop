import Cake.NearCubic.Trial
import Cake.NearCubic.Witness

/-! Convert the *recorded physical cuts* of a trial, without querying a fresh
position on a plateau, into the two lists required by the witness search. -/
namespace Cake.NearCubic.Invoices
open Cake.NearCubic.Physical Cake.NearCubic.Pricing Cake.NearCubic.Trial Cake.NearCubic.Witness
noncomputable section
variable {n m : ℕ}

private def geometryPrefix (v : Valuation) : Chart → ℝ → ℝ
  | [], _ => 0
  | c::cs,x => if x<2 then v.mass c.left (boundedPoint c x) else c.value v+geometryPrefix v cs (x-2)

private theorem geometry (v : Valuation) (C : List (Cell n)) (x : ℝ) :
    geometryPrefix v (C.map Cell.interval) x=chartPrefix v C x := by
  induction C generalizing x with
  | nil => rfl
  | cons c cs ih => simp [geometryPrefix,chartPrefix,ih]

/-- Last observed cake coordinate of a prefix, encoded in the same chart
order as `mark`. In a plateau this remembers the original cut. -/
def endpoint : Chart → ℝ
  | [] => 0
  | [c] => c.right.val
  | _::d::ds => 2+endpoint (d::ds)

private theorem endpoint_nonneg (C : Chart) : 0 ≤ endpoint C := by
  induction C with
  | nil => rfl
  | cons c cs ih => cases cs with | nil => exact c.right.property.1 | cons d ds => change 0 ≤ 2+endpoint (d::ds); linarith

private theorem atRight (c : Component) (y : ℝ) (lo : c.left.val ≤ y) (hi : y ≤ c.right.val) :
    (boundedPoint c y).val=y := by simp [boundedPoint,min_eq_left hi,max_eq_right lo]

private theorem geometry_zero (v : Valuation) (C : Chart) : geometryPrefix v C 0=0 := by
  cases C with
  | nil => rfl
  | cons c cs => simp [geometryPrefix,boundedPoint,max_eq_left c.left.property.1,min_eq_left c.right.property.1,Valuation.mass]

private theorem recover_geometry (v : Valuation) {C L R : Chart} (split : Split C L R) :
    geometryPrefix v C (endpoint L)=Chart.value v L := by
  induction split with
  | start C => exact geometry_zero v C
  | head c h ih =>
    rename_i C L R
    cases L with
    | nil =>
      have within := c.right.property.2
      simp only [endpoint,geometryPrefix,if_pos (show c.right.val<2 by linarith)]
      rw [show boundedPoint c c.right.val=c.right by apply Subtype.ext; exact atRight _ _ c.order le_rfl]
      simp [Chart.value,Component.value]
    | cons z zs =>
      have ne : ¬ 2+endpoint (z::zs)<2 := by linarith [endpoint_nonneg (z::zs)]
      change (if 2+endpoint (z::zs)<2 then _ else c.value v+geometryPrefix v C ((2+endpoint (z::zs))-2)) = _
      rw [if_neg ne,show (2+endpoint (z::zs))-2=endpoint (z::zs) by ring,ih]
      simp [Chart.value]
  | inside c y yl yr C =>
    simp only [endpoint,geometryPrefix,if_pos (show y.val<2 by linarith [y.property.2])]
    rw [show boundedPoint c y.val=y by apply Subtype.ext; exact atRight _ _ yl yr]
    simp [Chart.value,Component.value]

private theorem sound_total (v : Fin n → Valuation) (i : Fin n) (C : List (Cell n)) (sound : Sound v C) :
    total i C=Chart.value (v i) (C.map Cell.interval) := by
  induction C with
  | nil => rfl
  | cons c cs ih =>
    have tail := ih (fun x hx => sound x (List.mem_cons_of_mem _ hx))
    change c.mass i +total i cs=c.interval.value (v i)+Chart.value (v i) (cs.map Cell.interval)
    rw [sound _ (by simp),tail]

/-- Query-free recovery of the precise prefix from any legal cut reply. -/
theorem recorded_prefix (v : Fin n → Valuation) (i : Fin n) {C L R : List (Cell n)}
    (h : Split (C.map Cell.interval) (L.map Cell.interval) (R.map Cell.interval)) (ls : Sound v L) :
    chartPrefix (v i) C (endpoint (L.map Cell.interval))=total i L := by
  rw [←geometry,recover_geometry _ h,sound_total _ _ _ ls]

/-- A trial has one reference template and one payment parent per label. -/
abbrev PrivateParent (n : ℕ) := Option (Fin n)

def charts (template : List (Cell n)) (parents : Fin n → List (Cell n)) : PrivateParent n → List (Cell n)
  | none => template
  | some j => parents j

def debit (i : Fin n) (request : Fin m) (x : Fin n → Fin m → ℝ) (tab : Fin n → Fin m → Invoice) : Piece (PrivateParent n) :=
  ⟨none,origin,⟨(tab i request).point,(tab i request).price,x i request⟩⟩

def transfer (r i j : Fin n) (cuts : CutTable n) : Piece (PrivateParent n) :=
  let L := (cuts j).1
  ⟨some j,origin,⟨endpoint (L.map Cell.interval),total r L,total i L⟩⟩

/-- The lists are multisets of occurrences: repeated uses of one template
mark are intentional, and only one extracted witness is moved physically. -/
def charges (M : Menu n m) (i j : Fin n) (x : Fin n → Fin m → ℝ) (tab : Fin n → Fin m → Invoice) : List (Piece (PrivateParent n)) :=
  (M.offset i j::M.debits i j).map (fun z => debit i z x tab)

def leftList (M : Menu n m) (r i own alt : Fin n) (x : Fin n → Fin m → ℝ)
    (tab : Fin n → Fin m → Invoice) (cuts : CutTable n) :=
  transfer r i (predecessor n own) cuts :: transfer r i alt cuts :: charges M i alt x tab

def rightList (M : Menu n m) (r i own alt : Fin n) (x : Fin n → Fin m → ℝ)
    (tab : Fin n → Fin m → Invoice) (cuts : CutTable n) :=
  transfer r i (predecessor n alt) cuts :: transfer r i own cuts :: charges M i own x tab

private theorem mass_map {A B : Type} (f : B → ℝ) (g : A → B) (l : List A) : listMass f (l.map g)=listMass (f ∘ g) l := by
  induction l with | nil => rfl | cons a as ih => simp [listMass,ih,Function.comp_def]

private theorem coupon_mass (M : Menu n m) (i j : Fin n) (x : Fin n → Fin m → ℝ) (tab : Fin n → Fin m → Invoice) :
    listMass ref (charges M i j x tab)=M.cost tab i j ∧
    listMass val (charges M i j x tab)= x i (M.offset i j)+listMass (x i) (M.debits i j) := by
  simp only [charges,List.map_cons,listMass,Menu.cost,mass_map,Function.comp_def,ref,val,debit,origin,sub_zero]
  constructor <;> trivial

theorem genuine_lists (v : Fin n → Valuation) (r i owned alt : Fin n) (template : List (Cell n))
    (parents : Fin n → List (Cell n)) (M : Menu n m) (x : Fin n → Fin m → ℝ) (tab : Fin n → Fin m → Invoice)
    (p : Fin n → ℝ) (cuts : CutTable n)
    (inv : ∀ j, RealInvoice v i r template (x i j) (tab i j))
    (cut : ∀ j, spec v r (flow p (j.val+1)) (parents j) (cuts j)) :
    (∀ s ∈ leftList M r i owned alt x tab cuts, Good v r i (charts template parents) s) ∧
    (∀ s ∈ rightList M r i owned alt x tab cuts, Good v r i (charts template parents) s) := by
  have originOK (P : PrivateParent n) : origin.correct v r i (charts template parents P) := ⟨(prefix_zero ..).symm,(prefix_zero ..).symm⟩
  have dgood (j : Fin m) : Good v r i (charts template parents) (debit i j x tab) :=
    ⟨(inv j).1,originOK _,(inv j).2.2.symm,(inv j).2.1.symm⟩
  have tr (j : Fin n) : Good v r i (charts template parents) (transfer r i j cuts) := by
    have sl := (cut j).2.2.1
    exact ⟨endpoint_nonneg _,originOK _,(recorded_prefix v r sl (cut j).1).symm,(recorded_prefix v i sl (cut j).1).symm⟩
  have cg (j : Fin n) (s) (hs : s ∈ charges M i j x tab) : Good v r i (charts template parents) s := by
    obtain ⟨z,_,rfl⟩ := List.mem_map.mp hs; exact dgood z
  exact ⟨List.forall_mem_cons.mpr ⟨tr _,List.forall_mem_cons.mpr ⟨tr _,cg _⟩⟩,
    List.forall_mem_cons.mpr ⟨tr _,List.forall_mem_cons.mpr ⟨tr _,cg _⟩⟩⟩

/-- Exact accounting in (P1)--(P3). The reference lists give nominal price
slack; the buyer lists give the observed paid gap less the clipped excess. -/
theorem comparison (v : Fin n → Valuation) (r i own alt : Fin n) (parents : Fin n → List (Cell n))
    (M : Menu n m) (x : Fin n → Fin m → ℝ) (tab : Fin n → Fin m → Invoice)
    (p : Fin n → ℝ) (cuts : CutTable n) (fixed : Fin n → Fin n → ℝ)
    (trueOffset : Fin n → ℝ) {rowUnit : ℝ}
    (cut : ∀ j, spec v r (flow p (j.val+1)) (parents j) (cuts j))
    (raw : ∀ j, fixed i j=rowUnit-trueOffset j-listMass (x i) (M.debits i j))
    (unclip : x i (M.offset i own)=trueOffset own) :
    let L := leftList M r i own alt x tab cuts; let R := rightList M r i own alt x tab cuts
    listMass ref L-listMass ref R= (-M.cost tab i own + p own)-(-M.cost tab i alt+p alt) ∧
    listMass val L-listMass val R = actualTable fixed cuts i own-actualTable fixed cuts i alt - (trueOffset alt-x i (M.offset i alt)) := by
  have atRef (j : Fin n) : ref (transfer r i j cuts)=flow p (j.val+1) := by simpa [ref,transfer,origin] using (cut j).2.2.2.1
  have atVal (j : Fin n) : val (transfer r i j cuts)=total i (cuts j).1 := by simp [val,transfer,origin]
  simp only [leftList,rightList,listMass,atRef,atVal,previous_flow,(coupon_mass M i own x tab).1,
    (coupon_mass M i alt x tab).1,(coupon_mass M i own x tab).2,(coupon_mass M i alt x tab).2]
  constructor
  · linarith [flow_step p own,flow_step p alt]
  · dsimp [actualTable]; linarith [raw own,raw alt]

private theorem mass_append {T : Type} (f : T → ℝ) (xs ys : List T) :
    listMass f (xs++ys)=listMass f xs+listMass f ys := by
  induction xs with | nil => simp [listMass] | cons x xs ih => simp [listMass,ih,add_assoc]

/-- Localize the shortfall or failed fee on a specified comparison. This
starts with the trial's actual invoice/cut records and uses no fresh mark
at a previously cut plateau endpoint. `fees` is empty or contains the one
heavy fee interval from the final stage. -/
def localize (M : Menu n m) (r i own alt : Fin n) (x : Fin n → Fin m → ℝ)
    (tab : Fin n → Fin m → Invoice) (cuts : CutTable n) (template : List (Cell n))
    (parents : Fin n → List (Cell n)) (other : PrivateParent n → PrivateParent n)
    (fees : List (Piece (PrivateParent n))) :=
  extract (charts template parents) r i other (leftList M r i own alt x tab cuts)
    (fees++rightList M r i own alt x tab cuts)

theorem localize_checked (v : Fin n → Valuation) (M : Menu n m) (r i own alt : Fin n)
    (x : Fin n → Fin m → ℝ) (tab : Fin n → Fin m → Invoice) (cuts : CutTable n) (p : Fin n → ℝ)
    (template : List (Cell n)) (parents : Fin n → List (Cell n)) (other : PrivateParent n → PrivateParent n)
    (fees : List (Piece (PrivateParent n))) (trueOffset : Fin n → ℝ) (fixed : Fin n → Fin n → ℝ)
    {cap N rowUnit excess : ℝ} (cap0 : 0 ≤ cap) (N4 : 4 ≤ N) (excessPos : 0<excess)
    (different : ∀ s, s≠other s) (ledger : ∀ s, Sound v (charts template parents s))
    (spare : ∀ s, cap ≤ total r (charts template parents (other s)))
    (inv : ∀ j, RealInvoice v i r template (x i j) (tab i j))
    (cut : ∀ j, spec v r (flow p (j.val+1)) (parents j) (cuts j))
    (raw : ∀ j, fixed i j=rowUnit-trueOffset j-listMass (x i) (M.debits i j))
    (unclip : x i (M.offset i own)=trueOffset own) (clip : x i (M.offset i alt) ≤ trueOffset alt)
    (great : excess ≤ listMass val fees-(actualTable fixed cuts i own-actualTable fixed cuts i alt))
    (fund : listMass ref fees ≤ (-M.cost tab i own+p own)-(-M.cost tab i alt+p alt))
    (amounts : ∀ j, (tab i j).price ≤ cap) (flows : ∀ j : Fin n, flow p (j.val+1) ≤ cap)
    (feesOK : ∀ f ∈ fees, Good v r i (charts template parents) f ∧ ref f ≤ cap)
    (oneFee : fees.length ≤ 1) (count : ∀ j, ((M.debits i j).length:ℝ) ≤ N) :
    let C := charts template parents
    let L := leftList M r i own alt x tab cuts; let R := fees++rightList M r i own alt x tab cuts
    Dialogue.Checked v (fun out => ∃ a b : Piece (PrivateParent n), out=some (a,b) ∧ Good v r i C a ∧ Good v r i C b ∧
        a.parent≠b.parent ∧ ref a=ref b ∧ excess/(8*N) ≤ |val a-val b|)
      (2*(L.length+R.length)+2) (localize M r i own alt x tab cuts template parents other fees) := by
  obtain ⟨gl,gr⟩ := genuine_lists v r i own alt template parents M x tab p cuts inv cut
  obtain ⟨num,actual⟩ := comparison v r i own alt parents M x tab p cuts fixed trueOffset cut raw unclip
  have dcap (j : Fin n) (s : Piece (PrivateParent n)) (hs : s ∈ charges M i j x tab) : ref s ≤ cap := by
    obtain ⟨z,_,rfl⟩ := List.mem_map.mp hs; simpa [debit,origin,ref] using amounts z
  have fcap (j : Fin n) : ref (transfer r i j cuts) ≤ cap := by
    simpa [transfer,origin,ref,(cut j).2.2.2.1] using flows j
  apply extract_checked v _ r i other different ledger cap0 (by linarith) excessPos _ _ gl
  · intro s hs; exact (List.mem_append.mp hs).elim (fun m => (feesOK s m).1) (gr s)
  · rw [mass_append]; linarith
  · simp only [leftList,rightList,charges,List.length_cons,List.length_append,List.length_map,Nat.cast_add,Nat.cast_succ]
    have nn : (fees.length:ℝ) ≤ 1 := by exact_mod_cast oneFee
    linarith [count alt,count own]
  · rw [mass_append]; linarith
  · exact List.forall_mem_cons.mpr ⟨fcap _,List.forall_mem_cons.mpr ⟨fcap _,dcap _⟩⟩
  · have within : ∀ s ∈ rightList M r i own alt x tab cuts, ref s ≤ cap :=
      List.forall_mem_cons.mpr ⟨fcap _,List.forall_mem_cons.mpr ⟨fcap _,dcap _⟩⟩
    intro s hs; exact (List.mem_append.mp hs).elim (fun mem => (feesOK s mem).2) (within s)
  · exact spare

end
end Cake.NearCubic.Invoices
