import Cake.NearCubic.LineChart
import Cake.NearCubic.Boundary
import Cake.NearCubic.ProofRules
import Cake.NearCubic.Pricing

/-! Construct the aligned private-interval witness of Lemma 9 as a
valuation-independent query dialogue, including zero-reference plateaus. -/
namespace Cake.NearCubic.Witness
open Cake.NearCubic.Physical Cake.NearCubic.Pricing
noncomputable section

variable {n : ℕ} {P : Type}

structure Point where
  position : ℝ
  reference : ℝ
  buyer : ℝ

structure Piece (P : Type) where
  parent : P
  left : Point
  right : Point

def ref (a : Piece P) : ℝ := a.right.reference-a.left.reference
def val (a : Piece P) : ℝ := a.right.buyer-a.left.buyer

def Point.correct (v : Fin n → Valuation) (r i : Fin n) (C : List (Cell n)) (x : Point) :=
  x.reference=chartPrefix (v r) C x.position ∧ x.buyer=chartPrefix (v i) C x.position

def Good (v : Fin n → Valuation) (r i : Fin n) (C : P → List (Cell n)) (a : Piece P) :=
  a.left.position ≤ a.right.position ∧ a.left.correct v r i (C a.parent) ∧ a.right.correct v r i (C a.parent)

def emptyAt (a : Piece P) : Piece P := ⟨a.parent,a.left,a.left⟩

private theorem good0 {v : Fin n → Valuation} {r i : Fin n} {C : P → List (Cell n)} {a : Piece P}
    (h : Good v r i C a) : 0 ≤ ref a ∧ 0 ≤ val a := by
  obtain ⟨order,l,s⟩ := h
  exact ⟨by rw [ref,l.1,s.1]; exact sub_nonneg.mpr (prefix_mono _ _ order),
    by rw [val,l.2,s.2]; exact sub_nonneg.mpr (prefix_mono _ _ order)⟩

theorem prefix_le_total (v : Fin n → Valuation) (i : Fin n) (C : List (Cell n))
    (ledger : Sound v C) (x : ℝ) : chartPrefix (v i) C x ≤ total i C := by
  induction C generalizing x with
  | nil => rfl
  | cons c cs ih =>
    have nextProof := ih (fun d hd => ledger d (List.mem_cons_of_mem _ hd))
    have old := ledger c (by simp) i
    have tail : 0 ≤ total i cs := by
      apply List.sum_nonneg
      intro a ha; obtain ⟨z,hz,rfl⟩ := List.mem_map.mp ha
      rw [ledger _ (List.mem_cons_of_mem c hz)]; exact (v i).mass_nonneg ..
    change chartPrefix (v i) (c::cs) x ≤ c.mass i + total i cs
    rw [chartPrefix]; split
    · have byleft : c.interval.left.val ≤ (boundedPoint c.interval x).val := le_max_left ..
      have byright : (boundedPoint c.interval x).val ≤ c.interval.right.val := max_le c.interval.order (min_le_right ..)
      have add := (v i).mass_add byleft byright
      change c.mass i=(v i).mass c.interval.left c.interval.right at old
      linarith [(v i).mass_nonneg (boundedPoint c.interval x) c.interval.right]
    · linarith [nextProof (x-2)]

def subcut (C : P → List (Cell n)) (r i : Fin n) (a : Piece P) (t : ℝ) :
    Dialogue (Fin n) (Piece P × Piece P) :=
  if t≤0 then .ret (emptyAt a,a) else if ref a≤t then .ret (a,⟨a.parent,a.right,a.right⟩) else
    (mark r (C a.parent) (a.left.reference+t)).bind fun x =>
      (readPrefix i (C a.parent) x).bind fun y =>
        let point := Point.mk x (a.left.reference+t) y
        .ret (⟨a.parent,a.left,point⟩,⟨a.parent,point,a.right⟩)

/-- Physical provenance is preserved on both subpieces, so a new witness is
a part of the same private parent as its source occurrence. -/
def CutSpec (v : Fin n → Valuation) (r i : Fin n) (C : P → List (Cell n)) (a : Piece P) (t : ℝ)
    (out : Piece P × Piece P) :=
  Good v r i C out.1 ∧ Good v r i C out.2 ∧ out.1.parent=a.parent ∧ out.2.parent=a.parent ∧
  ref out.1=t ∧ ref out.1+ref out.2=ref a ∧ val out.1+val out.2=val a

theorem subcut_checked (v : Fin n → Valuation) (C : P → List (Cell n)) (r i : Fin n) (a : Piece P)
    {t : ℝ} (ledger : ∀ s, Sound v (C s)) (good : Good v r i C a) (low : 0 ≤ t) (fits : t ≤ ref a) :
    Dialogue.Checked v (CutSpec v r i C a t) 2 (subcut C r i a t) := by
  by_cases z : t≤0
  · have eq := le_antisymm z low
    rw [subcut,if_pos z]; apply Dialogue.Checked.ret
    refine ⟨⟨le_rfl,good.2.1,good.2.1⟩,good,rfl,rfl,?_,?_,?_⟩ <;> simp [ref,val,emptyAt,eq]
  · by_cases full : ref a≤t
    · rw [subcut,if_neg z,if_pos full]; apply Dialogue.Checked.ret
      refine ⟨good,⟨le_rfl,good.2.2,good.2.2⟩,rfl,rfl,le_antisymm full fits,?_,?_⟩ <;> simp [ref,val]
    · rw [subcut,if_neg z,if_neg full]
      have left0 : 0 ≤ a.left.reference := good.2.1.1 ▸ prefix_nonneg ..
      have rightCap : a.right.reference ≤ total r (C a.parent) := good.2.2.1 ▸ prefix_le_total v r _ (ledger _) _
      have room : a.left.reference+t ≤ total r (C a.parent) := by dsimp [ref] at fits; linarith
      apply (mark_checked v r _ (ledger _) _ (by linarith) room).bind (n:=1)
      rintro p ⟨_,marked⟩
      have L : a.left.position ≤ p := by
        by_contra! h; have s := prefix_mono (v r) (C a.parent) h.le
        linarith [good.2.1.1]
      have R : p ≤ a.right.position := by
        by_contra! h; have s := prefix_mono (v r) (C a.parent) h.le; dsimp [ref] at full
        linarith [good.2.2.1]
      apply (readPrefix_checked v i _ (ledger _) p).bind (n:=0)
      rintro _ rfl; apply Dialogue.Checked.ret
      refine ⟨⟨L,good.2.1,marked.symm,rfl⟩,⟨R,⟨marked.symm,rfl⟩,good.2.2⟩,rfl,rfl,?_,?_,?_⟩ <;> dsimp [ref,val] <;> ring

/-- Each successful alignment removes at least one original occurrence.
Reference-free terms on the longer list are paired with an empty mate. -/
def align (C : P → List (Cell n)) (r i : Fin n) : ℕ → List (Piece P) → List (Piece P) →
    Dialogue (Fin n) (List (Piece P × Piece P))
  | 0, _, _ => .ret []
  | _+1, _, [] => .ret []
  | m+1, [], b::bs => (align C r i m [] bs).bind (fun ps => .ret ((emptyAt b,b)::ps))
  | m+1,a::as,b::bs =>
    if ref a ≤ ref b then (subcut C r i b (ref a)).bind (fun lr =>
      (align C r i m as (lr.2::bs)).bind fun ps => .ret ((a,lr.1)::ps))
    else (subcut C r i a (ref b)).bind (fun lr =>
      (align C r i m (lr.2::as) bs).bind fun ps => .ret ((lr.1,b)::ps))

def Aligned (v : Fin n → Valuation) (r i : Fin n) (C : P → List (Cell n))
    (L R : List (Piece P)) (m : ℕ) (cap : ℝ) (xs : List (Piece P × Piece P)) :=
  xs.length ≤ m ∧ (∀ pair ∈ xs, Good v r i C pair.1 ∧ Good v r i C pair.2 ∧ ref pair.1=ref pair.2 ∧ ref pair.1 ≤ cap) ∧
  listMass val R-listMass val L ≤ listMass (fun p : Piece P × Piece P => val p.2-val p.1) xs

private theorem listPos (f : Piece P → ℝ) (L : List (Piece P)) (h : ∀ x ∈ L, 0 ≤ f x) : 0 ≤ listMass f L := by
  induction L with
  | nil => rfl
  | cons a l ih => exact add_nonneg (h a (by simp)) (ih (fun x hx => h x (List.mem_cons_of_mem a hx)))

/-- The dialogue is linear in the number of invoice occurrences and never
needs to ask unrelated buyers to read an intermediate alignment. -/
theorem align_checked (v : Fin n → Valuation) (C : P → List (Cell n)) (r i : Fin n)
    (ledger : ∀ s, Sound v (C s)) {cap : ℝ} (hc : 0 ≤ cap) (m : ℕ) (L R : List (Piece P)) (size : L.length+R.length ≤ m)
    (gL : ∀ x ∈ L, Good v r i C x) (gR : ∀ x ∈ R, Good v r i C x)
    (room : listMass ref R ≤ listMass ref L)
    (lcap : ∀ x ∈ L, ref x ≤ cap) (rcap : ∀ x ∈ R, ref x ≤ cap) :
    Dialogue.Checked v (Aligned v r i C L R m cap) (2*m) (align C r i m L R) := by
  induction m generalizing L R with
  | zero =>
    have hl : L=[] := List.length_eq_zero_iff.mp (by omega)
    have hr : R=[] := List.length_eq_zero_iff.mp (by omega)
    subst L R; exact .ret (by simp [Aligned,listMass])
  | succ m ih =>
    cases R with
    | nil => exact .ret ⟨by simp,by simp,by simp [listMass,listPos val L fun x hx => (good0 (gL x hx)).2]⟩
    | cons b bs =>
      have bG := gR b (by simp)
      have bTail (x) (hx : x ∈ bs) := gR x (List.mem_cons_of_mem b hx)
      have bCap (x) (hx : x ∈ bs) := rcap x (List.mem_cons_of_mem b hx)
      cases L with
      | nil =>
        have zero : ref b=0 := by dsimp [listMass] at room; linarith [(good0 bG).1,listPos ref bs fun x hx => (good0 (bTail x hx)).1]
        have size' : ([] : List (Piece P)).length+bs.length ≤ m := by simp at size ⊢; omega
        have bnd : listMass ref bs ≤ listMass ref ([] : List (Piece P)) := by dsimp [listMass] at room ⊢; linarith
        have nextProof := ih [] bs size' (by simp) bTail bnd (by simp) bCap
        apply (nextProof.bind (n:=0) _ _).larger (by omega)
        rintro ps ⟨len,ok,ex⟩; apply Dialogue.Checked.ret
        refine ⟨by simp; omega,List.forall_mem_cons.mpr ⟨⟨⟨le_rfl,bG.2.1,bG.2.1⟩,bG,(show ref (emptyAt b)=0 by simp [emptyAt,ref]).trans zero.symm,by simpa [ref,emptyAt] using hc⟩,ok⟩,?_⟩
        simp only [listMass,emptyAt,val] at ex ⊢; linarith
      | cons a as =>
        have aG := gL a (by simp)
        have aTail (x) (hx : x ∈ as) := gL x (List.mem_cons_of_mem a hx)
        have aCap (x) (hx : x ∈ as) := lcap x (List.mem_cons_of_mem a hx)
        simp only [List.length_cons] at size
        simp only [listMass] at room
        rw [align,show 2*(m+1)=2+2*m by omega]
        by_cases cmp : ref a ≤ ref b
        · rw [if_pos cmp]; apply (subcut_checked v C r i b ledger bG (good0 aG).1 cmp).bind
          rintro ⟨x,y⟩ ⟨gx,gy,_,_,len,fr,fv⟩
          have nextProof := ih as (y::bs) (by simp; omega) aTail (List.forall_mem_cons.mpr ⟨gy,bTail⟩) (by simp only [listMass]; linarith) aCap (List.forall_mem_cons.mpr ⟨by linarith [rcap b (by simp),(good0 gx).1],bCap⟩)
          apply nextProof.bind (n:=0)
          rintro ps ⟨sz,ok,ex⟩; apply Dialogue.Checked.ret
          refine ⟨by simp; omega,List.forall_mem_cons.mpr ⟨⟨aG,gx,len.symm,lcap a (by simp)⟩,ok⟩,?_⟩
          simp only [listMass] at ex ⊢; linarith
        · rw [if_neg cmp]; apply (subcut_checked v C r i a ledger aG (good0 bG).1 (le_of_not_ge cmp)).bind
          rintro ⟨x,y⟩ ⟨gx,gy,_,_,len,fr,fv⟩
          have nextProof := ih (y::as) bs (by simp; omega) (List.forall_mem_cons.mpr ⟨gy,aTail⟩) bTail (by simp only [listMass]; linarith) (List.forall_mem_cons.mpr ⟨by linarith [lcap a (by simp),(good0 gx).1],aCap⟩) bCap
          apply nextProof.bind (n:=0)
          rintro ps ⟨sz,ok,ex⟩; apply Dialogue.Checked.ret
          refine ⟨by simp; omega,List.forall_mem_cons.mpr ⟨⟨gx,bG,len,by rw [len]; exact rcap b (by simp)⟩,ok⟩,?_⟩
          simp only [listMass] at ex ⊢; linarith

private def gain (p : Piece P × Piece P) := val p.2-val p.1

private def best : List (Piece P × Piece P) → Option (Piece P × Piece P)
  | [] => none
  | a::as => match best as with
    | none => some a
    | some b => if gain a < gain b then some b else some a

private theorem best_ok (xs : List (Piece P × Piece P)) :
    match best xs with
    | none => xs=[]
    | some p => p ∈ xs ∧ ∀ a ∈ xs, gain a ≤ gain p := by
  induction xs with
  | nil => exact rfl
  | cons a as ih =>
    rw [best]
    cases eq : best as with
    | none => rw [eq] at ih; subst as; simp
    | some b =>
      rw [eq] at ih; dsimp only at ih ⊢
      split_ifs with lt
      · exact ⟨List.mem_cons_of_mem _ ih.1,List.forall_mem_cons.mpr ⟨lt.le,ih.2⟩⟩
      · exact ⟨List.mem_cons_self ..,List.forall_mem_cons.mpr ⟨le_rfl,fun z hz => (ih.2 z hz).trans (le_of_not_gt lt)⟩⟩

private theorem list_cap {T : Type} (f : T → ℝ) (xs : List T) {b : ℝ} (up : ∀ x ∈ xs, f x ≤ b) :
    listMass f xs ≤ xs.length*b := by
  induction xs with
  | nil => simp [listMass]
  | cons x xs h =>
    have tail := h (fun j hj => up j (List.mem_cons_of_mem _ hj))
    have first := up x (by simp)
    simp only [listMass,List.length_cons,Nat.cast_succ]; linarith

def origin := Point.mk 0 0 0

def sparePrefix (C : P → List (Cell n)) (r i : Fin n) (s : P) (t : ℝ) : Dialogue (Fin n) (Piece P) :=
  if t=0 then .ret ⟨s,origin,origin⟩ else
    (mark r (C s) t).bind fun x => (readPrefix i (C s) x).bind fun y => .ret ⟨s,origin,⟨x,t,y⟩⟩

theorem sparePrefix_checked (v : Fin n → Valuation) (C : P → List (Cell n)) (r i : Fin n) (s : P)
    {t : ℝ} (ledger : Sound v (C s)) (low : 0 ≤ t) (fits : t ≤ total r (C s)) :
    Dialogue.Checked v (fun a => Good v r i C a ∧ a.parent=s ∧ ref a=t) 2 (sparePrefix C r i s t) := by
  have originOK : origin.correct v r i (C s) := ⟨(prefix_zero ..).symm,(prefix_zero ..).symm⟩
  by_cases z : t=0
  · rw [sparePrefix,if_pos z]; exact .ret ⟨⟨le_rfl,originOK,originOK⟩,rfl,by simp [ref,z]⟩
  · rw [sparePrefix,if_neg z]
    apply (mark_checked v r _ ledger _ low fits).bind (n:=1)
    rintro x ⟨lo,mark⟩
    apply (readPrefix_checked v i _ ledger x).bind (n:=0)
    rintro y eq; exact .ret ⟨⟨lo,originOK,mark.symm,eq⟩,rfl,by simp [ref,origin]⟩

def extract [DecidableEq P] (C : P → List (Cell n)) (r i : Fin n) (other : P → P) (L R : List (Piece P)) :
    Dialogue (Fin n) (Option (Piece P × Piece P)) :=
  (align C r i (L.length+R.length) L R).bind fun ps => match best ps with
    | none => .ret none
    | some (a,b) => if a.parent≠b.parent then .ret (some (a,b)) else
      (sparePrefix C r i (other a.parent) (ref a)).bind fun x =>
        if |val a-val x| < |val b-val x| then .ret (some (b,x)) else .ret (some (a,x))

/-- Physical Lemma 9. Every possible execution returns a real pair of equal
reference value in distinct movable parents, with only two queries per
invoice occurrence plus two queries for a spare. -/
theorem extract_checked [DecidableEq P] (v : Fin n → Valuation) (C : P → List (Cell n)) (r i : Fin n)
    (other : P → P) (diff : ∀ s, s≠other s) (ledger : ∀ s, Sound v (C s))
    {cap N excess : ℝ} (cap0 : 0 ≤ cap) (N0 : 0<N) (pos : 0<excess)
    (L R : List (Piece P)) (goodL : ∀ x ∈ L, Good v r i C x) (goodR : ∀ x ∈ R, Good v r i C x)
    (refRoom : listMass ref R ≤ listMass ref L) (size : ((L.length+R.length:ℕ):ℝ) ≤ 4*N)
    (raw : excess ≤ listMass val R-listMass val L)
    (cL : ∀ x ∈ L, ref x ≤ cap) (cR : ∀ x ∈ R, ref x ≤ cap)
    (spare : ∀ s, cap ≤ total r (C (other s))) :
    Dialogue.Checked v (fun out => ∃ a b : Piece P, out=some (a,b) ∧ Good v r i C a ∧ Good v r i C b ∧
      a.parent ≠ b.parent ∧ ref a=ref b ∧ excess/(8*N) ≤ |val a-val b|)
      (2*(L.length+R.length)+2) (extract C r i other L R) := by
  apply (align_checked v C r i ledger cap0 _ L R le_rfl goodL goodR refRoom cL cR).bind
  intro ps hs
  obtain ⟨len,all,mass⟩ := hs
  have spec := best_ok ps
  cases bcase : best ps with
  | none =>
    rw [bcase] at spec; subst ps; have := raw.trans mass; simp [listMass] at this; linarith
  | some p =>
    obtain ⟨a,b⟩ := p; rw [bcase] at spec
    obtain ⟨ga,gb,eq,capA⟩ := all _ spec.1
    have bound := list_cap gain ps spec.2
    have ab : 0 < gain (a,b) := by
      by_contra! no
      have sz := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg ps.length (α:=ℝ)) no
      have := raw.trans (mass.trans bound); linarith
    have nbound : (ps.length:ℝ) ≤ 4*N := (show (ps.length:ℝ) ≤ ((L.length+R.length:ℕ):ℝ) by exact_mod_cast len).trans size
    have big : excess/(4*N) ≤ val b-val a := by
      apply (div_le_iff₀ (by positivity)).mpr
      have cash := ((raw.trans mass).trans bound).trans (mul_le_mul_of_nonneg_right nbound ab.le)
      dsimp [gain] at cash; linarith
    have half : (excess/(4*N))/2 = excess/(8*N) := by ring
    dsimp only
    by_cases separate : a.parent≠b.parent
    · rw [if_pos separate]; apply Dialogue.Checked.ret
      refine ⟨a,b,rfl,ga,gb,separate,eq,?_⟩
      rw [←half]; linarith [neg_abs_le (val a-val b),show 0 < excess/(4*N) by positivity]
    · rw [if_neg separate]
      apply (sparePrefix_checked v C r i (other a.parent) (ledger _) (good0 ga).1 (capA.trans (spare _))).bind (n:=0)
      rintro x ⟨gx,par,ex⟩
      have ore := comparison_with_spare (spare:=val x) big
      rw [half] at ore
      split_ifs with chooseB
      · apply Dialogue.Checked.ret
        exact ⟨b,x,rfl,gb,gx,by rw [par,←not_ne_iff.mp separate]; exact diff _,eq.symm.trans ex.symm, by rcases ore with h|h <;> linarith⟩
      · apply Dialogue.Checked.ret
        exact ⟨a,x,rfl,ga,gx,by rw [par]; exact diff _,ex.symm,by rcases ore with h|h <;> linarith⟩

end
end Cake.NearCubic.Witness
