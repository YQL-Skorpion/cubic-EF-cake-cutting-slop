import Cake.NearCubic.Grants
import Cake.NearCubic.CrossRead
import Cake.NearCubic.RecordedCut
import Cake.NearCubic.ChartGeometry
import Cake.NearCubic.ExchangeParents
import Cake.NearCubic.ProofRules

/-! Reify the selected ordinary-stage witness, which may cross disconnected
components of its private parent. Transfer the two measured pieces in opposite
directions before re-parking the parents. -/
namespace Cake.SingleLog.OrdinaryExchange
open Cake.NearCubic Cake.NearCubic.Physical Cake.NearCubic.Witness Cake.NearCubic.Exchange
open Cake.NearCubic.CrossRead Finset Classical
noncomputable section
variable {n : ℕ} {T : Type}

/-- First record both endpoint prefix vectors; cut from the right so that
the earlier chart coordinate remains valid even on disconnected stocks. -/
def isolate (C : Stock n) (l h : ℝ) : Dialogue (Fin n) (Stock n × Stock n) :=
  (Dialogue.gather n fun i => readPrefix i C h).bind fun hi =>
  (Dialogue.gather n fun i => readPrefix i C l).bind fun lo =>
    let right := recordedCut C h hi
    let left := recordedCut right.1 l lo
    .ret (left.2,left.1 ++ right.2)

structure Portion (v : Fin n → Valuation) (C : Stock n) (l h : ℝ) (out : Stock n × Stock n) : Prop where
  piece : Sound v out.1
  rest : Sound v out.2
  value : ∀ i, total i out.1 = chartPrefix (v i) C h - chartPrefix (v i) C l
  adds : ∀ i, total i out.1 + total i out.2 = total i C
  tiles : ∀ x, (atPoint x).cells out.1 + (atPoint x).cells out.2 = (atPoint x).cells C

private theorem append_sound {v : Fin n → Valuation} {x y : Stock n} (a : Sound v x) (b : Sound v y) :
    Sound v (x++y) := fun c hc => (List.mem_append.mp hc).elim (a c) (b c)

theorem isolate_checked (v : Fin n → Valuation) (C : Stock n) (sound : Sound v C) (l h : ℝ)
    (order : l ≤ h) : Dialogue.Checked v (Portion v C l h) (2*n) (isolate C l h) := by
  have read (x) := Dialogue.gather_checked v n 1 _ (fun i y => y=chartPrefix (v i) C x)
    (fun i => readPrefix_checked v i C sound x)
  simp only [Nat.mul_one] at read
  rw [show 2*n=n+n by omega]
  apply (read h).bind
  intro hi heard
  apply (read l).bind (n:=0)
  intro lo seen
  let R := recordedCut C h hi
  let L := recordedCut R.1 l lo
  have sr : Boundary v C h R := recordedCut_boundary v C sound h hi heard
  have earlier i : chartPrefix (v i) R.1 l = chartPrefix (v i) C l :=
    recordedCut_earlier _ _ _ order
  have sl : Boundary v R.1 l L := recordedCut_boundary v R.1 sr.1 l lo
    (fun i => (seen i).trans (earlier i).symm)
  apply Dialogue.Checked.ret
  refine ⟨sl.2.1,append_sound sl.1 sr.2.1,?_,?_,?_⟩
  · intro i
    change total i L.2 = _
    linarith only [(sl.2.2.2 i).1,(sl.2.2.2 i).2,(sr.2.2.2 i).1,earlier i]
  · intro i; change total i L.2 + total i (L.1 ++ R.2) = _
    rw [show total i (L.1 ++ R.2) = total i L.1 + total i R.2 by simp [total]]
    linarith only [(sl.2.2.2 i).2,(sr.2.2.2 i).2]
  · intro x; change (atPoint x).cells L.2 + (atPoint x).cells (L.1++R.2) = _
    rw [Content.cells_append]
    have cL := sl.conserves (atPoint x)
    have cR := sr.conserves (atPoint x)
    omega

variable [DecidableEq T]
structure Transfer (n : ℕ) (T : Type) where
  parent : T → Stock n
  change : Fin n → ℝ

def exchange (parents : T → Stock n) (a b : Piece T) : Dialogue (Fin n) (Transfer n T) :=
  (isolate (parents a.parent) a.left.position a.right.position).bind fun A =>
  (isolate (parents b.parent) b.left.position b.right.position).bind fun B =>
    .ret ⟨fun t => if t=a.parent then A.2 ++ B.1 else if t=b.parent then B.2 ++ A.1 else parents t,
      fun i => total i A.1-total i B.1⟩

structure Transferred [Fintype T] (v : Fin n → Valuation) (parents : T → Stock n) (ref observer : Fin n)
    (a b : Piece T) (out : Transfer n T) : Prop where
  sound : ∀ t, Sound v (out.parent t)
  readings : ∀ i, out.change i = amount (v i) parents a - amount (v i) parents b
  reference : out.change ref=0
  buyer : out.change observer = val a-val b
  values : ∀ i t, total i (out.parent t) =
    modified (fun i t => total i (parents t)) out.change a.parent b.parent i t
  tiles : ∀ x, (∑ t, (atPoint x).cells (out.parent t)) = ∑ t, (atPoint x).cells (parents t)

private theorem sum_replace_two {U : Type*} [Fintype U] [DecidableEq U]
    {V : Type*} [AddCommMonoid V] (f g : U → V) (a b : U) (ab : a≠b)
    (rest : ∀ t, t≠a → t≠b → f t=g t) (pair : f a+f b=g a+g b) :
    (∑ t, f t) = ∑ t, g t := by
  classical
  let restSet := (univ.erase a).erase b
  have mem : b ∈ (univ : Finset U).erase a := mem_erase.mpr ⟨ab.symm,mem_univ b⟩
  have eq : (∑ t ∈ restSet, f t) = ∑ t ∈ restSet, g t :=
    sum_congr rfl (fun t ht => rest t (mem_erase.mp (mem_erase.mp ht).2).1 (mem_erase.mp ht).1)
  rw [←sum_erase_add _ f (mem_univ a),←sum_erase_add _ g (mem_univ a),
    ←sum_erase_add _ f mem,←sum_erase_add _ g mem]
  change (∑ t ∈ restSet, f t)+f b+f a = (∑ t ∈ restSet, g t)+g b+g a
  rw [eq,add_assoc,add_assoc,add_comm (f b),pair,add_comm (g a)]

theorem exchange_checked [Fintype T] (v : Fin n → Valuation) (parents : T → Stock n)
    (r i : Fin n) (a b : Piece T) (sound : ∀ t, Sound v (parents t))
    (ga : Good v r i parents a) (gb : Good v r i parents b)
    (separate : a.parent≠b.parent) (equal : ref a=ref b) :
    Dialogue.Checked v (Transferred v parents r i a b) (4*n) (exchange parents a b) := by
  rw [show 4*n=2*n+2*n by omega]
  apply (isolate_checked v _ (sound _) _ _ ga.1).bind
  intro A ha
  apply (isolate_checked v _ (sound _) _ _ gb.1).bind (n:=0)
  intro B hb
  let change := fun i => total i A.1 - total i B.1
  let newStock := fun t => if t=a.parent then A.2 ++ B.1 else if t=b.parent then B.2 ++ A.1 else parents t
  have read (j) : change j = amount (v j) parents a - amount (v j) parents b := by
    simp only [change,ha.value,hb.value,amount]
  obtain ⟨refA,vA⟩ := read_agrees v _ r i a ga
  obtain ⟨refB,vB⟩ := read_agrees v _ r i b gb
  apply Dialogue.Checked.ret
  refine ⟨?_,read,by change change r=0; rw [read,refA,refB,equal,sub_self],
    by change change i = _; rw [read,vA,vB],?_,?_⟩
  · intro t; change Sound v (newStock t)
    dsimp only [newStock]; split
    · exact append_sound ha.rest hb.piece
    · split <;> first | exact append_sound hb.rest ha.piece | exact sound _
  · intro j t; change total j (newStock t) = modified _ change _ _ j t
    by_cases first : t=a.parent
    · subst t
      simp [newStock,modified,separate,change,total]
      have flow := ha.adds j; unfold total at flow; linarith
    · by_cases second : t=b.parent
      · subst t
        simp [newStock,modified,separate.symm,change,total]
        have flow := hb.adds j; unfold total at flow; linarith
      · simp only [newStock,modified,if_neg first,if_neg second,add_zero,sub_zero]
  · intro x
    change (∑ t, (atPoint x).cells (newStock t)) = _
    apply sum_replace_two _ _ a.parent b.parent separate
    · intro t neA neB; simp only [newStock,if_neg neA,if_neg neB]
    · simp [newStock,separate.symm]
      have Atiles := ha.tiles x
      have Btiles := hb.tiles x
      omega

end
end Cake.SingleLog.OrdinaryExchange
