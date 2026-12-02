import Cake.NearCubic.Charts
import Cake.NearCubic.Dialogue
import Mathlib.Data.Fin.Tuple.Basic

/-! A physical chart cut implemented by a deterministic ordinary-query tree.
The input ledger is numerical data. Valuations occur only in the correctness
proof. A successful interior cut is read in all n rows once. -/
namespace Cake.NearCubic.Physical
open Set IntervalRW
noncomputable section
variable {n : ℕ}

structure Cell (n : ℕ) where
  interval : Component
  mass : Fin n → ℝ

def Sound (v : Fin n → Valuation) (C : List (Cell n)) :=
  ∀ c ∈ C, ∀ i, c.mass i = c.interval.value (v i)

def total (i : Fin n) (C : List (Cell n)) := (C.map (fun c => c.mass i)).sum

/-- In chart order, exactly one boundary can have been introduced. -/
inductive Split : List Component → List Component → List Component → Prop where
  | start (C) : Split C [] C
  | head (c) {C L R} : Split C L R → Split (c::C) (c::L) R
  | inside (c : Component) (y : UnitPoint) (lo : c.left.val ≤ y.val)
      (hi : y.val ≤ c.right.val) (C) :
      Split (c::C) [⟨c.left,y,lo⟩] (⟨y,c.right,hi⟩ :: C)

def spec (v : Fin n → Valuation) (i : Fin n) (a : ℝ) (C : List (Cell n))
    (out : List (Cell n) × List (Cell n)) : Prop :=
  Sound v out.1 ∧ Sound v out.2 ∧
  Split (C.map Cell.interval) (out.1.map Cell.interval) (out.2.map Cell.interval) ∧
  total i out.1 = a ∧ ∀ j, total j out.1 + total j out.2 = total j C

/-- Query a single interval for each name, in a fixed order. -/
private def readings {X : Type} (c : Component) (ids : List (Fin n))
    (k : List ℝ → Dialogue (Fin n) X) : Dialogue (Fin n) X :=
  match ids with
  | [] => k []
  | i :: is => .ask (.eval i c.left c.right c.order) (fun
    | .value t => readings c is (fun rest => k (t :: rest))
    | .cut _ => readings c is (fun rest => k (0 :: rest)))

private theorem readings_checked {X : Type} (v : Fin n → Valuation) (c : Component)
    (P : X → Prop) (ids : List (Fin n)) {m : ℕ} (k : List ℝ → Dialogue (Fin n) X)
    (next : Dialogue.Checked v P m (k (ids.map fun i => c.value (v i)))) :
    Dialogue.Checked v P (ids.length + m) (readings c ids k) := by
  induction ids generalizing k with
  | nil => simpa [readings] using next
  | cons i is ih =>
    rw [List.length_cons, Nat.succ_add]
    apply Dialogue.Checked.ask
    intro _ hr
    cases hr
    exact ih _ next

private def makeSplit (c : Cell n) (cs : List (Cell n)) (y : UnitPoint)
    (lo : c.interval.left.val ≤ y.val) (hi : y.val ≤ c.interval.right.val)
    (values : List ℝ) : List (Cell n) × List (Cell n) :=
  let amounts := fun i : Fin n => values[i.val]?.getD 0
  ([⟨⟨c.interval.left,y,lo⟩,amounts⟩],
   ⟨⟨y,c.interval.right,hi⟩,fun i => c.mass i - amounts i⟩ :: cs)

def split (i : Fin n) (a : ℝ) : (C : List (Cell n)) →
    Dialogue (Fin n) (List (Cell n) × List (Cell n))
  | [] => .ret ([],[])
  | c :: cs =>
    if a ≤ 0 then .ret ([],c :: cs)
    else if c.mass i ≤ a then
      (split i (a - c.mass i) cs).bind (fun lr => .ret (c :: lr.1,lr.2))
    else
      .ask (.cut i c.interval.left ⟨max a 0, le_max_right ..⟩) fun
        | .cut (some y) =>
          if h : y ∈ Icc c.interval.left.val c.interval.right.val then
            let p : UnitPoint := ⟨y,c.interval.left.property.1.trans h.1,h.2.trans c.interval.right.property.2⟩
            readings ⟨c.interval.left,p,h.1⟩ (List.finRange n)
              (fun vals => .ret (makeSplit c cs p h.1 h.2 vals))
          else .ret ([],c::cs)
        | _ => .ret ([],c::cs)

private theorem map_value_at (f : Fin n → ℝ) (i : Fin n) :
    ((List.finRange n).map f)[i.val]?.getD 0 = f i := by simp [List.finRange]

theorem split_checked (v : Fin n → Valuation) (i : Fin n) (a : ℝ) (C : List (Cell n))
    (ledger : Sound v C) (lower : 0 ≤ a) (upper : a ≤ total i C) :
    Dialogue.Checked v (spec v i a C) (n+1) (split i a C) := by
  induction C generalizing a with
  | nil =>
    have ha : a = 0 := le_antisymm upper lower
    subst a
    apply Dialogue.Checked.ret
    exact ⟨by simp [Sound],by simp [Sound],.start [],rfl,by simp [total]⟩
  | cons c cs ih =>
    have cell j := ledger c (by simp) j
    have tail : Sound v cs := fun d hd => ledger d (List.mem_cons_of_mem _ hd)
    simp only [split]
    split
    next ha =>
      have zero : a = 0 := le_antisymm ha lower
      apply Dialogue.Checked.ret
      exact ⟨by simp [Sound],ledger,.start _,zero.symm,fun _ => zero_add _⟩
    next positive =>
      split
      next enough =>
        have rest : a-c.mass i ≤ total i cs := by
          change a ≤ c.mass i + total i cs at upper; linarith
        have recurse :=  ih (a - c.mass i) tail (sub_nonneg.mpr enough) rest
        simpa using recurse.bind (fun lr => Dialogue.ret (c::lr.1,lr.2)) (n := 0) (p' := spec v i a (c::cs)) (by
          rintro ⟨L,R⟩ ⟨sL,sR,cuts,am,cons⟩
          apply Dialogue.Checked.ret
          refine ⟨?_,sR,.head _ cuts,?_,?_⟩
          · intro d hd j
            rcases List.mem_cons.mp hd with rfl | ht
            · exact cell j
            · exact sL _ ht _
          · change c.mass i + total i L = a
            change total i L = _ at am
            linarith
          · intro j
            change c.mass j + total j L + total j R = c.mass j + total j cs
            have := cons j; dsimp at this; linarith)
      next thin =>
        apply Dialogue.Checked.ask
        intro reply legal
        have pos := lt_of_not_ge positive
        have mx : max a 0 = a := max_eq_left lower
        have pos' : 0 < (⟨max a 0,le_max_right ..⟩ : RequestedValue).val := by simpa [mx]
        have fits : (⟨max a 0,le_max_right ..⟩ : RequestedValue).val < c.interval.value (v i) := by
          simpa [mx,←cell i] using lt_of_not_ge thin
        obtain ⟨y, rfl, lo, hi, value⟩ := interior_reply v i c.interval _ pos' fits legal
        have inside : y.val ∈ Icc c.interval.left.val c.interval.right.val := ⟨lo.le,hi.le⟩
        simp only [dif_pos inside]
        let lc : Component := ⟨c.interval.left,y,lo.le⟩
        let rc : Component := ⟨y,c.interval.right,hi.le⟩
        have leftVal j := map_value_at (fun h => lc.value (v h)) j
        have rightVal j : c.mass j - lc.value (v j) = rc.value (v j) := by
          rw [cell]
          have := (v j).mass_add lo.le hi.le
          dsimp [lc,rc,Component.value]; linarith
        have go := readings_checked v lc (spec v i a (c::cs)) (List.finRange n) (m := 0)
          (fun vals => Dialogue.ret (makeSplit c cs y lo.le hi.le vals)) (by
            apply Dialogue.Checked.ret
            refine ⟨?_,?_,.inside _ y lo.le hi.le _,?_,?_⟩
            · intro d hd j
              simp [makeSplit] at hd; subst d; rfl
            · intro d hd j
              change d ∈ _ :: cs at hd
              rcases List.mem_cons.mp hd with rfl | hp
              · change c.mass j - _ = rc.value (v j)
                simpa [List.finRange] using rightVal j
              · exact tail d hp j
            · simp only [makeSplit,total,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
              rw [leftVal]; exact value.trans mx
            · intro j
              simp only [makeSplit,total,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
              ring)
        simpa using go

end
end Cake.NearCubic.Physical
