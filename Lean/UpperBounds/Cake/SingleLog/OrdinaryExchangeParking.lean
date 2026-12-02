import Cake.SingleLog.OrdinaryExchange
import Cake.NearCubic.FundedFinish

/-! Complete the physical interpretation of either layout in the funded
two-trial exchange certificate, including normalized rows and parking. -/
namespace Cake.SingleLog.OrdinaryExchange
open Cake.NearCubic Cake.NearCubic.Physical Cake.NearCubic.Witness Cake.NearCubic.Exchange
open Cake.NearCubic.CrossRead Finset Classical
noncomputable section
variable {n : ℕ} {T : Type} [Fintype T]

/-- In the retained trial only the two witness parents need to agree with
their source trial. All other retained parents can have their own ledgers. -/
theorem retained_checked [DecidableEq T] (v : Fin n → Valuation) (source keep : T → Stock n)
    (r i : Fin n) (a b : Piece T) (sound : ∀ t, Sound v (keep t))
    (first : keep a.parent=source a.parent) (second : keep b.parent=source b.parent)
    (ga : Good v r i source a) (gb : Good v r i source b)
    (ab : a.parent≠b.parent) (equal : ref a=ref b) :
    Dialogue.Checked v (fun result => Transferred v keep r i a b result ∧
      ∀ j, result.change j=amount (v j) source a-amount (v j) source b)
      (4*n) (exchange keep a b) := by
  have A : Good v r i keep a := by simpa only [Witness.Good,first] using ga
  have B : Good v r i keep b := by simpa only [Witness.Good,second] using gb
  apply (exchange_checked v keep r i a b sound A B ab equal).post
  intro out ok
  exact ⟨ok,fun j => by simpa only [amount,first,second] using ok.readings j⟩

/-- Rename the source trial’s private-parent IDs as slots in the retained layout. -/
def atParent {P : Type} (name : P → T) (a : Piece P) : Piece T :=
  ⟨name a.parent,a.left,a.right⟩

theorem retained_named_checked {P : Type} [DecidableEq T]
    (v : Fin n → Valuation) (source : P → Stock n) (keep : T → Stock n) (name : P ↪ T)
    (r i : Fin n) (a b : Piece P) (sound : ∀ t, Sound v (keep t))
    (first : keep (name a.parent)=source a.parent) (second : keep (name b.parent)=source b.parent)
    (ga : Witness.Good v r i source a) (gb : Witness.Good v r i source b)
    (ab : a.parent≠b.parent) (equal : ref a=ref b) :
    Dialogue.Checked v (fun result => Transferred v keep r i (atParent name a) (atParent name b) result ∧
      ∀ j, result.change j=amount (v j) source a-amount (v j) source b)
      (4*n) (exchange keep (atParent name a) (atParent name b)) := by
  have A : Witness.Good v r i keep (atParent name a) := by
    simpa only [Witness.Good,atParent,first] using ga
  have B : Witness.Good v r i keep (atParent name b) := by
    simpa only [Witness.Good,atParent,second] using gb
  apply (exchange_checked v keep r i _ _ sound A B (fun h => ab (name.injective h)) equal).post
  intro result ok
  exact ⟨ok,fun j => by simpa only [amount,atParent,first,second] using ok.readings j⟩

/-- Assemble every retained whole parent at the label of its slot. -/
def parkedStock (owner : T → Fin n) (parents : T → Stock n) (π : Equiv.Perm T) (j : Fin n) :=
  (List.ofFn fun z : Fin (Fintype.card T) => let s := (Fintype.equivFin T).symm z
    if owner s=j then parents (π s) else []).flatten

theorem parked_content {A : Type*} [AddCommMonoid A] (w : Content A) (owner : T → Fin n)
    (parents : T → Stock n) (π : Equiv.Perm T) (j : Fin n) :
    w.cells (parkedStock owner parents π j) = ∑ t, if owner t=j then w.cells (parents (π t)) else 0 := by
  rw [parkedStock,w.cells_collect]
  rw [←(Fintype.equivFin T).symm.sum_comp (fun t => if owner t=j then w.cells (parents (π t)) else 0)]
  apply sum_congr rfl; intro z _
  dsimp only
  split <;> simp_all only [Content.cells_nil]

theorem parked_sum {A : Type*} [AddCommMonoid A] (w : Content A) (owner : T → Fin n)
    (parents : T → Stock n) (π : Equiv.Perm T) :
    (∑ j, w.cells (parkedStock owner parents π j)) = ∑ s, w.cells (parents s) := by
  simp only [parked_content]
  rw [sum_comm]
  simpa using Equiv.sum_comp π (fun s => w.cells (parents s))

theorem parked_sound (v : Fin n → Valuation) (owner : T → Fin n) (parents : T → Stock n)
    (π : Equiv.Perm T) (sound : ∀ t, Sound v (parents t)) (j : Fin n) :
    Sound v (parkedStock owner parents π j) := by
  intro c hc
  obtain ⟨part,belongs,inside⟩ := List.mem_flatten.mp hc
  obtain ⟨z,rfl⟩ := List.mem_ofFn.mp belongs
  dsimp only at inside
  split at inside <;> first | exact sound _ c inside | simp at inside

theorem parked_amount (v : Fin n → Valuation) (owner : T → Fin n) (parents : T → Stock n)
    (π : Equiv.Perm T) (sound : ∀ t, Sound v (parents t)) (unit : Fin n → ℝ) (i j : Fin n) :
    total i (parkedStock owner parents π j)/unit i =
      parked owner (fun i t => total i (parents t)/unit i) π i j := by
  rw [←cells_actual (parked_sound v owner parents π sound j),parked_content,parked,Finset.sum_div]
  apply sum_congr rfl; intro t _
  by_cases use : owner t=j <;> simp [use,cells_actual (sound _) i]

/-- The exact table certified by the funded ordinary-stage argument can be
realized on real stocks. The reserve only sets the units for each buyer;
the conservation and ledger claims hold in their original units. -/
theorem realize_table [DecidableEq T] (v : Fin n → Valuation) (owner : T → Fin n) (parents : T → Stock n)
    (r witness : Fin n) (a b : Piece T) (out : Transfer n T)
    (swapped : Transferred v parents r witness a b out) (sound : ∀ t, Sound v (parents t))
    (base actual : Fin n → Fin n → ℝ) (unit : Fin n → ℝ)
    (physical :
      let free := fun i t => total i (parents t)/unit i
      let z := fun i => out.change i/unit i
      actual=(fun i j => base i j + parked owner free (.refl T) i j) ∨
      ∃ π : Equiv.Perm T, actual=(fun i j => base i j + parked owner (modified free z a.parent b.parent) π i j)) :
    ∃ grant : Fin n → Stock n, (∀ j, Sound v (grant j)) ∧
      (∀ x, (∑ j, (atPoint x).cells (grant j)) = ∑ t, (atPoint x).cells (parents t)) ∧
      ∀ i j, actual i j=base i j+total i (grant j)/unit i := by
  have normalized (i t) : total i (out.parent t)/unit i =
      modified (fun i s => total i (parents s)/unit i) (fun i => out.change i/unit i) a.parent b.parent i t := by
    rw [swapped.values]; unfold modified
    split_ifs <;> ring
  rcases physical with initial|⟨π,moved⟩
  · refine ⟨parkedStock owner parents (.refl T),parked_sound _ _ _ _ sound,
      fun x => parked_sum (atPoint x) _ _ _,?_⟩
    intro i j; rw [initial,parked_amount v _ _ _ sound]
  · refine ⟨parkedStock owner out.parent π,parked_sound _ _ _ _ swapped.sound,
      fun x => (parked_sum (atPoint x) _ _ _).trans (swapped.tiles x),?_⟩
    intro i j
    rw [moved,parked_amount v _ _ _ swapped.sound]
    simp_rw [normalized]

theorem funded_placement [DecidableEq T] [NeZero n] (v : Fin n → Valuation) (owner : T → Fin n)
    (parents : T → Stock n) (r witness : Fin n) (a b : Piece T) (out : Transfer n T)
    (swapped : Transferred v parents r witness a b out) (sound : ∀ t, Sound v (parents t))
    (G : Fin n → Fin n → Prop) (base : Fin n → Fin n → ℝ) (unit : Fin n → ℝ) {u : ℝ}
    (progress : FundedFinish.ExchangeProgress G base owner (fun i t => total i (parents t)/unit i)
       (fun i => out.change i/unit i) a.parent b.parent u) :
    ∃ grant : Fin n → Stock n, (∀ j, Sound v (grant j)) ∧
      (∀ x, (∑ j, (atPoint x).cells (grant j)) = ∑ t, (atPoint x).cells (parents t)) ∧
      ∀ i j, progress.actual i j = base i j+total i (grant j)/unit i :=
  realize_table v owner parents r witness a b out swapped sound base progress.actual unit progress.physical

end
end Cake.SingleLog.OrdinaryExchange
