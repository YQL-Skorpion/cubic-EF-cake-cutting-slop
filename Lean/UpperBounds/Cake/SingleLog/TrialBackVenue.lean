import Cake.SingleLog.TrialBackLayers
import Cake.SingleLog.TrialBackFundedStage

/-! Reconstruct the entire Proposition 10 venue from the paid retained
trial. Its source trial only contributes intact private parents. The two
trials may park the foreground differently. -/
namespace Cake.SingleLog.TrialBack
open Cake.NearCubic Physical Witness Stage TrialAudit Invoices CrossRead FundedTrial
open Cake.SingleLog.TrialFront Cake.SingleLog.Markets Cake.SingleLog.OrdinaryExchange Finset Classical
noncomputable section
variable {n m d : ℕ}

def retainedVenue (s : Market n) (D : ParkingData s.k) (p : Paid s.k m)
    (residue : Fin s.k → Stock s.k) (r home : Fin s.k) (f : Result s.k d)
    (w : Listed (PrivateParent s.k)) (out : Transfer s.k (PrivateParent s.k)) (obs : Fin s.k) (t : ℝ) :
    Venue (present s p.assignment s.bank) (PrivateParent s.k) :=
  let O := p.assignment
  { C := D.reserve, rest := fun j => stay D f.retained p r residue (O j),
    W := fun j => D.stock (withdrawalLayer D,O j), crop := fun j => f.crop (O j),
    table := fun i j => p.values i (O j), owner := slotOwner r O,
    src := sourceSlots D f.retained p r, pair := w, out := out,
    pivot := f.pivot, anchor := O.symm home, reference := r, observer := obs, threshold := t }

def Venue.withReserve {P : Type} {s : Market n} (x : Venue s P) (C : Stock s.k) : Venue s P := {x with C := C}

theorem venue_with_reserve (s : Market n) [NeZero s.k] (v : Fin n → Valuation)
    (D : ParkingData s.k) (p : Paid s.k m) (residue : Fin s.k → Stock s.k)
    (r home : Fin s.k) (f : Result s.k d) (w : Listed (PrivateParent s.k))
    (out : Transfer s.k (PrivateParent s.k)) (obs : Fin s.k) (t : ℝ)
    (C : Stock s.k) (old : Recorded v s) (data : PhysicalReady D (s.localValues v))
    (cs : Sound (s.localValues v) C)
    (kept : Retained D (s.localValues v) f.retained r p)
    (soundRes : ∀ j, Sound (s.localValues v) (residue j))
    (base : ∀ i j, D.base i j=total i (s.fixed j)+total i (residue j))
    (minted : ∀ y, let c := atPoint y
      (∑ j,c.cells (residue j))+(∑ j,∑ a : Fin 1000,c.cells (after D f.retained p.cuts (a,j)))+c.cells C=c.cells s.bank)
    (bounds : ∀ j, Boundary (s.localValues v) (D.stock (withdrawalLayer D,j)) (f.crop j).position
      ((f.crop j).left,(f.crop j).right))
    (swapped : Transferred (s.localValues v) (sourceSlots D f.retained p r) r obs w.left w.right out) :
    ((retainedVenue s D p residue r home f w out obs t).withReserve C).PhysicalInput v := by
  let O := p.assignment
  let fixed := fun j => stay D f.retained p r residue (O j)
  let src := sourceSlots D f.retained p r
  let owner := slotOwner r O
  have sourceSound (a) : Sound (s.localValues v) (src a) := kept.sound _
  have frozenSound (j : Fin s.k) : Sound (s.localValues v) (fixed j) := by
    intro c hc
    rcases List.mem_append.mp hc with h|h
    · exact soundRes _ c h
    · obtain ⟨l,belongs,inside⟩ := List.mem_flatten.mp h
      obtain ⟨a,rfl⟩ := List.mem_ofFn.mp belongs
      unfold leftoverSlot at inside
      split at inside
      next => cases inside
      next => exact kept.sound _ c inside
  refine ⟨⟨fun j => old.fixedSound _,old.bankSound,fun y => (present_sheet s O s.bank (atPoint y) rfl).le.trans (old.disjoint y)⟩,
    cs,frozenSound,sourceSound,fun j => bounds (O j),?_,?_,swapped⟩
  · intro y
    let c := atPoint y
    have row := separate_layers D f.retained p r O residue c
    have all := sum_congr (s₁:=univ) (s₂:=univ) rfl (fun j _ => row j)
    simp only [sum_add_distrib] at all
    rw [parked_sum,Equiv.sum_comp O (fun j => c.cells (residue j)),
      Equiv.sum_comp O (fun j => ∑ a : Fin 1000, c.cells (after D f.retained p.cuts (a,j)))] at all
    change (∑ j,c.cells (fixed j))+(∑ j,c.cells (D.stock (withdrawalLayer D,O j)))+(∑ a,c.cells (src a))+c.cells C = c.cells s.bank
    calc _ = ((∑ j,c.cells (residue j)) + (∑ j,∑ a : Fin 1000,c.cells (after D f.retained p.cuts (a,j)))) + c.cells C :=
               congrArg (·+c.cells C) all
         _ = _ := minted y
  · intro i j
    let c := byValue (s.localValues v i)
    have row := separate_layers D f.retained p r O residue c j
    change c.cells (fixed j)+c.cells (D.stock (withdrawalLayer D,O j))+c.cells (parkedStock owner src (.refl _) j) =
      c.cells (residue (O j))+∑ a:Fin 1000,c.cells (after D f.retained p.cuts (a,O j)) at row
    simp only [c,cells_actual (frozenSound j) i,cells_actual (data.ledger _) i,
      cells_actual (parked_sound _ _ _ _ sourceSound j) i,cells_actual (soundRes _) i,
      fun a => cells_actual (kept.sound (a,O j)) i] at row
    change p.values i (O j)=total i (s.fixed (O j))+total i (fixed j)+total i (D.stock (withdrawalLayer D,O j))+total i (parkedStock owner src (.refl _) j)
    rw [kept.value,base]
    linarith

theorem venue_from_retained (s : Market n) [NeZero s.k] (v : Fin n → Valuation)
    (D : ParkingData s.k) (p : Paid s.k m) (residue : Fin s.k → Stock s.k)
    (r home : Fin s.k) (f : Result s.k d) (w : Listed (PrivateParent s.k))
    (out : Transfer s.k (PrivateParent s.k)) (obs : Fin s.k) (t : ℝ)
    (old : Recorded v s) (data : PhysicalReady D (s.localValues v))
    (kept : Retained D (s.localValues v) f.retained r p)
    (soundRes : ∀ j, Sound (s.localValues v) (residue j))
    (base : ∀ i j, D.base i j=total i (s.fixed j)+total i (residue j))
    (minted : ∀ y, let c := atPoint y
      (∑ j,c.cells (residue j))+(∑ j,∑ a : Fin 1000,c.cells (D.stock (a,j)))=c.cells s.bank)
    (bounds : ∀ j, Boundary (s.localValues v) (D.stock (withdrawalLayer D,j)) (f.crop j).position
      ((f.crop j).left,(f.crop j).right))
    (swapped : Transferred (s.localValues v) (sourceSlots D f.retained p r) r obs w.left w.right out) :
    (retainedVenue s D p residue r home f w out obs t).PhysicalInput v := by
  apply venue_with_reserve s v D p residue r home f w out obs t D.reserve old data data.reserveSound kept soundRes base _ bounds swapped
  intro y
  let c := atPoint y
  change (∑ j,c.cells (residue j))+(∑ j,∑ a : Fin 1000,c.cells (after D f.retained p.cuts (a,j)))+c.cells D.reserve=c.cells s.bank
  rw [add_assoc,kept.conserved]
  exact minted y

end
end Cake.SingleLog.TrialBack
