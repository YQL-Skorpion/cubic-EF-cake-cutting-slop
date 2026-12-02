import Cake.NearCubic.MeshRefinement
import Cake.NearCubic.SpatialLedger

/-! # Recursive correctness under arbitrarily many future physical cuts

The future completion may split a tile into several different final shares.
Old protections compare its entire remaining bank in the old buyer's measure,
which is preserved on every later physical subdivision. -/
namespace Cake.NearCubic.Spatial
noncomputable section
open Classical

universe u
variable {T U W : Type u} {I L B D : Type*} {x y : ℝ}

/-- Pull the stage decisions back to every subtile of each original piece. -/
def Ledger.pull (s : Ledger T L B) (parent : U → T) : Ledger U L B :=
  ⟨s.place ∘ parent,s.home⟩

theorem Advance.pull {s : Ledger T L B} {s' : Ledger T L D} {up : D → B}
    (h : Advance s s' up) (parent : U → T) : Advance (s.pull parent) (s'.pull parent) up :=
  ⟨h.home,fun t => h.transfer (parent t)⟩

theorem Ledger.fixed_refined (s : Ledger T L B) {m : Mesh T x y} {fine : Mesh U x y}
    {parent : U → T} (h : Refines fine m parent) (v : Valuation) (j : L) :
    (s.pull parent).fixed fine v j = s.fixed m v j :=
  h v fun t => s.place t = .inl j

theorem Ledger.bank_refined (s : Ledger T L B) {m : Mesh T x y} {fine : Mesh U x y}
    {parent : U → T} (h : Refines fine m parent) (v : Valuation) (b : B) :
    (s.pull parent).bank fine v b = s.bank m v b :=
  h v fun t => s.place t = .inr b

theorem Protected.pull {m : Mesh T x y} {fine : Mesh U x y} {parent : U → T}
    {v : I → Valuation} {s : Ledger T L B} {G H : I → L → Prop}
    (safe : Protected m v s G H) (subdivision : Refines fine m parent) :
    Protected fine v (s.pull parent) G H := by
  refine ⟨safe.subset,?_⟩
  intro i j old gone
  obtain ⟨l,openL,h⟩ := safe.protects i j old gone
  refine ⟨l,openL,?_⟩
  rw [s.fixed_refined subdivision,s.fixed_refined subdivision,s.bank_refined subdivision]
  exact h

/-- The entire old proof is valid on every future refinement and for every
ownership meeting the current fixed/bank restrictions on that finer grid. -/
def StableHistory (m : Mesh T x y) (v : I → Valuation) (s : Ledger T L B) (G : I → L → Prop) : Prop :=
  ∀ (U : Type u) (fine : Mesh U x y) (parent : U → T), Refines fine m parent →
    History fine v (s.pull parent) G

theorem stable_start (m : Mesh T x y) (v : I → Valuation) (s : Ledger T L B) :
    StableHistory m v s (fun _ _ => True) :=
  fun _ fine parent _ => history_start fine v (s.pull parent)

theorem StableHistory.refine {m : Mesh T x y} {fine : Mesh U x y} {parent : U → T}
    {v : I → Valuation} {s : Ledger T L B} {G : I → L → Prop}
    (past : StableHistory m v s G) (h : Refines fine m parent) :
    StableHistory fine v (s.pull parent) G :=
  fun W final p inc => past W final (parent ∘ p) (inc.trans h)

theorem StableHistory.step {m : Mesh T x y} {v : I → Valuation} {s : Ledger T L B}
    {s' : Ledger T L D} {G H : I → L → Prop} {up : D → B} (past : StableHistory m v s G)
    (advance : Advance s s' up) (safe : Protected m v s' G H) : StableHistory m v s' H :=
  fun U fine parent h => (past U fine parent h).step (advance.pull parent) (safe.pull h)

theorem StableHistory.current {m : Mesh T x y} {v : I → Valuation} {s : Ledger T L B}
    {G : I → L → Prop} (past : StableHistory m v s G) : History m v s G :=
  past T m id (Refines.refl m)

/-- No tile can be in two different banks. -/
theorem Ledger.banks_disjoint (s : Ledger T L B) {b c : B} (ne : b ≠ c) :
    Disjoint {t | s.place t = .inr b} {t | s.place t = .inr c} := by
  apply Set.disjoint_left.mpr
  intro t hb hc
  exact ne (Sum.inr.inj (hb.symm.trans hc))

/-- Descendant witnesses combine even when each child uses a different graph
and a different witness label. Old cross-group comparisons were already retired
when the groups separated. -/
theorem retirement_from_children (buyer : I → B) (label : L → B)
    {G H : I → L → Prop} {v : I → L → ℝ}
    (oldLocal : ∀ i j, G i j → buyer i = label j)
    (newLocal : ∀ i j, H i j → buyer i = label j)
    (children : ∀ b, Retirement
      (fun i : {z // buyer z = b} => fun j : {z // label z = b} => G i.val j.val)
      (fun i j => H i.val j.val) (fun i j => v i.val j.val)) : Retirement G H v := by
  constructor
  · intro i j h
    exact (children (buyer i)).subset ⟨i,rfl⟩ ⟨j,(newLocal i j h).symm⟩ h
  · intro i j h gone
    obtain ⟨l,ok,safe⟩ := (children (buyer i)).witness ⟨i,rfl⟩ ⟨j,(oldLocal i j h).symm⟩ h gone
    exact ⟨l.val,ok,safe⟩

/-- The terminal assignments of the children combine into a bijection. -/
def assembleMatching {V : B → Type*} (buyer : (Σ b, V b) ≃ I) (label : (Σ b, V b) ≃ L)
    (child : ∀ b, Equiv.Perm (V b)) : I ≃ L :=
  buyer.symm.trans ((Equiv.sigmaCongrRight child).trans label)

/-- After earlier cross comparisons have been protected, every terminal
favorite check can use the buyer's own child only. -/
theorem favorites_from_children (buyer : I → B) (label : L → B) (assign : I ≃ L)
    {G : I → L → Prop} {v : I → L → ℝ} (within : ∀ i j, G i j → buyer i = label j)
    (children : ∀ b (i : {z // buyer z = b}) (j : {z // label z = b}),
      G i.val j.val → v i.val j.val ≤ v i.val (assign i.val)) :
    ∀ i j, G i j → v i j ≤ v i (assign i) := by
  intro i j openJ
  exact children (buyer i) ⟨i,rfl⟩ ⟨j,(within i j openJ).symm⟩ openJ

/-- Assemble the concrete local pieces, render maximal intervals, and return
the two physical obligations of a terminal branch. -/
theorem StableHistory.finish {m : Mesh T 0 1} {v : I → Valuation} {s : Ledger T L B}
    {G : I → L → Prop} (past : StableHistory m v s G)
    (childOwner : ∀ b : B, {t : T // s.place t = Sum.inr b} → {j : L // s.home j = b})
    (buyer : I → B) (assign : I ≃ L) (within : ∀ i j, G i j → buyer i = s.home j)
    (favorites : ∀ b (i : {z // buyer z = b}) (j : {z // s.home z = b}), G i.val j.val →
      finalValue m v (s.assemble childOwner) i.val j.val ≤
        finalValue m v (s.assemble childOwner) i.val (assign i.val)) :
    let X := (render m (fun t => assign.symm (s.assemble childOwner t))).2.pieces
    Cake.Complete X ∧ IsEnvyFree v X :=
  complete_envyfree past.current _ (s.assemble_routes childOwner) assign
    (favorites_from_children buyer s.home assign within favorites)

/-- Each terminal child checks its own fixed table plus the physical stock it
awarded. Other child owner functions never appear in those numerical comparisons. -/
theorem StableHistory.finish_local {m : Mesh T 0 1} {v : I → Valuation} {s : Ledger T L B}
    {G : I → L → Prop} (past : StableHistory m v s G)
    (childOwner : ∀ b : B, {t : T // s.place t = Sum.inr b} → {j : L // s.home j = b})
    (buyer : I → B) (assign : I ≃ L) (within : ∀ i j, G i j → buyer i = s.home j)
    (favorites : ∀ b (i : {z // buyer z = b}) (j : {z // s.home z = b}), G i.val j.val →
      s.fixed m (v i.val) j.val + s.childGrant m (v i.val) j.val (childOwner (s.home j.val)) ≤
      s.fixed m (v i.val) (assign i.val) +
        s.childGrant m (v i.val) (assign i.val) (childOwner (s.home (assign i.val)))) :
    let X := (render m (fun t => assign.symm (s.assemble childOwner t))).2.pieces
    Cake.Complete X ∧ IsEnvyFree v X := by
  apply past.finish childOwner buyer assign within
  intro b i j g
  simpa only [finalValue,s.assembled_value] using favorites b i j g

end
end Cake.NearCubic.Spatial
