import Cake.NearCubic.Mosaic
import Cake.NearCubic.Retirement

/-! # Physical labels, independently managed banks, and old envy witnesses

A stage fixes the owner of a tile or puts it in one child bank. A future
completion must respect both kinds of decisions, even if the child banks
later subdivide. All comparisons below use actual interval masses.
-/
namespace Cake.NearCubic.Spatial
open Set
noncomputable section
open Classical

variable {T I L B D : Type*} {x y : ℝ}

/-- A single global record; a tile is either already fixed to a label (inl),
or available exclusively to the buyers and labels in one bank (inr). -/
structure Ledger (T L B : Type*) where
  place : T → Sum L B
  home : L → B

/-- Which eventual owners are allowed by the ledger. -/
def Ledger.Routes (s : Ledger T L B) (owner : T → L) : Prop :=
  ∀ t, match s.place t with
  | .inl j => owner t = j
  | .inr b => s.home (owner t) = b

/-- An update can subdivide each bank, grant some tiles to its labels, and
relabel its child banks. Each previously fixed tile keeps its owner. -/
structure Advance (s : Ledger T L B) (s' : Ledger T L D) (parent : D → B) : Prop where
  home : ∀ j, parent (s'.home j) = s.home j
  transfer : ∀ t, match s.place t, s'.place t with
    | .inl j, .inl l => l = j
    | .inl _, .inr _ => False
    | .inr b, .inl j => s.home j = b
    | .inr b, .inr d => parent d = b

theorem Advance.routes {s : Ledger T L B} {s' : Ledger T L D} {parent : D → B}
    (step : Advance s s' parent) {owner : T → L} (after : s'.Routes owner) : s.Routes owner := by
  intro t
  have h := step.transfer t
  have f := after t
  cases h₁ : s.place t with
  | inl j =>
    cases h₂ : s'.place t with
    | inl k => simp only [h₁,h₂] at h f ⊢; exact f.trans h
    | inr d => simp only [h₁,h₂] at h
  | inr b =>
    cases h₂ : s'.place t with
    | inl j => simp only [h₁,h₂] at h f ⊢; exact f ▸ h
    | inr d => simp only [h₁,h₂] at h f ⊢; rw [← step.home, f, h]

/-- Each bank may operate independently. Its plan may only fix a label in
that bank or put the tile into a child bank of that bank. -/
def Ledger.divide (s : Ledger T L B) (newHome : L → D) (parent : D → B)
    (plan : (b : B) → T → Sum {j : L // s.home j = b} {d : D // parent d = b}) :
    Ledger T L D where
  home := newHome
  place t := match s.place t with
    | .inl j => .inl j
    | .inr b => (plan b t).map Subtype.val Subtype.val

theorem Ledger.divide_advances (s : Ledger T L B) (newHome : L → D) (parent : D → B)
    (consistent : ∀ j, parent (newHome j) = s.home j)
    (plan : (b : B) → T → Sum {j : L // s.home j = b} {d : D // parent d = b}) :
    Advance s (s.divide newHome parent plan) parent := by
  refine ⟨consistent,?_⟩
  intro t
  cases h : s.place t with
  | inl j => simp [divide,h]
  | inr b =>
    cases h' : plan b t with
    | inl j => simpa [divide,h,h'] using j.property
    | inr d => simpa [divide,h,h'] using d.property

private def ownsStock (s : Ledger T L B) (j : L) : Sum L B → Prop
  | .inl l => j = l
  | .inr b => s.home j = b

private def chooseOwner (s : Ledger T L B)
    (childOwner : ∀ b : B, {t : T // s.place t = Sum.inr b} → {j : L // s.home j = b})
    (t : T) : {j : L // ownsStock s j (s.place t) ∧
      ∀ (b : B) (eq : s.place t = .inr b), j = (childOwner b ⟨t,eq⟩).val} := by
  have choose (stock : L ⊕ B) (eq : s.place t = stock) :
      {j : L // ownsStock s j stock ∧
        ∀ (b : B) (e : s.place t = .inr b), j = (childOwner b ⟨t,e⟩).val} := by
    cases stock with
    | inl j =>
      refine ⟨j,rfl,?_⟩
      intro b h; rw [eq] at h; contradiction
    | inr b =>
      refine ⟨(childOwner b ⟨t,eq⟩).val,(childOwner b ⟨t,eq⟩).property,?_⟩
      intro d h; have same : b = d := Sum.inr.inj (eq.symm.trans h)
      subst d; rfl
  exact choose _ rfl

/-- A final allocation is assembled by selecting, inside each bank, the
recursively returned local owner; labels already fixed bypass the selection. -/
def Ledger.assemble (s : Ledger T L B)
    (childOwner : ∀ b : B, {t : T // s.place t = Sum.inr b} → {j : L // s.home j = b}) : T → L :=
  fun t => (chooseOwner s childOwner t).val

theorem Ledger.assemble_routes (s : Ledger T L B)
    (childOwner : ∀ b : B, {t : T // s.place t = Sum.inr b} → {j : L // s.home j = b}) :
    s.Routes (s.assemble childOwner) := fun t => (chooseOwner s childOwner t).property.1

theorem Ledger.assemble_bank (s : Ledger T L B)
    (childOwner : ∀ b : B, {t : T // s.place t = Sum.inr b} → {j : L // s.home j = b})
    (t : T) (b : B) (inBank : s.place t = .inr b) :
    s.assemble childOwner t = (childOwner b ⟨t,inBank⟩).val :=
  (chooseOwner s childOwner t).property.2 b inBank

theorem Mesh.value_mono (m : Mesh T x y) (v : Valuation) {p q : T → Prop}
    (sub : ∀ t, p t → q t) : m.value v p ≤ m.value v q := by
  induction m with
  | nil => exact le_rfl
  | tile t lt tail ih =>
    simp only [value]
    apply add_le_add _ ih
    by_cases hp : p t
    · simp [hp,sub t hp]
    · by_cases hq : q t <;> simp [hp,hq,v.mass_nonneg]

theorem Mesh.value_cover (m : Mesh T x y) (v : Valuation) {p q r : T → Prop}
    (cover : ∀ t, p t → q t ∨ r t) : m.value v p ≤ m.value v q + m.value v r := by
  induction m with
  | nil => simp [value]
  | @tile a b c t lt tail ih =>
    have piece : (if p t then v.mass a b else 0) ≤
        (if q t then v.mass a b else 0) + (if r t then v.mass a b else 0) := by
      have h := cover t; have nn := v.mass_nonneg a b
      by_cases hp : p t <;> by_cases hq : q t <;> by_cases hr : r t <;> simp_all
    simp only [value]; linarith

def Ledger.fixed (s : Ledger T L B) (m : Mesh T x y) (v : Valuation) (j : L) : ℝ :=
  m.value v (fun t => s.place t = .inl j)

def Ledger.bank (s : Ledger T L B) (m : Mesh T x y) (v : Valuation) (b : B) : ℝ :=
  m.value v (fun t => s.place t = .inr b)

def finalValue (m : Mesh T x y) (v : I → Valuation) (owner : T → L) (i : I) (j : L) : ℝ :=
  m.value (v i) (fun t => owner t = j)

/-- A label keeps its entire fixed stock. It can gain at most the entire
remaining bank of its group, measured in this particular buyer's valuation. -/
theorem Ledger.final_bounds (s : Ledger T L B) (m : Mesh T x y) (v : I → Valuation)
    {owner : T → L} (r : s.Routes owner) (i : I) (j : L) :
    s.fixed m (v i) j ≤ finalValue m v owner i j ∧
    finalValue m v owner i j ≤ s.fixed m (v i) j + s.bank m (v i) (s.home j) := by
  constructor
  · apply m.value_mono
    intro t h; have fromStock := r t; simpa [h] using fromStock
  · apply m.value_cover
    intro t h; have fromStock := r t
    cases hp : s.place t with
    | inl l =>
      left; have own : owner t = l := by simpa [hp] using fromStock
      simp [h.symm.trans own]
    | inr b =>
      right; have bank : s.home (owner t) = b := by simpa [hp] using fromStock
      simp [←h,bank]

/-- The measured contribution made by *one* child to one of its labels. Only
the tags actually in that child's bank are presented to its returned owner function. -/
def Ledger.childGrant (s : Ledger T L B) (m : Mesh T x y) (v : Valuation) (j : L)
    (choose : {t : T // s.place t = .inr (s.home j)} → {l : L // s.home l = s.home j}) : ℝ :=
  m.value v (fun t => ∃ h : s.place t = .inr (s.home j), (choose ⟨t,h⟩).val = j)

/-- Exact locality: the global allocation of j consists of its already fixed
cake plus its own child's grant, regardless of choices made by other children. -/
theorem Ledger.assembled_value (s : Ledger T L B) (m : Mesh T x y) (v : Valuation)
    (childOwner : ∀ b : B, {t : T // s.place t = Sum.inr b} → {j : L // s.home j = b})
    (j : L) :
    m.value v (fun t => s.assemble childOwner t = j) =
      s.fixed m v j + s.childGrant m v j (childOwner (s.home j)) := by
  induction m with
  | nil => simp [fixed,childGrant,Mesh.value]
  | @tile a b c t lt tail ih =>
    simp only [Mesh.value,fixed,childGrant] at ih ⊢
    have ro := s.assemble_routes childOwner t
    have tag : (∃ l, s.place t = .inl l) ∨ (∃ d, s.place t = .inr d) := by
      cases h : s.place t <;> simp
    rcases tag with ⟨l,hs⟩ | ⟨d,hs⟩
    · have eq : s.assemble childOwner t = l := by simpa [hs] using ro
      have no : ¬∃ h : s.place t = .inr (s.home j), (childOwner (s.home j) ⟨t,h⟩).val = j := by
        rintro ⟨h,_⟩; rw [hs] at h; contradiction
      by_cases same : l = j
      · have own : s.assemble childOwner t = j := eq.trans same
        have fixed : s.place t = .inl j := hs.trans (congrArg Sum.inl same)
        simp only [if_pos own,if_pos fixed,if_neg no,zero_add,ih]; ring
      · have notFixed : s.place t ≠ .inl j := fun eq' => same (Sum.inl.inj (hs.symm.trans eq'))
        simp only [eq,if_neg same,if_neg notFixed,if_neg no,zero_add,ih]
    · have notFixed : s.place t ≠ .inl j := by simp [hs]
      have own := s.assemble_bank childOwner t d hs
      by_cases ho : s.home j = d
      · subst d
        have award : (∃ h : s.place t = .inr (s.home j), (childOwner (s.home j) ⟨t,h⟩).val = j) ↔
            s.assemble childOwner t = j := ⟨fun ⟨_,h⟩ => own.trans h,fun h => ⟨hs,own.symm.trans h⟩⟩
        simp only [award,if_neg notFixed,zero_add,ih]; ring
      · have noAward : ¬∃ h : s.place t = .inr (s.home j), (childOwner (s.home j) ⟨t,h⟩).val = j :=
          fun ⟨h,_⟩ => ho (Sum.inr.inj (h.symm.trans hs))
        have notOwn : s.assemble childOwner t ≠ j := by
          intro h; apply ho; rw [←h]; simpa [hs] using ro
        simp only [if_neg noAward,if_neg notFixed,if_neg notOwn,zero_add,ih]

/-- All edges removed now have witnesses still open now. The fixed comparison
pays the worst future addition to the inferior label, including across groups. -/
structure Protected (m : Mesh T x y) (v : I → Valuation) (s : Ledger T L B)
    (G H : I → L → Prop) : Prop where
  subset : ∀ i j, H i j → G i j
  protects : ∀ i j, G i j → ¬ H i j →
    ∃ l, H i l ∧ s.fixed m (v i) j + s.bank m (v i) (s.home j) ≤ s.fixed m (v i) l

theorem Protected.retirement {m : Mesh T x y} {v : I → Valuation} {s : Ledger T L B}
    {G H : I → L → Prop} (safe : Protected m v s G H) {owner : T → L} (r : s.Routes owner) :
    Retirement G H (finalValue m v owner) := by
  refine ⟨safe.subset,?_⟩
  intro i j old gone
  obtain ⟨l,hl,hv⟩ := safe.protects i j old gone
  exact ⟨l,hl,(s.final_bounds m v r i j).2.trans (hv.trans (s.final_bounds m v r i l).1)⟩

/-- The comparison witness may change after every stage and at every split. -/
def History (m : Mesh T x y) (v : I → Valuation) (s : Ledger T L B) (G : I → L → Prop) : Prop :=
  ∀ owner, s.Routes owner → Retirement (fun _ _ => True) G (finalValue m v owner)

theorem history_start (m : Mesh T x y) (v : I → Valuation) (s : Ledger T L B) :
    History m v s (fun _ _ => True) := fun _ _ => ⟨fun _ _ _ => trivial,fun _ _ _ hn => (hn trivial).elim⟩

theorem History.step {m : Mesh T x y} {v : I → Valuation} {s : Ledger T L B} {s' : Ledger T L D}
    {G H : I → L → Prop} {parent : D → B} (past : History m v s G)
    (step : Advance s s' parent) (safe : Protected m v s' G H) : History m v s' H :=
  fun owner r => (past owner (step.routes r)).compose (safe.retirement r)

/-- The terminal matching is a bijection of buyers and surviving labels. The
result is an actual complete and envy-free allocation in the scalar-query model. -/
theorem complete_envyfree {m : Mesh T 0 1} {v : I → Valuation} {s : Ledger T L B}
    {G : I → L → Prop} (past : History m v s G) (owner : T → L) (r : s.Routes owner)
    (assigned : I ≃ L)
    (favorites : ∀ i j, G i j → finalValue m v owner i j ≤ finalValue m v owner i (assigned i)) :
    let X := (render m (fun t => assigned.symm (owner t))).2.pieces
    Cake.Complete X ∧ IsEnvyFree v X := by
  dsimp only
  refine ⟨Runs.complete _,?_⟩
  have correct := terminal_favorites (past owner r) assigned favorites
  have values (i j : I) : bundleValue (v i) ((render m (fun t => assigned.symm (owner t))).2.pieces j) =
      finalValue m v owner i (assigned j) := by
    rw [render_value]
    congr 1
    funext t; apply propext; exact assigned.symm_apply_eq
  intro i j; rw [values,values]; exact correct i (assigned j)

end
end Cake.NearCubic.Spatial
