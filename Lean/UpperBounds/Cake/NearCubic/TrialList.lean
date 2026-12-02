import Cake.NearCubic.TrialAudit
import Cake.NearCubic.FundedTrial

/-! Cross-read all the witnesses of both paid trials, including the optional
fine probes. Missing entries repeat a genuine worst-shortfall pair. The
original observer and both parents of every listed pair survive reindexing. -/
namespace Cake.NearCubic.TrialList
open Physical Witness Invoices TrialAudit CrossRead
open Classical
noncomputable section
variable {n m : ℕ} [NeZero n]

abbrev Address (n : ℕ) := Bool × (Fin n ⊕ (Fin n ⊕ Unit))
abbrev size (n : ℕ) := Fintype.card (Address n)

theorem length : size n=4*n+2 := by simp [size,Address]; omega

instance : NeZero (size n) := ⟨by rw [length]; omega⟩

structure Audited (n : ℕ) where
  short : Bool → Fin n → Pair n
  fees : Bool → Fin n → Option (Pair n)
  first : Bool → Option (Fin n × Pair n)

def entry (s : Audited n) (a : Address n) : Fin n × Pair n :=
  match a.2 with
  | .inl i => (i,s.short a.1 i)
  | .inr (.inl i) => (i,(s.fees a.1 i).getD (s.short a.1 i))
  | .inr (.inr ()) => (s.first a.1).getD (0,s.short a.1 0)

def booked (s : Audited n) (a : Fin (size n)) : Listed (PrivateParent n) :=
  let addr := (Fintype.equivFin (Address n)).symm a
  ⟨addr.1,(entry s addr).2.1,(entry s addr).2.2⟩

def TestSpec (v : Fin n → Valuation) (p : Bool → Paid n m) (r : Fin n) (G : Fin n → Fin n → Prop)
    (marked : Bool → Fin n → Fin n → Prop) (s : Audited n) (b : Fin n → ℝ) (N q : ℝ) :=
  (∀ t i, GoodPair v (p t) r i (s.short t i) ∧ ∀ j, G i j → (p t).values i j ≤ (p t).values i ((p t).assignment i)+8*N*|val (s.short t i).1-val (s.short t i).2|) ∧
  (∀ t i, match s.fees t i with
    | none => ∀ j, G i j → marked t i j → (q/N^23)*b i ≤ (p t).values i ((p t).assignment i)-(p t).values i j
    | some w => GoodPair v (p t) r i w ∧ (q/N^35)*b i < |val w.1-val w.2|) ∧
  (∀ t i w, s.first t=some (i,w) → GoodPair v (p t) r i w ∧ (q/N^35)*b i < |val w.1-val w.2|)

def run (p : Bool → Paid n m) (s : Audited n) := observe (fun t => (p t).stock) (booked s)

theorem run_checked (v : Fin n → Valuation) (p : Bool → Paid n m) (r : Fin n) (G : Fin n → Fin n → Prop)
    (mark : Bool → Fin n → Fin n → Prop) (s : Audited n) (b : Fin n → ℝ) {N q : ℝ}
    (np : 0<N) (sound : ∀ t j, Sound v ((p t).stock j)) (survey : TestSpec v p r G mark s b N q) :
    Dialogue.Checked v (fun z => (∀ a i, z a i=amount (v i) ((p (booked s a).trial).stock) (booked s a).left-
      amount (v i) ((p (booked s a).trial).stock) (booked s a).right) ∧
      (∀ a, z a r=0 ∧ (booked s a).left.parent≠(booked s a).right.parent) ∧
      (∀ t i j, G i j → (p t).values i j ≤ (p t).values i ((p t).assignment i)+8*N*D z i) ∧
      ((∃ i, (q/N^35)*b i < D z i) ∨ (∀ t, s.first t=none) ∧
        ∀ t i j, G i j → mark t i j → (q/N^23)*b i ≤ (p t).values i ((p t).assignment i)-(p t).values i j))
      (size n*(n*4)) (run p s) := by
  obtain ⟨short,fees,first⟩ := survey
  apply (observe_checked v (fun t => (p t).stock) (booked s) sound).post
  intro z measured
  let e := Fintype.equivFin (Address n)
  have atIndex (a : Address n) : booked s (e a)=⟨a.1,(entry s a).2.1,(entry s a).2.2⟩ := by simp [booked,e]
  have certified (a : Address n) : GoodPair v (p a.1) r (entry s a).1 (entry s a).2 := by
    rcases a with ⟨t,i|i|_⟩
    · exact (short t i).1
    · cases h : s.fees t i with
      | none => simpa [entry,h] using (short t i).1
      | some w => simpa [entry,h] using (show GoodPair v (p t) r i w from (by have := fees t i; rw [h] at this; exact this.1))
    · cases h : s.first t with
      | none => simpa [entry,h] using (short t 0).1
      | some w => exact (by simpa [entry,h] using (first t w.1 w.2 h).1)
  have recorded (a : Address n) : z (e a) r=0 ∧ z (e a) (entry s a).1 = val (entry s a).2.1 - val (entry s a).2.2 := by
    obtain ⟨ga,gb,_,eq⟩ := certified a
    obtain ⟨al,ar⟩ := read_agrees v _ r _ _ ga
    obtain ⟨bl,br⟩ := read_agrees v _ r _ _ gb
    exact ⟨by simpa [measured,atIndex,al,bl,eq] using (sub_self (ref (entry s a).2.2)),by rw [measured,atIndex,ar,br]⟩
  have covered (a : Address n) : |val (entry s a).2.1-val (entry s a).2.2|≤D z (entry s a).1 := (recorded a).2 ▸ bounds z (e a) (entry s a).1
  refine ⟨measured,?_,?_,?_⟩
  · intro j; obtain ⟨a,rfl⟩ := e.surjective j; exact ⟨(recorded a).1,by rw [atIndex]; exact (certified a).2.2.1⟩
  · intro t i j ij
    have c : |val (s.short t i).1-val (s.short t i).2| ≤ D z i := covered ⟨t,.inl i⟩
    linarith [mul_le_mul_of_nonneg_left c (show 0≤8*N by positivity), (short t i).2 j ij]
  · by_cases large : ∃ i, (q/N^35)*b i<D z i
    · exact Or.inl large
    right; constructor
    · intro t; cases h : s.first t with
      | none => rfl
      | some w => have c := covered (t,Sum.inr (Sum.inr ())); simp [entry,h] at c
                  exact False.elim (large ⟨w.1,(first t w.1 w.2 h).2.trans_le c⟩)
    · intro t i j ij hit
      cases h : s.fees t i with
      | none => have ok := fees t i; rw [h] at ok; exact ok j ij hit
      | some w => have c := covered (t,Sum.inr (Sum.inl i)); simp [entry,h] at c
                  have ok := fees t i; rw [h] at ok
                  exact False.elim (large ⟨i,ok.2.trans_le c⟩)

end
end Cake.NearCubic.TrialList
