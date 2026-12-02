import Cake.NearCubic.ExchangeThreshold
import Mathlib.Data.Nat.Log

/-! The weighted-median search of §3. Within a row only the known target
order is used to select its middle mark. The global pivot and the discarded
sets use only those selected mark positions. -/
namespace Cake.NearCubic.Slots
open Finset
noncomputable section
open Classical

variable {A : Type*}

/-- A finite weighted list, represented by its distinct occurrence IDs, has a
pivot with at least half the occurrences on either weak side. -/
theorem median_exists (T : Finset A) (key : A → ℝ) (pos : T.Nonempty) :
    ∃ p ∈ T, T.card ≤ 2*(T.filter fun x => key x ≤ key p).card ∧
      T.card ≤ 2*(T.filter fun x => key p ≤ key x).card := by
  classical
  let below (x : A) := T.filter fun y => key y ≤ key x
  let candidates := T.filter fun x => T.card ≤ 2*(below x).card
  obtain ⟨last,hl,cap⟩ := exists_max_image T key pos
  have all : below last = T := filter_true_of_mem cap
  have can : last ∈ candidates := mem_filter.mpr ⟨hl,by rw [all]; omega⟩
  obtain ⟨p,hp,first⟩ := exists_min_image candidates key ⟨_,can⟩
  let left := T.filter fun x => key x < key p
  have small : 2*left.card ≤ T.card := by
    by_cases hn : left.Nonempty
    · obtain ⟨q,hq,maxq⟩ := exists_max_image left key hn
      have qlt := (mem_filter.mp hq).2
      have same : below q = left := by
        ext a
        simp only [below,left,mem_filter]
        constructor
        · rintro ⟨ha,le⟩; exact ⟨ha,le.trans_lt qlt⟩
        · rintro ⟨ha,le⟩; exact ⟨ha,maxq a (mem_filter.mpr ⟨ha,le⟩)⟩
      by_contra! many
      have hqc : q ∈ candidates := mem_filter.mpr ⟨(mem_filter.mp hq).1,same ▸ many.le⟩
      exact (not_lt_of_ge (first _ hqc)) qlt
    · have hz := not_nonempty_iff_eq_empty.mp hn; simp [hz]
  have partition := card_filter_add_card_filter_not (s := T) (fun x => key x < key p)
  simp only [not_lt] at partition
  exact ⟨p,(mem_filter.mp hp).1,(mem_filter.mp hp).2,by dsimp [left] at small; omega⟩

/-- Counts in a union of owner fibers. The local hypothesis needs to be
verified only for owners whose middle mark lies on the chosen pivot side. -/
private theorem half_middle {I : Type*} [Fintype I] [DecidableEq I]
    (T : Finset A) (owner : A → I) (side : I → Prop) (cut : A → Prop)
    (localHalf : ∀ i, side i → (T.filter fun a => owner a = i).card ≤
      2*((T.filter fun a => owner a = i).filter cut).card) :
    (T.filter fun a => side (owner a)).card ≤ 2*(T.filter fun a => side (owner a) ∧ cut a).card := by
  classical
  let B := T.filter fun a => side (owner a)
  let D := T.filter fun a => side (owner a) ∧ cut a
  have sums (X : Finset A) : X.card = ∑ i : I, (X.filter fun a => owner a = i).card :=
    card_eq_sum_card_fiberwise (fun x _ => mem_univ (owner x))
  rw [← show B.card = (T.filter fun a => side (owner a)).card from rfl,
      ← show D.card = (T.filter fun a => side (owner a) ∧ cut a).card from rfl,sums B,sums D,mul_sum]
  apply sum_le_sum
  intro i _
  have bset : B.filter (fun a => owner a = i) = if side i then T.filter (fun a => owner a = i) else ∅ := by
    ext a; by_cases hi : owner a = i <;> by_cases hs : side i <;> simp [B,hi,hs]
  have dset : D.filter (fun a => owner a = i) =
      if side i then (T.filter fun a => owner a = i).filter cut else ∅ := by
    ext a; by_cases hi : owner a = i <;> by_cases hs : side i <;> simp [D,hi,hs]
  by_cases hs : side i
  · simpa [bset,dset,hs] using localHalf i hs
  · simp [bset,dset,hs]

/-- This middle-mark selector depends only on known keys and owner IDs. -/
def rowMedians {I : Type*} [DecidableEq I] (T : Finset A) (owner : A → I) (key : A → ℝ)
    (pos : T.Nonempty) (i : I) : A :=
  let row := T.filter fun a => owner a = i
  if h : row.Nonempty then (median_exists row key h).choose else pos.choose

/-- The pivot ID is selected from the already-read middle marks. -/
def weightedPivot {I : Type*} (T : Finset A) (owner : A → I) (pos : T.Nonempty)
    (middleReadings : I → ℝ) : A :=
  (median_exists T (fun a => middleReadings (owner a)) pos).choose

/-- One weighted pivot round. `key` is the known target order and `atMark`
an arbitrary completion of all scalar cut replies consistent with the currently
read row middle marks. All the sets counted on the left use the transcript
alone. The final assertion places every discarded point on the correct side. -/
theorem weighted_pivot {I : Type*} [Fintype I] [DecidableEq I]
    (T : Finset A) (owner : A → I) (key atMark : A → ℝ) (pos : T.Nonempty)
    (seen : I → ℝ) (middle : ∀ i, (T.filter fun a => owner a = i).Nonempty →
      seen i = atMark (rowMedians T owner key pos i))
    (ordered : ∀ a ∈ T, ∀ b ∈ T, owner a = owner b → key a ≤ key b → atMark a ≤ atMark b) :
    let mid := rowMedians T owner key pos
    ∃ p ∈ T, p = weightedPivot T owner pos seen ∧ (∀ side : Bool,
      let cut := fun a => if side then
        seen (owner a) ≤ seen (owner p) ∧ key a ≤ key (mid (owner a))
      else seen (owner p) ≤ seen (owner a) ∧ key (mid (owner a)) ≤ key a
      T.card ≤ 4*(T.filter cut).card ∧
      ∀ a ∈ T, cut a → (if side then atMark a ≤ seen (owner p)
                                  else seen (owner p) ≤ atMark a)) := by
  classical
  let mid := rowMedians T owner key pos
  let row := fun i => T.filter fun a => owner a = i
  have hub {i} (h : (row i).Nonempty) : mid i ∈ row i ∧
      (row i).card ≤ 2*((row i).filter fun a => key a ≤ key (mid i)).card ∧
      (row i).card ≤ 2*((row i).filter fun a => key (mid i) ≤ key a).card := by
    change (T.filter fun a => owner a = i).Nonempty at h
    simpa only [mid,row,rowMedians,dif_pos h] using (median_exists (row i) key h).choose_spec
  let p := weightedPivot T owner pos seen
  obtain ⟨hp,le,ge⟩ := (median_exists T (fun a => seen (owner a)) pos).choose_spec
  change T.card ≤ 2*(T.filter fun a => seen (owner a) ≤ seen (owner p)).card at le
  change T.card ≤ 2*(T.filter fun a => seen (owner p) ≤ seen (owner a)).card at ge
  refine ⟨p,hp,rfl,?_⟩
  intro side
  cases side with
  | false =>
    let s := fun i => seen (owner p) ≤ seen i
    let c := fun a => key (mid (owner a)) ≤ key a
    have localHalf (i) (_ : s i) : (row i).card ≤ 2*((row i).filter c).card := by
      by_cases hn : (row i).Nonempty
      · have eq : (row i).filter c = (row i).filter fun a => key (mid i) ≤ key a := by
          apply filter_congr; intro a ha; simp [c,(mem_filter.mp ha).2]
        rw [eq]; exact (hub hn).2.2
      · simp [not_nonempty_iff_eq_empty.mp hn]
    have count := half_middle T owner s c localHalf
    refine ⟨by change T.card ≤ 4*(T.filter fun a => s (owner a) ∧ c a).card; dsimp [s] at count ⊢; omega,?_⟩
    intro a ha h
    have hn : (row (owner a)).Nonempty := ⟨a,mem_filter.mpr ⟨ha,rfl⟩⟩
    have mem := mem_filter.mp (hub hn).1
    exact h.1.trans ((middle _ hn).le.trans (ordered _ mem.1 _ ha mem.2 h.2))
  | true =>
    let s := fun i => seen i ≤ seen (owner p)
    let c := fun a => key a ≤ key (mid (owner a))
    have localHalf (i) (_ : s i) : (row i).card ≤ 2*((row i).filter c).card := by
      by_cases hn : (row i).Nonempty
      · have eq : (row i).filter c = (row i).filter fun a => key a ≤ key (mid i) := by
          apply filter_congr; intro a ha; simp [c,(mem_filter.mp ha).2]
        rw [eq]; exact (hub hn).2.1
      · simp [not_nonempty_iff_eq_empty.mp hn]
    have count := half_middle T owner s c localHalf
    refine ⟨by change T.card ≤ 4*(T.filter fun a => s (owner a) ∧ c a).card; dsimp [s] at count ⊢; omega,?_⟩
    intro a ha h
    have hn : (row (owner a)).Nonempty := ⟨a,mem_filter.mpr ⟨ha,rfl⟩⟩
    have mem := mem_filter.mp (hub hn).1
    exact (ordered _ ha _ mem.1 mem.2.symm h.2).trans ((middle _ hn).symm.le.trans h.1)

/-- A failed test places every genuine threshold strictly on the other side.
The conclusions hold simultaneously for every legal completion of unknown
marks. -/
theorem locate_side {S I : Type*} [DecidableEq S] (d : I → S → S → ℝ)
    {q : ℝ} (hq : 0 ≤ q) (b : I → ℝ → ℝ) (mon : ∀ i, Monotone (b i))
    {r : ℕ} {pivot answer : ℝ}
    (ws : ∃ P, Pairing (Weak d (fun i => b i answer) q) P ∧ r ≤ P.card)
    (ss : ∀ P, Pairing (Strict d (fun i => b i answer) q) P → P.card < r) :
    ((∃ P, Pairing (Strict d (fun i => b i pivot) q) P ∧ r ≤ P.card) → pivot < answer) ∧
    ((∀ P, Pairing (Weak d (fun i => b i pivot) q) P → P.card < r) → answer < pivot) := by
  constructor
  · rintro ⟨P,hP,sz⟩
    by_contra! le
    have old := hP.mono (T := Strict d (fun i => b i answer) q) (by
      rintro x y ⟨i,pos,h⟩; exact ⟨i,pos,(mul_le_mul_of_nonneg_left (mon i le) hq).trans_lt h⟩)
    exact (not_lt_of_ge sz) (ss P old)
  · intro none
    by_contra! le
    obtain ⟨P,hw,sz⟩ := ws
    have old := hw.mono (T := Weak d (fun i => b i pivot) q) (by
      rintro x y ⟨i,pos,h⟩; exact ⟨i,pos,(mul_le_mul_of_nonneg_left (mon i le) hq).trans h⟩)
    exact (not_lt_of_ge sz) (none P old)

/-- A failed round keeps all witness IDs and at most three quarters of the
candidate population. -/
theorem shrink_candidates (T : Finset A) (discard witness : A → Prop)
    (cost : T.card ≤ 4*(T.filter discard).card)
    (safe : ∀ x ∈ T, discard x → ¬witness x) :
    let next := T.filter fun a => ¬discard a
    4*next.card ≤ 3*T.card ∧ ∀ a ∈ T, witness a → a ∈ next := by
  have h := card_filter_add_card_filter_not (s := T) discard
  exact ⟨by omega,fun a ha w => mem_filter.mpr ⟨ha,fun d => safe a ha d w⟩⟩

/-- Three unsuccessful weighted rounds at least halve the population. Thus
with `m` initial candidates, there are fewer than `3(log₂ m+1)` failing
rounds. Each round queries at most one median and one evaluation per row. -/
theorem logarithmic_rounds (size : ℕ → ℕ) {d : ℕ} (live : ∀ i ≤ d, 0 < size i)
    (fall : ∀ i < d, 4*size (i+1) ≤ 3*size i) :
    d < 3*((size 0).log2+1) := by
  have halve (j : ℕ) (h : 3*j+3 ≤ d) : 2*size (3*(j+1)) ≤ size (3*j) := by
    have h0 := fall (3*j) (by omega)
    have h1 := fall (3*j+1) (by omega)
    rw [show 3*j+1+1=3*j+2 by omega] at h1
    have h2 := fall (3*j+2) (by omega)
    have eq : 3*(j+1) = 3*j+2+1 := by omega
    rw [eq]; omega
  have exp (m : ℕ) (h : 3*m ≤ d) : 2^m * size (3*m) ≤ size 0 := by
    induction m with
    | zero => simp
    | succ m ih =>
      have hm := halve m (by omega)
      have hi := ih (by omega)
      calc 2^(m+1)*size (3*(m+1)) = 2^m * (2*size (3*(m+1))) := by rw [pow_succ,mul_assoc]
           _ ≤ 2^m * size (3*m) := Nat.mul_le_mul_left _ hm
           _ ≤ _ := hi
  by_contra! many
  let m := (size 0).log2+1
  have cap := exp m many
  have ge : 1 ≤ size (3*m) := live _ many
  have gt : size 0 < 2^m := Nat.lt_log2_self
  have le : 2^m ≤ 2^m * size (3*m) := by simpa using (Nat.mul_le_mul_left (2^m) ge)
  omega

end
end Cake.NearCubic.Slots
