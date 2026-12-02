import Cake.NearCubic.FundedTrial
import Cake.NearCubic.StagePrecheck

/-! The preliminary simultaneous calibration in Section 4.4. The queried
physical cuts survive in the ledger even when the temporary trials are
later discarded. -/
namespace Cake.NearCubic.Calibration
open Physical Withdrawals Fine Matching Stage
noncomputable section
variable {n : ℕ} [NeZero n]

structure Layer (n : ℕ) where
  anchor : Outcome n
  piece : Fin n → Outcome n

def single (W : Fin n → List (Cell n)) (home : Fin n) (b : Fin n → ℝ) : Dialogue (Fin n) (Option (Layer n)) :=
  let A := Finset.univ.filter fun i => 0<b i
  (layer A b (W home) W).bind fun data => match data with
  | none => .ret none
  | some (Z,Q) => .ret (some ⟨Z,fun j => if j=home then Z else (Q j).getD Z⟩)

structure ValidLayer (v : Fin n → Valuation) (W : Fin n → List (Cell n)) (home : Fin n)
    (b : Fin n → ℝ) (out : Layer n) : Prop where
  charts : ∀ j, Boundary v (W j) (out.piece j).position ((out.piece j).left,(out.piece j).right)
  atHome : out.piece home=out.anchor
  cover : ∀ i, b i ≤ total i out.anchor.left
  pivot : total out.anchor.buyer out.anchor.left = b out.anchor.buyer
  witness : ∀ j, ∃ i, total i (out.piece j).left=total i out.anchor.left

omit [NeZero n] in
private theorem nonneg (v : Fin n → Valuation) (X : List (Cell n)) (sound : Sound v X) (i : Fin n) :
    0 ≤ total i X := by
  apply List.sum_nonneg; intro u hu; obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hu
  rw [sound c hc i]; exact (v i).mass_nonneg ..

theorem single_checked (v : Fin n → Valuation) (W : Fin n → List (Cell n)) (home : Fin n) (b : Fin n → ℝ)
    (ledgers : ∀ j, Sound v (W j)) (present : ∃ i, 0<b i) (fits : ∀ i j, b i ≤ total i (W j)) :
    Dialogue.Checked v (fun out => ∃ l, out=some l ∧ ValidLayer v W home b l) ((n+n)+n*(n+n)) (single W home b) := by
  let A := Finset.univ.filter (fun i => 0<b i)
  have mem (i : Fin n) : i ∈ A ↔ 0<b i := by simp [A]
  have ne : A.Nonempty := by obtain ⟨i,hi⟩ := present; exact ⟨i,(mem i).mpr hi⟩
  apply (layer_checked v A b (W home) W (ledgers _) ledgers ne (fun i hi => ((mem i).mp hi).le)
    (fun i _ => fits i _) (fun i _ => fits i)).bind (n:=0)
  rintro _ ⟨Z,Q,rfl,z,high,pieces⟩
  let l : Layer n := ⟨Z, fun j => if j=home then Z else (Q j).getD Z⟩
  have Lhome : l.piece home = l.anchor := by simp [l]
  apply Dialogue.Checked.ret
  refine ⟨l,rfl,?_,Lhome,?_,z.2.2.1,?_⟩
  · intro j; by_cases hj : j=home
    · subst j; simpa [l] using z.2.1
    · obtain ⟨o,eq,raw,_⟩ := pieces j; simpa [l,hj,eq] using raw.2.1
  · intro i; by_cases yes : 0<b i
    · exact high i ((mem i).mpr yes)
    · exact (le_of_not_gt yes).trans (nonneg v _ z.2.1.1 i)
  · intro j; by_cases hj : j=home
    · exact ⟨Z.buyer,by rw [hj,Lhome]⟩
    · obtain ⟨o,eq,_,_,_,paid⟩ := pieces j; exact ⟨o.buyer,by simpa [l,hj,eq] using paid⟩

def double (W : Bool → Fin n → List (Cell n)) (home : Fin n) (b : Fin n → ℝ) :=
  (single (W false) home b).bind fun L => (single (W true) home b).bind fun R => .ret (L,R)

theorem double_checked (v : Fin n → Valuation) (W : Bool → Fin n → List (Cell n)) (home : Fin n) (b : Fin n → ℝ)
    (ledgers : ∀ s j, Sound v (W s j)) (present : ∃ i, 0<b i) (fits : ∀ s i j, b i ≤ total i (W s j)) :
    let k := ((n+n)+n*(n+n))
    Dialogue.Checked v (fun out => ∃ L : Bool → Layer n, out=(some (L false),some (L true)) ∧ ∀ s, ValidLayer v (W s) home b (L s))
      (k+k) (double W home b) := by
  apply (single_checked v (W false) home b (ledgers _) present (fits _)).bind
  rintro _ ⟨l,rfl,hl⟩
  apply (single_checked v (W true) home b (ledgers _) present (fits _)).bind (n:=0)
  rintro _ ⟨r,rfl,hr⟩; apply Dialogue.Checked.ret
  exact ⟨(fun s => if s then r else l),rfl,fun s => by cases s <;> assumption⟩

abbrev ID (n : ℕ) := Option (Bool × Fin n)

def chart (b : Fin n → ℝ) (L : Bool → Layer n) (i : Fin n) : ID n → ℝ
  | none => b i
  | some (s,j) => total i ((L s).piece j).left

def reserve (b : Fin n → ℝ) (L : Bool → Layer n) (i : Fin n) :=
  b i+(∑ j, total i ((L false).piece j).left)+(∑ j, total i ((L true).piece j).left)

omit [NeZero n] in
/-- The physical equality witnesses certify tiny absolute sizes on every
chart, unless a recorded chart already separates two original-unit rows. -/
theorem coarse (v : Fin n → Valuation) (W : Bool → Fin n → List (Cell n)) (home : Fin n)
    (b : Fin n → ℝ) (L : Bool → Layer n) (valid : ∀ s, ValidLayer v (W s) home b (L s))
    {u : ℝ} (_u0 : 0 ≤ u) (small : ∀ i, b i ≤ 2*u) :
    (∃ c : ID n, ∃ i j, u < chart b L i c-chart b L j c) ∨
    (∀ t i, total i (L t).anchor.left ≤ 3*u) ∧ ∀ t i j, total i ((L t).piece j).left ≤ 4*u := by
  by_cases yes : ∃ c : ID n, ∃ i j, u < chart b L i c-chart b L j c
  · exact Or.inl yes
  · right
    have bounds (c : ID n) (i j : Fin n) : chart b L i c-chart b L j c ≤ u := le_of_not_gt fun h => yes ⟨c,i,j,h⟩
    have anchors (t : Bool) (i : Fin n) : total i (L t).anchor.left ≤ 3*u := by
      have h := bounds (some (t,home)) i (L t).anchor.buyer
      simp only [chart,(valid t).atHome,(valid t).pivot] at h; linarith [small (L t).anchor.buyer]
    refine ⟨anchors,?_⟩
    intro t i j; obtain ⟨h,eq⟩ := (valid t).witness j
    have comp := bounds (some (t,j)) i h; simp only [chart,eq] at comp; linarith [anchors t h]

omit [NeZero n] in
theorem component (v : Fin n → Valuation) (W : Bool → Fin n → List (Cell n)) (home : Fin n)
    (b : Fin n → ℝ) (L : Bool → Layer n) (valid : ∀ s, ValidLayer v (W s) home b (L s))
    (b0 : ∀ i, 0 ≤ b i) (i : Fin n) (c : ID n) : 0 ≤ chart b L i c ∧ chart b L i c ≤ reserve b L i := by
  have mass (s : Bool) (j : Fin n) := nonneg v _ ((valid s).charts j).1 i
  have sm (s : Bool) := Finset.sum_nonneg (s:=Finset.univ) (fun j _ => mass s j)
  cases c with
  | none => exact ⟨b0 i,by dsimp [reserve,chart]; linarith [sm false,sm true]⟩
  | some c => obtain ⟨t,j⟩ := c
              have z := Finset.single_le_sum (fun j (_ : j ∈ (Finset.univ : Finset (Fin n))) => mass t j) (Finset.mem_univ j)
              exact ⟨mass _ _,by cases t <;> dsimp [reserve,chart] at * <;> linarith [b0 i,sm false,sm true]⟩

/-- (P7) on actual cut charts. Any failure of the conclusion yields a
specified recorded chart with an inverse-polynomial range in C units. -/
theorem relative (v : Fin n → Valuation) (W : Bool → Fin n → List (Cell n)) (home : Fin n)
    (b : Fin n → ℝ) (L : Bool → Layer n) (valid : ∀ s, ValidLayer v (W s) home b (L s))
    (b0 : ∀ i, 0≤b i) (pos : ∀ i, 0<reserve b L i) {N : ℝ} (nk : N=1000*(n:ℝ)) (hk : 2 ≤ (n:ℝ)) :
    (∃ c : ID n, ∃ low high, 1/N^30 ≤ chart b L high c/reserve b L high-chart b L low c/reserve b L low) ∨
    (∀ i, 0<b i ∧ reserve b L i ≤ 4*(n:ℝ)*b i ∧ ∀ t, b i ≤ total i (L t).anchor.left ∧ total i (L t).anchor.left ≤ reserve b L i) := by
  by_cases off : ∃ c : ID n, ∃ low high, 1/N^30 ≤ chart b L high c/reserve b L high-chart b L low c/reserve b L low
  · exact Or.inl off
  · right
    let C := reserve b L
    let b' := fun i => b i / C i
    let Q := fun t j i => total i ((L t).piece j).left/C i
    let Z := fun t i => total i (L t).anchor.left/C i
    have near (c : ID n) (i j : Fin n) : |chart b L i c/C i-chart b L j c/C j| ≤ 1/N^30 := by
      apply abs_le.mpr; constructor
      · have h : chart b L j c/C j-chart b L i c/C i < 1/N^30 := lt_of_not_ge fun l => off ⟨c,i,j,l⟩; linarith
      · exact (lt_of_not_ge fun l => off ⟨c,j,i,l⟩).le
    have zhome (t : Bool) (i : Fin n) : chart b L i (some (t,home))=total i (L t).anchor.left := by simp [chart,(valid t).atHome]
    have zcap (t : Bool) (i : Fin n) : total i (L t).anchor.left ≤ C i := by rw [←zhome t i]; exact (component v W home b L valid b0 i _).2
    have ratios := calibration b' Z Q (by simpa using hk) (by simpa using nk)
      (fun i => div_nonneg (b0 i) (pos i).le) (fun t i => div_le_div_of_nonneg_right ((valid t).cover i) (pos i).le)
      (fun t => ⟨_,by dsimp [b',Z]; rw [(valid t).pivot]⟩) (fun t j => by obtain ⟨i,w⟩ := (valid t).witness j; exact ⟨i,by dsimp [Q,Z]; rw [w]⟩)
      (near none) (fun t i j => by simpa [zhome,Z] using near (some (t,home)) i j) (fun t j => near (some (t,j)))
      (fun i => by dsimp [Q,b']; rw [←Finset.sum_div,←Finset.sum_div,←add_div,←add_div]; exact div_self (pos i).ne')
      (fun t i => (div_le_one (pos i)).mpr (zcap t i))
    intro i; obtain ⟨pb,cap,_⟩ := ratios i
    have one : C i ≤ 4*(n:ℝ)*b i := by
      change 1 ≤ 4*(Fintype.card (Fin n):ℝ)*(b i/C i) at cap
      simp only [Fintype.card_fin] at cap; rw [mul_div_assoc'] at cap
      simpa using (le_div_iff₀ (pos i)).mp cap
    exact ⟨by by_contra! no; exact (not_lt_of_ge (div_nonpos_of_nonpos_of_nonneg no (pos i).le)) pb,one,fun t => ⟨(valid t).cover i,zcap t i⟩⟩

end
end Cake.NearCubic.Calibration
