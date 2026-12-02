import Cake.SingleLog.RoundingPrepare
import Cake.NearCubic.Transport

/-! The mixed positive/null row interface. The original ledger determines which
buyers issue queries and their units. Geometry alone recovers every null buyer's
reading on every returned component, including those of payments made inside K. -/
namespace Cake.SingleLog.Preparation
open NearCubic NearCubic.Physical NearCubic.Rounding Finset
noncomputable section
variable {n k a c : ℕ}

/-- All row names and their units are computed from the recorded input ledger. -/
def rawBank (D : Fin a → Cell k) (i : Fin k) := ∑ z, (D z).mass i

def positiveSet (D : Fin a → Cell k) : Finset (Fin k) :=
  univ.filter (fun i => 0 < rawBank D i)

def rowName (D : Fin a → Cell k) : Fin (positiveSet D).card ↪ Fin k :=
  (positiveSet D).orderIsoOfFin rfl |>.toEquiv.toEmbedding.trans (Function.Embedding.subtype _)

theorem rowName_mem (D : Fin a → Cell k) (i : Fin (positiveSet D).card) : rowName D i ∈ positiveSet D :=
  ((positiveSet D).orderIsoOfFin rfl i).property

theorem names_exact (D : Fin a → Cell k) : positives (rowName D) = positiveSet D := by
  ext j
  constructor
  · intro h; obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h; exact rowName_mem D i
  · intro h
    let j' : ↥(positiveSet D) := ⟨j,h⟩
    obtain ⟨i,hi⟩ := ((positiveSet D).orderIsoOfFin rfl).surjective j'
    exact Finset.mem_image.mpr ⟨i,mem_univ _,congrArg Subtype.val hi⟩

def rowUnits (D : Fin a → Cell k) : Units (Fin (positiveSet D).card) where
  amount i := rawBank D (rowName D i)
  positive i := (Finset.mem_filter.mp (rowName_mem D i)).2

def localCell (name : Fin n ↪ Fin k) (u : Units (Fin n)) (z : Cell k) : Cell n :=
  ⟨z.interval, fun i => z.mass (name i) / u.amount i⟩

def restoreCell (name : Fin n ↪ Fin k) (u : Units (Fin n)) (z : Cell n) : Cell k :=
  ⟨z.interval, liftRow name (fun i => z.mass i * u.amount i)⟩

theorem local_sound (name : Fin n ↪ Fin k) (u : Units (Fin n)) (v : Fin k → Valuation)
    {z : Cell k} (h : Sound v [z]) : Sound (u.local name v) [localCell name u z] := by
  intro p m i; obtain rfl := List.mem_singleton.mp m
  change z.mass (name i)/u.amount i = z.interval.value (u.local name v i)
  rw [h z (by simp)]
  rw [show z.interval.value (u.local name v i) = (u.amount i)⁻¹*z.interval.value (v (name i)) from Valuation.withScale_mass _ _ _ _]
  rw [div_eq_mul_inv,mul_comm]

theorem local_normalized (D : Fin a → Cell k) (i : Fin (positiveSet D).card) :
    (∑ z, (localCell (rowName D) (rowUnits D) (D z)).mass i) = 1 := by
  change (∑ z, (D z).mass (rowName D i)/(rowUnits D).amount i) = 1
  rw [←Finset.sum_div]
  exact div_self (rowUnits D |>.positive i).ne'

theorem rawBank_null (D : Fin a → Cell k) {v : Fin k → Valuation} (sound : ∀ z, Sound v [D z])
    (j : Fin k) (hj : j ∉ positives (rowName D)) : rawBank D j = 0 := by
  rw [names_exact] at hj
  have nonpos : ¬0 < rawBank D j := fun h => hj (mem_filter.mpr ⟨mem_univ _,h⟩)
  apply le_antisymm (le_of_not_gt nonpos)
  apply sum_nonneg; intro z _; rw [sound z (D z) (by simp) j]; exact (v j).mass_nonneg ..

private theorem components_nonneg (v : Valuation) (C : List (Cell n)) : 0 ≤ (byValue v).cells C := by
  induction C with
  | nil => rfl
  | cons z t ih => exact add_nonneg (v.mass_nonneg ..) ih

private theorem component_zero_of_total (v : Valuation) (C : List (Cell n))
    (zero : (byValue v).cells C = 0) (z : Cell n) (h : z ∈ C) : z.interval.value v = 0 := by
  induction C with
  | nil => simp at h
  | cons p tail ih =>
    change p.interval.value v + (byValue v).cells tail = 0 at zero
    have nonneg : 0 ≤ p.interval.value v := v.mass_nonneg ..
    have lower := components_nonneg v tail
    rcases List.mem_cons.mp h with rfl | inside
    · linarith
    · exact ih (by linarith) inside

/-- Exact tiling by any local pieces extends the output ledger to *every* old
buyer. This uses the supplied full initial ledger and every legal local branch,
and asks no extra evaluations of excluded rows. -/
theorem restore_sound (D : Fin a → Cell k) (v : Fin k → Valuation) (sound : ∀ z, Sound v [D z])
    (pieces : Fin c → List (Cell (positiveSet D).card))
    (tiles : ∀ x, (∑ j, (atPoint x).cells (pieces j)) = ∑ z, (atPoint x).cells [D z])
    (records : ∀ j, Sound ((rowUnits D).local (rowName D) v) (pieces j)) :
    ∀ j, Sound v ((pieces j).map (restoreCell (rowName D) (rowUnits D))) := by
  let name := rowName D
  let u := rowUnits D
  let normalized := fun z => localCell name u (D z)
  let all := (List.ofFn pieces).flatten
  let initial := (List.ofFn fun z => [normalized z]).flatten
  have cover (x : ℝ) : (atPoint x).cells all = (atPoint x).cells initial := by
    rw [show all = _ from rfl,show initial = _ from rfl,(atPoint x).cells_collect,(atPoint x).cells_collect]
    exact tiles x
  have allValues (obs : Valuation) : (∑ j, (byValue obs).cells (pieces j)) =
      ∑ z, (D z).interval.value obs := by
    calc
      _ = (byValue obs).cells all := ((byValue obs).cells_collect pieces).symm
      _ = (byValue obs).cells initial := same_points_value all initial cover obs
      _ = ∑ z, (byValue obs).cells [normalized z] := (byValue obs).cells_collect _
      _ = _ := by
        apply Finset.sum_congr rfl; intro z _
        simp [Content.cells,Content.chart,byValue,normalized,localCell]
  intro j p hp i
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hp
  change liftRow name (fun i => z.mass i*u.amount i) i = z.interval.value (v i)
  by_cases positive : ∃ l, name l = i
  · obtain ⟨l,rfl⟩ := positive
    rw [liftRow_name,records j z hz l]
    rw [show z.interval.value (u.local name v l) = (u.amount l)⁻¹*z.interval.value (v (name l))
      from Valuation.withScale_mass ..]
    field_simp [(u.positive l).ne']
  · rw [liftRow,dif_neg positive]
    have outside : i ∉ positives name := by simpa [positives,Finset.mem_image] using positive
    have sumzero := rawBank_null D sound i outside
    have eq := allValues (v i)
    have bank (a) : (D a).interval.value (v i) = (D a).mass i := (sound a _ (by simp) i).symm
    simp_rw [bank] at eq
    have zero : (∑ j, (byValue (v i)).cells (pieces j)) = 0 := eq.trans sumzero
    have own := single_le_sum (s:=univ) (f:=fun j => (byValue (v i)).cells (pieces j))
      (fun l _ => components_nonneg _ _) (mem_univ j)
    exact (component_zero_of_total _ _ (le_antisymm (own.trans_eq zero) (components_nonneg _ _)) z hz).symm

/-- A null row is left in its original units when the fixed table is prepared. -/
def normalizedFixed (D : Fin a → Cell k) (fixed : Fin k → Fin k → ℝ) (i j : Fin k) : ℝ :=
  if 0 < rawBank D i then fixed i j / rawBank D i else fixed i j

theorem normalizedFixed_pos (D : Fin a → Cell k) (fixed : Fin k → Fin k → ℝ)
    (i : Fin (positiveSet D).card) (j : Fin k) :
    normalizedFixed D fixed (rowName D i) j = fixed (rowName D i) j/(rowUnits D).amount i :=
  if_pos ((rowUnits D).positive i)

theorem normalizedFixed_null (D : Fin a → Cell k) (fixed : Fin k → Fin k → ℝ)
    {i : Fin k} (hi : i ∉ positives (rowName D)) (j : Fin k) :
    normalizedFixed D fixed i j = fixed i j := by
  rw [names_exact] at hi
  exact if_neg fun h => hi (mem_filter.mpr ⟨mem_univ _,h⟩)

theorem restored_positive (name : Fin n ↪ Fin k) (u : Units (Fin n)) (C : List (Cell n)) (i : Fin n) :
    total (name i) (C.map (restoreCell name u)) = total i C * u.amount i := by
  induction C with
  | nil => simp [total]
  | cons p t ih =>
    change liftRow name (fun i => p.mass i*u.amount i) (name i) +
        total (name i) (t.map (restoreCell name u)) = (p.mass i+total i t)*u.amount i
    rw [liftRow_name,ih,add_mul]

theorem restored_null (name : Fin n ↪ Fin k) (u : Units (Fin n)) (C : List (Cell n))
    {i : Fin k} (hi : i ∉ positives name) : total i (C.map (restoreCell name u)) = 0 := by
  have no : ¬∃ l, name l = i := fun ⟨l,h⟩ => hi (mem_image.mpr ⟨l,mem_univ _,h⟩)
  induction C with
  | nil => rfl
  | cons p t ih =>
    change liftRow name (fun l => p.mass l*u.amount l) i + total i (t.map (restoreCell name u)) = 0
    rw [liftRow,dif_neg no,ih,zero_add]

theorem restored_content {A : Type*} [AddCommMonoid A] (w : Content A)
    (name : Fin n ↪ Fin k) (u : Units (Fin n)) (C : List (Cell n)) :
    w.cells (C.map (restoreCell name u)) = w.cells C := by
  simp [Content.cells,restoreCell,Function.comp_def]

end
end Cake.SingleLog.Preparation
