import Cake.Cubic.DrainPureCoupon
import Cake.Cubic.TrainingFeatureMeasurable

/-! Measurable selection and valuation of the actual sixteen-group
candidate blocks. A finite survivor pattern is handled as one Borel branch. -/

namespace Cake.Cubic.DrainReserve

open NearCubic NearCubic.Physical MeasureTheory Set
open scoped Classical
noncomputable section

variable {n r : ℕ} {G : Fin n → Type*}

abbrev ReserveStocks (G : Fin n → Type*) := ∀ h, G h → PricedGroup n
abbrev ReserveSeeds (n r : ℕ) := Fin n → Fin r → UnitPoint

structure ReserveCharts (n r : ℕ) where
  candidate : Fin n → Fin r → CouponCandidate n
  cleanup : List (PricedGroup n)
  bank : PricedGroup n

private def coordinates (x : ReserveCharts n r) :
    (Fin n → Fin r → CouponCandidate n) × (List (PricedGroup n) × PricedGroup n) :=
  (x.candidate, x.cleanup, x.bank)

instance : MeasurableSpace (ReserveCharts n r) := MeasurableSpace.comap coordinates inferInstance

theorem measurable_charts_candidate : Measurable (ReserveCharts.candidate : ReserveCharts n r → _) :=
  measurable_fst.comp (comap_measurable coordinates)

theorem measurable_charts_cleanup : Measurable (ReserveCharts.cleanup : ReserveCharts n r → _) :=
  measurable_snd.fst.comp (comap_measurable coordinates)

theorem measurable_charts_bank : Measurable (ReserveCharts.bank : ReserveCharts n r → _) :=
  measurable_snd.snd.comp (comap_measurable coordinates)

theorem measurable_charts_mk {P : Type*} [MeasurableSpace P]
    {candidate : P → Fin n → Fin r → CouponCandidate n} {cleanup : P → List (PricedGroup n)}
    {bank : P → PricedGroup n} (hc : Measurable candidate) (hu : Measurable cleanup) (hb : Measurable bank) :
    Measurable (fun p => ReserveCharts.mk (candidate p) (cleanup p) (bank p)) :=
  measurable_comap_iff.mpr (hc.prodMk (hu.prodMk hb))

theorem measurable_list_map_at {I X : Type*} [MeasurableSpace X] (ids : List I) :
    Measurable (fun f : I → X => ids.map f) := by
  induction ids with
  | nil => exact measurable_const
  | cons j ids ih =>
    exact measurable_list_cons.comp ((measurable_pi_apply j).prodMk ih)

theorem measurable_list_headD {X : Type*} [MeasurableSpace X] (d : X) :
    Measurable (fun xs : List X => xs.headD d) := by
  apply measurable_from_list
  intro k
  cases k with
  | zero => simpa only [List.ofFn_zero, List.headD_nil] using measurable_const
  | succ k => simpa only [List.ofFn_succ, List.headD_cons] using (measurable_pi_apply (0 : Fin (k+1)))

theorem measurable_list_tail {X : Type*} [MeasurableSpace X] : Measurable (List.tail : List X → List X) := by
  apply measurable_from_list
  intro k
  cases k with
  | zero => simpa only [List.ofFn_zero, List.tail_nil] using measurable_const
  | succ k =>
    simpa only [List.ofFn_succ, List.tail_cons, Function.comp_def] using
      (measurable_list_ofFn k).comp (measurable_pi_lambda _ fun j => measurable_pi_apply j.succ)

theorem measurable_list_getD_fixed {X : Type*} [MeasurableSpace X] (default : X) (j : ℕ) :
    Measurable (fun xs : List X => xs[j]?.getD default) := by
  apply measurable_from_list
  intro k
  by_cases fits : j < k
  · simpa only [List.getElem?_ofFn, dif_pos fits, Option.getD_some] using
      (measurable_pi_apply (⟨j, fits⟩ : Fin k) : Measurable (fun f : Fin k → X => f ⟨j, fits⟩))
  · simpa only [List.getElem?_ofFn, dif_neg fits, Option.getD_none] using
      (measurable_const : Measurable fun _ : Fin k → X => default)

/-- Reduce a joint calculation on a finite vector of chart lists to its
sections with fixed vectors of lengths. -/
theorem measurable_from_list_array_prod {X P Y : Type*} [MeasurableSpace X] [MeasurableSpace P]
    [MeasurableSpace Y] (fallback : X) {f : (Fin n → List X) × P → Y}
    (sections : ∀ size : Fin n → ℕ, Measurable (fun p : (∀ i, Fin (size i) → X) × P =>
      f (fun i => List.ofFn (p.1 i), p.2))) : Measurable f := by
  let shape (stocks : Fin n → List X) (i : Fin n) := (stocks i).length
  let array (size : Fin n → ℕ) (stocks : Fin n → List X) (i : Fin n) (j : Fin (size i)) :=
    (stocks i)[j.val]?.getD fallback
  have shapeMeas : Measurable shape := measurable_pi_lambda _ fun i =>
    measurable_list_length.comp (measurable_pi_apply i)
  have arrayMeas (size : Fin n → ℕ) : Measurable (array size) := measurable_pi_lambda _ fun i =>
    measurable_pi_lambda _ fun j => (measurable_list_getD_fixed fallback j.val).comp (measurable_pi_apply i)
  have dispatch : Measurable (fun p : (Fin n → ℕ) × ((Fin n → List X) × P) =>
      f (fun i => List.ofFn (array p.1 p.2.1 i), p.2.2)) :=
    measurable_from_prod_countable_right (fun size => (sections size).comp
      (((arrayMeas size).comp measurable_fst).prodMk measurable_snd))
  have reconstruct (stocks : Fin n → List X) : (fun i => List.ofFn (array (shape stocks) stocks i)) = stocks := by
    funext i
    apply List.ext_getElem (by simp [shape])
    intro v hl hr
    simp only [array, List.getElem_ofFn, List.getElem?_eq_getElem hr, Option.getD_some]
  convert dispatch.comp ((shapeMeas.comp measurable_fst).prodMk measurable_id) using 1
  funext p
  exact congrArg (fun stocks => f (stocks, p.2)) (reconstruct p.1).symm

def charts (live : ∀ h, Finset (G h)) (stock : ReserveStocks G) (start : ∀ h, Fin r → Start live h) : ReserveCharts n r where
  candidate h j := let groups := (DrainReserve.candidate live start h j).map (stock h)
    ((groups.headD [], groups.tail), remainingOutsideChart live stock start h j)
  cleanup := DrainReserve.cleanup live stock start
  bank := (List.ofFn (reserveChart live stock start)).flatten

theorem measurable_charts_fixed (live : ∀ h, Finset (G h)) (start : ∀ h, Fin r → Start live h) :
    Measurable (fun stock : ReserveStocks G => charts live stock start) := by
  have get (h : Fin n) (xs : List (G h)) : Measurable (fun stock : ReserveStocks G => xs.map (stock h)) :=
    (measurable_list_map_at xs).comp (measurable_pi_apply h)
  have getFlat (h : Fin n) (xs : List (G h)) : Measurable (fun stock : ReserveStocks G => xs.flatMap (stock h)) :=
    measurable_list_flatten.comp (get h xs)
  apply measurable_charts_mk
  · apply measurable_pi_lambda
    intro h
    apply measurable_pi_lambda
    intro j
    have ordered := get h (DrainReserve.candidate live start h j)
    have outside := getFlat h (remainingOutsideCandidate live start h j).toList
    exact (((measurable_list_headD []).comp ordered).prodMk (measurable_list_tail.comp ordered)).prodMk outside
  · exact measurable_list_flatten.comp ((measurable_list_ofFn n).comp (measurable_pi_lambda _ fun h =>
      get h ((live h) \ reserved live start h).toList))
  · exact measurable_list_flatten.comp ((measurable_list_ofFn n).comp (measurable_pi_lambda _ fun h =>
      getFlat h (reserved live start h).toList))

def drawStarts (live : ∀ h, Finset (G h)) (positive : ∀ h, 0 < (live h).card)
    (seed : ReserveSeeds n r) (h : Fin n) (j : Fin r) : Start live h :=
  letI : NeZero (order live h).length := ⟨Nat.ne_of_gt (by simpa [order] using positive h)⟩
  uniformTag (order live h).length (seed h j)

theorem measurable_drawStarts (live : ∀ h, Finset (G h)) (positive : ∀ h, 0 < (live h).card) :
    Measurable (drawStarts live positive (r := r)) := by
  apply measurable_pi_lambda
  intro h
  letI : NeZero (order live h).length := ⟨Nat.ne_of_gt (by simpa [order] using positive h)⟩
  exact measurable_pi_lambda _ fun j => (uniformTag_measurable (order live h).length).comp
    ((measurable_pi_apply j).comp (measurable_pi_apply h))

def seededCharts (live : ∀ h, Finset (G h)) (stock : ReserveStocks G) (seed : ReserveSeeds n r) : ReserveCharts n r :=
  if pos : ∀ h, 0 < (live h).card then charts live stock (drawStarts live pos seed)
  else ⟨fun _ _ => (([], []), []), [], []⟩

theorem measurable_seededCharts_fixed (live : ∀ h, Finset (G h)) :
    Measurable (fun p : ReserveStocks G × ReserveSeeds n r => seededCharts live p.1 p.2) := by
  classical
  by_cases pos : ∀ h, 0 < (live h).card
  · simp only [seededCharts, dif_pos pos]
    have chartDispatch : Measurable (fun p : (∀ h, Fin r → Start live h) × ReserveStocks G => charts live p.2 p.1) :=
      measurable_from_prod_countable_right (fun start => measurable_charts_fixed live start)
    exact chartDispatch.comp (((measurable_drawStarts live pos).comp measurable_snd).prodMk measurable_fst)
  · simp only [seededCharts, dif_neg pos]
    exact measurable_const

local instance liveSetSpace (X : Type*) : MeasurableSpace (Finset X) := ⊤
local instance liveSetSingleton (X : Type*) : MeasurableSingletonClass (Finset X) := ⟨fun _ => trivial⟩

theorem measurable_seededCharts [∀ h, Fintype (G h)] :
    Measurable (fun p : (∀ h, Finset (G h)) × (ReserveStocks G × ReserveSeeds n r) => seededCharts p.1 p.2.1 p.2.2) :=
  measurable_from_prod_countable_right measurable_seededCharts_fixed

def activeNames (size : Fin n → ℕ) (live : Fin n → Finset ℕ) (h : Fin n) : Finset (Fin (size h)) :=
  Finset.univ.filter fun j => j.val ∈ live h

theorem activeNames_image (size : Fin n → ℕ) (live : ∀ h, Finset (Fin (size h))) :
    activeNames size (fun h => (live h).image Fin.val) = live := by
  funext h
  ext j
  simp only [activeNames, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
  constructor
  · rintro ⟨i, belongs, same⟩
    exact (Fin.ext same) ▸ belongs
  · intro belongs
    exact ⟨j, belongs, rfl⟩

def seededChartsFromLists (stock : Fin n → List (PricedGroup n)) (live : Fin n → Finset ℕ)
    (seed : ReserveSeeds n r) : ReserveCharts n r :=
  seededCharts (activeNames (fun h => (stock h).length) live) (fun h => (stock h).get) seed

theorem measurable_seededChartsFromLists :
    Measurable (fun p : (Fin n → List (PricedGroup n)) × ((Fin n → Finset ℕ) × ReserveSeeds n r) =>
      seededChartsFromLists p.1 p.2.1 p.2.2) := by
  apply measurable_from_list_array_prod []
  intro size
  have names : Measurable (activeNames size) := measurable_of_countable _
  have go := (measurable_seededCharts (G := fun h => Fin (size h)) (r := r)).comp
    ((names.comp measurable_snd.fst).prodMk (measurable_fst.prodMk measurable_snd.snd))
  have castStocks (stock : Fin n → List (PricedGroup n)) (live : Fin n → Finset ℕ) (seed : ReserveSeeds n r)
      (len : (fun h => (stock h).length) = size) : seededChartsFromLists stock live seed =
        seededCharts (activeNames size live) (fun h (j : Fin (size h)) => (stock h).get (j.cast (congr_fun len h).symm)) seed := by
    subst size
    rfl
  have eq (p : (∀ h, Fin (size h) → PricedGroup n) × ((Fin n → Finset ℕ) × ReserveSeeds n r)) :
      seededChartsFromLists (fun h => List.ofFn (p.1 h)) p.2.1 p.2.2 =
        seededCharts (activeNames size p.2.1) p.1 p.2.2 := by
    rw [castStocks (fun h => List.ofFn (p.1 h)) p.2.1 p.2.2 (funext fun _ => List.length_ofFn)]
    congr 1
    funext h j
    simp
  simp_rw [eq]
  exact go

theorem seededChartsFromLists_encoded (stock : Fin n → List (PricedGroup n))
    (live : ∀ h, Finset (Fin (stock h).length)) (seed : ReserveSeeds n r) :
    seededChartsFromLists stock (fun h => (live h).image Fin.val) seed =
      seededCharts live (fun h => (stock h).get) seed := by
  simp only [seededChartsFromLists, activeNames_image]

end
end Cake.Cubic.DrainReserve
