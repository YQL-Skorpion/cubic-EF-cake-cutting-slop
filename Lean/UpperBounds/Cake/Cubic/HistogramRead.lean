import Cake.Cubic.CertificateParents
import Cake.Cubic.CompactTrialIrregularMeasurable
import Cake.Cubic.DrainCouponFeasible
import Cake.Cubic.SplitTrialHistogram
import Cake.Cubic.MarketMeasurableEpoch
import Cake.Cubic.DrainReserveBorel

/-! Measurable construction of the real histogram from the initial
cached bank. Returning a fixed array adds no oracle calls. -/

namespace Cake.Cubic

open NearCubic NearCubic.Physical NearCubic.Dialogue Market MeasureTheory Set Finset
open scoped Classical BigOperators
noncomputable section

variable {n q : ℕ}

theorem cutReferenceParents_feasible (v : Fin n → Valuation) (ref : Fin n) (width : ℝ)
    (cuts : ℕ) (C : List (Cell n)) (sound : Sound v C) (nonneg : 0 ≤ width)
    (full : total ref C = (cuts+1 : ℕ) * width) :
    Dialogue.Feasible v (cutReferenceParents ref width cuts C) := by
  induction cuts generalizing C with
  | zero => exact .ret _
  | succ m ih =>
    have fits : width ≤ total ref C := by
      rw [full]
      have count : (1 : ℝ) ≤ (m+1+1 : ℕ) := by exact_mod_cast (show 1 ≤ m+1+1 by omega)
      simpa only [one_mul] using mul_le_mul_of_nonneg_right count nonneg
    unfold cutReferenceParents
    apply (chartSplit_feasible v ref C sound width nonneg fits).bind_checked
      (split_checked v ref width C sound nonneg fits)
    rintro ⟨L,R⟩ post
    have rest : total ref R = (m+1 : ℕ) * width := by
      have left := post.2.2.2.1
      have joined := post.2.2.2.2 ref
      simp only at left joined
      push_cast at full ⊢
      linarith
    exact (ih R post.2.1 rest).bind_all _ (fun _ => .ret _)

abbrev ParentArray (n q : ℕ) := Fin q → List (Cell n)

def parentArray (parts : List (List (Cell n))) : ParentArray n q :=
  fun j => parts[j.val]?.getD []

theorem measurable_parentArray : Measurable (parentArray (n := n) (q := q)) :=
  measurable_pi_lambda _ fun j => DrainReserve.measurable_list_getD_fixed [] j.val

def parentTable (parts : ParentArray n q) : Option (ChartTable n (Fin q)) :=
  if h : (∀ i, 0 < ∑ j, total i (parts j)) ∧ (∀ i j, 0 ≤ total i (parts j)) then
    some ⟨parts, h.1, h.2⟩
  else none

theorem measurable_parentTable : Measurable (parentTable (n := n) (q := q)) := by
  let good : Set (ParentArray n q) := {parts | (∀ i, 0 < ∑ j, total i (parts j)) ∧
    (∀ i j, 0 ≤ total i (parts j))}
  have values (i : Fin n) (j : Fin q) : Measurable (fun p : ParentArray n q => total i (p j)) :=
    (measurable_chart_total i).comp (measurable_pi_apply j)
  have pos : MeasurableSet {p : ParentArray n q | ∀ i, 0 < ∑ j, total i (p j)} := by
    rw [show {p : ParentArray n q | ∀ i, 0 < ∑ j, total i (p j)} =
      ⋂ i, {p : ParentArray n q | 0 < ∑ j, total i (p j)} from Set.setOf_forall _]
    exact MeasurableSet.iInter fun i => measurableSet_lt measurable_const
      (Finset.measurable_sum _ (fun j _ => values i j))
  have nonneg : MeasurableSet {p : ParentArray n q | ∀ i j, 0 ≤ total i (p j)} := by
    rw [Set.setOf_forall]
    exact MeasurableSet.iInter fun i => by
      rw [Set.setOf_forall]
      exact MeasurableSet.iInter fun j => measurableSet_le measurable_const (values i j)
  have goodMeas : MeasurableSet good := pos.inter nonneg
  have mk : Measurable (fun p : good => (⟨p.1,p.2.1,p.2.2⟩ : ChartTable n (Fin q))) :=
    measurable_comap_iff.mpr measurable_subtype_coe
  have extended : Measurable (fun p : ParentArray n q =>
      if h : p ∈ good then some (⟨p,h.1,h.2⟩ : ChartTable n (Fin q)) else none) :=
    (measurable_option_some.comp mk).dite measurable_const goodMeas
  exact extended

def readHistogram (ref : Fin n) (q : ℕ) (C : List (Cell n)) :
    Dialogue (Fin n) (Option (ChartTable n (Fin q))) :=
  (cutReferenceParents ref (total ref C/q) (q-1) C).bind fun p => .ret (parentTable (parentArray p))

theorem borel_readHistogram (ref : Fin n) (q : ℕ) : BorelFamily (readHistogram ref q) :=
  ((borel_cutReferenceParents ref (q-1)).comp
    (measurable_id.prodMk ((measurable_chart_total ref).div measurable_const))).bind
      (BorelFamily.ret (measurable_parentTable.comp (measurable_parentArray.comp measurable_snd)))

theorem readHistogram_feasible (v : Fin n → Valuation) (ref : Fin n) (q : ℕ) (qpos : 0 < q)
    (C : List (Cell n)) (sound : Sound v C) : Dialogue.Feasible v (readHistogram ref q C) := by
  let width := total ref C / q
  have exactCount : q-1+1 = q := by omega
  have exactValue : total ref C = (q-1+1 : ℕ) * width := by
    rw [exactCount, mul_comm]
    exact (div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr qpos.ne')).symm
  exact (cutReferenceParents_feasible v ref width (q-1) C sound
    (div_nonneg (total_nonneg v C sound ref) (Nat.cast_nonneg _)) exactValue).bind_all _ (fun _ => .ret _)

structure HistogramSpec (v : Fin n → Valuation) (ref : Fin n) (C : List (Cell n))
    (H : ChartTable n (Fin q)) : Prop where
  sound : ∀ j, Sound v (H.cells j)
  relative : ∀ j, H.numeric.raw ref j = 1/(q : ℝ)
  contents : ∀ (A : Type) [AddCommMonoid A] (w : Content A), (∑ j, w.cells (H.cells j)) = w.cells C

theorem readHistogram_checked (v : Fin n → Valuation) (ref : Fin n) (q : ℕ) (qpos : 0 < q)
    (C : List (Cell n)) (sound : Sound v C) (pos : ∀ i, 0 < total i C) :
    Dialogue.Checked v (fun out => ∃ H, out = some H ∧ HistogramSpec v ref C H) ((q-1)*(n+1))
      (readHistogram ref q C) := by
  unfold readHistogram
  simpa using (normalizedReferenceParents_checked v ref q qpos C sound (pos ref).le).bind (n := 0)
    (fun parts => .ret (parentTable (parentArray parts))) (fun parts certified => .ret (by
      have get (j : Fin q) : parentArray (q := q) parts j ∈ parts := by
        have fits : j.val < parts.length := by rw [certified.count_correct]; exact j.isLt
        simp only [parentArray, List.getElem?_eq_getElem fits, Option.getD_some]
        exact List.getElem_mem fits
      have concat : (List.ofFn (parentArray (q := q) parts)).flatten = parts.flatten := by
        have same : List.ofFn (parentArray (q := q) parts) = parts := by
          apply List.ext_getElem
          · simp [certified.count_correct]
          · intro j h₁ h₂
            simp [parentArray, List.getElem?_eq_getElem h₂]
        rw [same]
      have contents (A : Type) [AddCommMonoid A] (w : Content A) :
          (∑ j, w.cells (parentArray (q := q) parts j)) = w.cells C := by
        rw [← Content.cells_collect, concat, certified.preserves]
      have cached (i : Fin n) : (∑ j, total i (parentArray (q := q) parts j)) = total i C := by
        calc
          _ = ∑ j, (byValue (v i)).cells (parentArray (q := q) parts j) := by
            apply Finset.sum_congr rfl
            intro j _
            exact (cells_actual ((certified.checked _ (get j)).1) i).symm
          _ = (byValue (v i)).cells C := contents ℝ (byValue (v i))
          _ = _ := cells_actual sound i
      have good : (∀ i, 0 < ∑ j, total i (parentArray (q := q) parts j)) ∧
          ∀ i j, 0 ≤ total i (parentArray (q := q) parts j) :=
        ⟨fun i => (cached i).symm ▸ pos i, fun i j =>
          total_nonneg v _ ((certified.checked _ (get j)).1) i⟩
      refine ⟨⟨parentArray parts,good.1,good.2⟩, by simp [parentTable, good], ?_⟩
      constructor
      · exact fun j => (certified.checked _ (get j)).1
      · intro j
        change total ref (parentArray parts j) / (∑ p, total ref (parentArray (q := q) parts p)) = _
        rw [cached, (certified.checked _ (get j)).2]
        field_simp [(pos ref).ne', Nat.cast_ne_zero.mpr qpos.ne']
      · exact contents))

end
end Cake.Cubic
