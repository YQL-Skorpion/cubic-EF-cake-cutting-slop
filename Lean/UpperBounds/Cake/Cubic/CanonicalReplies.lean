import Cake.Cubic.ValueSampling

/-! Every finite nonatomic profile admits a legal measurable reply policy.
The policy below is only a witness for the model; protocol guarantees must
still cover all legal measurable policies. -/

namespace Cake.Cubic

open MeasureTheory NearCubic Set

noncomputable section

private def levelSet (v : Valuation) (amount : ℝ) : Set ℝ :=
  Icc (0 : ℝ) 1 ∩ (v.mass 0) ⁻¹' Ici amount

private theorem leastLevel (v : Valuation) (amount : ℝ) (fits : amount ≤ v.mass 0 1) :
    ∃ x, IsLeast (levelSet v amount) x := by
  have closed : IsClosed (levelSet v amount) :=
    (v.mass_continuous 0 1).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have compact : IsCompact (levelSet v amount) := isCompact_Icc.of_isClosed_subset closed inter_subset_left
  exact compact.exists_isLeast ⟨1, by exact ⟨by norm_num, fits⟩⟩

private def inverseMark (v : Valuation) (amount : ℝ) : ℝ :=
  if fit : amount ≤ v.mass 0 1 then (leastLevel v amount fit).choose else 1

private theorem inverseMark_isLeast (v : Valuation) (amount : ℝ) (fits : amount ≤ v.mass 0 1) :
    IsLeast (levelSet v amount) (inverseMark v amount) := by
  simpa [inverseMark, fits] using (leastLevel v amount fits).choose_spec

private theorem inverseMark_monotone (v : Valuation) : Monotone (inverseMark v) := by
  intro a b hab
  by_cases fa : a ≤ v.mass 0 1
  · have left := inverseMark_isLeast v a fa
    by_cases fb : b ≤ v.mass 0 1
    · obtain ⟨within, amount⟩ := (inverseMark_isLeast v b fb).1
      exact left.2 ⟨within, hab.trans amount⟩
    · simpa [inverseMark, fb] using left.1.1.2
  · have fb : ¬ b ≤ v.mass 0 1 := fun fit => fa (hab.trans fit)
    simp [inverseMark, fa, fb]

private theorem inverseMark_amount (v : Valuation) {a : ℝ} (nonnegative : 0 ≤ a)
    (fits : a ≤ v.mass 0 1) : v.mass 0 (inverseMark v a) = a := by
  have least := inverseMark_isLeast v a fits
  obtain ⟨x, within, amount⟩ := v.cut_exists (by norm_num : (0 : ℝ) ≤ 1) nonnegative fits
  have bounded : inverseMark v a ≤ x := least.2 ⟨within, amount.symm.le⟩
  exact le_antisymm ((mass_monotone v 0 bounded).trans_eq amount) least.1.2

private abbrev EvalArgs := {xy : UnitPoint × UnitPoint // xy.1.val ≤ xy.2.val}

private def evalAnswer (v : Valuation) (xy : EvalArgs) : Answer :=
  .inl (v.mass 0 xy.val.2.val - v.mass 0 xy.val.1.val)

private def absoluteTarget (v : Valuation) (xa : UnitPoint × IntervalRW.RequestedValue) : ℝ :=
  v.mass 0 xa.1.val + xa.2.val

private def cutAnswer (v : Valuation) (xa : UnitPoint × IntervalRW.RequestedValue) : Answer :=
  if absoluteTarget v xa ≤ v.mass 0 1 then
    .inr (.inr (max xa.1.val (inverseMark v (absoluteTarget v xa))))
  else .inr (.inl ())

private theorem measurable_evalAnswer (v : Valuation) : Measurable (evalAnswer v) := by
  have F := (mass_monotone v 0).measurable
  have left : Measurable (fun xy : EvalArgs => xy.val.1.val) :=
    measurable_subtype_coe.comp measurable_subtype_coe.fst
  have right : Measurable (fun xy : EvalArgs => xy.val.2.val) :=
    measurable_subtype_coe.comp measurable_subtype_coe.snd
  exact measurable_inl.comp ((F.comp right).sub (F.comp left))

private theorem measurable_cutAnswer (v : Valuation) : Measurable (cutAnswer v) := by
  have start : Measurable (fun xa : UnitPoint × IntervalRW.RequestedValue => xa.1.val) :=
    measurable_subtype_coe.comp measurable_fst
  have amount : Measurable (absoluteTarget v) :=
    ((mass_monotone v 0).measurable.comp start).add (measurable_subtype_coe.comp measurable_snd)
  have leftmost : Measurable (fun xa => max xa.1.val (inverseMark v (absoluteTarget v xa))) :=
    start.max ((inverseMark_monotone v).measurable.comp amount)
  exact (measurable_inr.comp (measurable_inr.comp leftmost)).ite
    (measurableSet_le amount measurable_const) measurable_const

private def canonicalAnswer {ι : Type*} (v : ι → Valuation) : Request ι → Answer
  | .inl (i, xy) => evalAnswer (v i) xy
  | .inr (i, xa) => cutAnswer (v i) xa

private theorem canonicalAnswer_legal {ι : Type*} (v : ι → Valuation) (q : Request ι) :
    LegalReply v q.query (canonicalAnswer v q).reply := by
  rcases q with ⟨i, xy⟩ | ⟨i, x, a⟩
  · have sum := (v i).mass_add xy.val.1.property.1 xy.property
    have eq : (v i).mass 0 xy.val.2.val - (v i).mass 0 xy.val.1.val =
        (v i).mass xy.val.1.val xy.val.2.val := by linarith
    simp only [canonicalAnswer, evalAnswer, Request.query, Answer.reply, eq]
    exact .eval ..
  · let t := absoluteTarget (v i) (x, a)
    by_cases fits : t ≤ (v i).mass 0 1
    · let y := inverseMark (v i) t
      have ym : (v i).mass 0 y = t := inverseMark_amount (v i)
        (add_nonneg ((v i).mass_nonneg ..) a.property) fits
      have y1 : y ≤ 1 := (inverseMark_isLeast (v i) t fits).1.1.2
      have xym : (v i).mass 0 (max x.val y) = t := by
        rcases le_total x.val y with xsmall | xbig
        · rwa [max_eq_right xsmall]
        · rw [max_eq_left xbig]
          apply le_antisymm (le_add_of_nonneg_right a.property)
          change t ≤ (v i).mass 0 x.val
          rw [← ym]
          exact mass_monotone (v i) 0 xbig
      have cut : (v i).mass x.val (max x.val y) = a.val := by
        have sum := (v i).mass_add x.property.1 (le_max_left x.val y)
        have tw : t = (v i).mass 0 x.val + a.val := rfl
        linarith only [sum, xym, tw]
      simp only [canonicalAnswer, Request.query, cutAnswer, show absoluteTarget (v i) (x, a) = t from rfl,
        if_pos fits, Answer.reply]
      exact .cut i x a _ ⟨le_max_left .., max_le x.property.2 y1⟩ cut
    · have tooLarge : (v i).mass x.val 1 < a.val := by
        have sum := (v i).mass_add x.property.1 x.property.2
        have gap : (v i).mass 0 1 < (v i).mass 0 x.val + a.val := lt_of_not_ge fits
        rw [← sum] at gap
        exact (add_lt_add_iff_left _).mp gap
      simp only [canonicalAnswer, Request.query, cutAnswer, show absoluteTarget (v i) (x, a) = t from rfl,
        if_neg fits, Answer.reply]
      exact .failed i x a tooLarge

/-- A profile always admits a legal Borel reply policy, including when an
agent values the whole cake at zero. -/
def canonicalReplyPolicy {ι : Type*} [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    (v : ι → Valuation) : ReplyPolicy v where
  answer p := canonicalAnswer v p.2
  measurable_answer := by
    have eval : Measurable (fun p : ι × EvalArgs => evalAnswer (v p.1) p.2) :=
      measurable_from_prod_countable_right fun i => measurable_evalAnswer (v i)
    have cut : Measurable (fun p : ι × (UnitPoint × IntervalRW.RequestedValue) => cutAnswer (v p.1) p.2) :=
      measurable_from_prod_countable_right fun i => measurable_cutAnswer (v i)
    have both : Measurable (canonicalAnswer v) := by
      convert eval.sumElim cut using 1
      funext q
      cases q <;> rfl
    exact both.comp measurable_snd
  legal _ := canonicalAnswer_legal v

end
end Cake.Cubic
