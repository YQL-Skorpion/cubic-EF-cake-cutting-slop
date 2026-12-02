import Cake.Cubic.CompactTrialCouponCycle

/-! Process the compact coupon recipients in order, using fresh seeded
proposals and retiring every touched parent before the next recipient. -/

namespace Cake.Cubic

open NearCubic NearCubic.Physical
open scoped BigOperators Classical
noncomputable section

variable {k cap : ℕ}

structure CompactCouponBatch (k : ℕ) where
  coupons : List (Fin k × CompactSelectedCoupon k)
  untouched : List (PricedGroup k)

inductive CompactParentPortion
  | whole
  | prefix
  | suffix

structure CompactParentFragment (k : ℕ) where
  original : PricedGroup k
  piece : PricedGroup k
  portion : CompactParentPortion

def CompactCouponBatch.parentFragments (out : CompactCouponBatch k) : List (CompactParentFragment k) :=
  (out.coupons.flatMap fun c =>
    [⟨c.2.firstParent, c.2.segment.startPrefix, .prefix⟩,
      ⟨c.2.lastParent, c.2.segment.lastSuffix, .suffix⟩]) ++
    out.untouched.map (fun C => ⟨C, C, .whole⟩)

def CompactCouponBatch.residue (out : CompactCouponBatch k) : PricedGroup k :=
  (out.coupons.flatMap (fun c => [c.2.segment.startPrefix, c.2.segment.lastSuffix])).flatten ++
    out.untouched.flatten

theorem CompactCouponBatch.parentFragments_eq (out : CompactCouponBatch k) :
    (out.parentFragments.map CompactParentFragment.piece).flatten = out.residue := by
  simp only [CompactCouponBatch.parentFragments, CompactCouponBatch.residue, List.map_append, List.flatten_append,
    List.map_flatMap, List.map_cons, List.map_nil, List.map_map, Function.comp_def]
  simp

def compactCouponBatch (scale : Fin k → ℝ) (threshold : Fin k → Fin k → ℝ)
    (B : ℕ) (target : Fin k → ℝ) (seeds : Fin k → Fin cap → UnitPoint × UnitPoint) :
    List (Fin k) → List (PricedGroup k) → Dialogue (Fin k) (Option (CompactCouponBatch k))
  | [], stock => .ret (some ⟨[], stock⟩)
  | i :: recipients, stock =>
    (compactCycleProposals scale i (threshold i) B stock (target i) (List.ofFn (seeds i))).bind fun result =>
      match result with
      | none => .ret none
      | some award =>
        (compactCouponBatch scale threshold B target seeds recipients award.segment.trailing).bind fun after =>
          .ret (after.map fun r => {r with coupons := (i, award) :: r.coupons})

structure CompactCouponBatchPost (v : Fin k → Valuation) (scale : Fin k → ℝ)
    (threshold : Fin k → Fin k → ℝ) (B : ℕ) (target : Fin k → ℝ)
    (recipients : List (Fin k)) (stock : List (PricedGroup k)) (out : CompactCouponBatch k) : Prop where
  order : out.coupons.map Prod.fst = recipients
  own : ∀ c ∈ out.coupons, pricedRowValue scale c.1 c.2.segment.taken = target c.1
  rivals : ∀ c ∈ out.coupons, ∀ i,
    pricedRowValue scale i c.2.segment.taken ≤ target c.1 + (B : ℝ) * threshold c.1 i
  awards_sound : ∀ c ∈ out.coupons, Sound v c.2.segment.taken
  residue_sound : Sound v out.residue
  remaining : ∀ g ∈ out.untouched, g ∈ stock
  remaining_count : out.untouched.length ≤ stock.length
  touched : stock.length ≤ out.untouched.length + B * recipients.length
  taken_cap : ∀ i x, 0 ≤ x → (∀ g ∈ stock, total i g ≤ x) →
    (out.coupons.map (fun c => total i c.2.segment.taken)).sum ≤ (B : ℝ) * (recipients.length : ℝ) * x
  provenance : ∀ c ∈ out.coupons,
    c.2.firstParent ∈ stock ∧ c.2.lastParent ∈ stock ∧
      CompactCouponPass scale c.1 (threshold c.1) B c.2.segment ∧
      Split (c.2.firstParent.map Cell.interval) (c.2.segment.startPrefix.map Cell.interval)
        (c.2.segment.startSuffix.map Cell.interval) ∧
      Split (c.2.lastParent.map Cell.interval) (c.2.segment.lastPrefix.map Cell.interval)
        (c.2.segment.lastSuffix.map Cell.interval) ∧
      (∀ i, total i c.2.segment.startPrefix + total i c.2.segment.startSuffix = total i c.2.firstParent) ∧
      (∀ i, total i c.2.segment.lastPrefix + total i c.2.segment.lastSuffix = total i c.2.lastParent)
  conservation : ∀ (A : Type) [AddCommMonoid A] (w : Content A),
    (out.coupons.map (fun c => w.cells c.2.segment.taken)).sum + w.cells out.residue = w.cells stock.flatten
  parentFragments_subperm : List.Subperm (out.parentFragments.map CompactParentFragment.original) stock

namespace CompactCouponBatchPost

theorem empty {v : Fin k → Valuation} {scale : Fin k → ℝ} {threshold : Fin k → Fin k → ℝ}
    {B : ℕ} {target : Fin k → ℝ} (stock : List (PricedGroup k)) (sound : ∀ g ∈ stock, Sound v g) :
    CompactCouponBatchPost v scale threshold B target [] stock ⟨[],stock⟩ := by
  refine ⟨rfl, by simp, by simp, by simp, ?_, fun g hg => hg, le_rfl, by simp, by simp, by simp,
    fun _ _ w => by simp [CompactCouponBatch.residue], ?_⟩
  · intro c hc j
    change c ∈ stock.flatten at hc
    obtain ⟨g, hg, mem⟩ := List.mem_flatten.mp hc
    exact sound g hg c mem j
  · simpa [CompactCouponBatch.parentFragments, List.map_map, Function.comp_def] using List.Subperm.refl stock

theorem prepend {v : Fin k → Valuation} {scale : Fin k → ℝ} {threshold : Fin k → Fin k → ℝ}
    {B : ℕ} {target : Fin k → ℝ} {i : Fin k} {recipients : List (Fin k)}
    {stock : List (PricedGroup k)} {awarded : CompactSelectedCoupon k} {next : CompactCouponBatch k}
    (lead : CompactCyclePost v scale i (threshold i) B stock (target i) awarded)
    (later : CompactCouponBatchPost v scale threshold B target recipients awarded.segment.trailing next) :
    CompactCouponBatchPost v scale threshold B target (i :: recipients) stock
      {next with coupons := (i,awarded) :: next.coupons} := by
  refine ⟨by simp [later.order], ?_, ?_, ?_, ?_,
    fun g hg => lead.remaining g (later.remaining g hg),
    later.remaining_count.trans (show awarded.segment.trailing.length ≤ stock.length by
      have h := lead.group_count
      omega), ?_, ?_, ?_, ?_, ?_⟩
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | ht
    · exact lead.exact_price
    · exact later.own c ht
  · intro c hc j
    rcases List.mem_cons.mp hc with rfl | ht
    · exact lead.rival_price j
    · exact later.rivals c ht j
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | ht
    · exact lead.sound
    · exact later.awards_sound c ht
  · intro c hc j
    have hm : c ∈ awarded.segment.startPrefix ++ awarded.segment.lastSuffix ++ next.residue := by
      simpa [CompactCouponBatch.residue, List.append_assoc] using hc
    rcases List.mem_append.mp hm with prior | residual
    · rcases List.mem_append.mp prior with hl | hr
      · exact lead.leftover_sound.1 c hl j
      · exact lead.leftover_sound.2 c hr j
    · exact later.residue_sound c residual j
  · have one := lead.group_count
    have prev := later.touched
    have bound := lead.boundary.count
    change stock.length ≤ next.untouched.length + B * (i :: recipients).length
    rw [List.length_cons, Nat.mul_succ]
    omega
  · intro j x nonneg bound
    have first := lead.taken_cap j x nonneg bound
    have rest := later.taken_cap j x nonneg (fun g hg => bound g (lead.remaining g hg))
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    nlinarith only [first, rest]
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | ht
    · exact ⟨lead.original.1, lead.original.2, lead.boundary, lead.first_split, lead.last_split,
        lead.first_values, lead.last_values⟩
    · obtain ⟨s, t, good, hs, ht', ha, hb⟩ := later.provenance c ht
      exact ⟨lead.remaining _ s, lead.remaining _ t, good, hs, ht', ha, hb⟩
  · intro A _ w
    have hLead := lead.conservation A w
    have hRest := later.conservation A w
    have hLeft : w.cells awarded.segment.left =
        w.cells awarded.segment.startPrefix + w.cells awarded.segment.lastSuffix +
          w.cells awarded.segment.trailing.flatten := by
      simp only [SegmentedCoupon.left, Content.cells_append]
    have hOut : w.cells ({next with coupons := (i, awarded) :: next.coupons} : CompactCouponBatch k).residue =
        w.cells awarded.segment.startPrefix + w.cells awarded.segment.lastSuffix + w.cells next.residue := by
      simp [CompactCouponBatch.residue, List.append_assoc, add_assoc]
    rw [hLeft] at hLead
    change w.cells awarded.segment.taken + (next.coupons.map _).sum +
      w.cells ({next with coupons := (i, awarded) :: next.coupons} : CompactCouponBatch k).residue = _
    calc
      _ = w.cells awarded.segment.taken + w.cells awarded.segment.startPrefix +
          w.cells awarded.segment.lastSuffix +
            ((next.coupons.map (fun c => w.cells c.2.segment.taken)).sum + w.cells next.residue) := by
        rw [hOut]
        ac_rfl
      _ = w.cells awarded.segment.taken +
          (w.cells awarded.segment.startPrefix + w.cells awarded.segment.lastSuffix +
            w.cells awarded.segment.trailing.flatten) := by rw [hRest]; ac_rfl
      _ = _ := hLead
  · have tail := (List.Subperm.refl [awarded.firstParent, awarded.lastParent]).append later.parentFragments_subperm
    have ordered : ({ next with coupons := (i, awarded) :: next.coupons } : CompactCouponBatch k).parentFragments =
        [⟨awarded.firstParent, awarded.segment.startPrefix, .prefix⟩,
          ⟨awarded.lastParent, awarded.segment.lastSuffix, .suffix⟩] ++ next.parentFragments := by
      simp [CompactCouponBatch.parentFragments]
    rw [ordered, List.map_append]
    exact tail.trans lead.parent_subperm

end CompactCouponBatchPost

theorem compactCouponBatch_checked (v : Fin k → Valuation) (scale : Fin k → ℝ)
    (threshold : Fin k → Fin k → ℝ) (nonnegative : ∀ i j, 0 ≤ threshold i j) (B : ℕ)
    (target : Fin k → ℝ) (seeds : Fin k → Fin cap → UnitPoint × UnitPoint)
    (recipients : List (Fin k)) (stock : List (PricedGroup k)) (sound : ∀ g ∈ stock, Sound v g) :
    Dialogue.Checked v (fun result => ∀ out, result = some out →
      CompactCouponBatchPost v scale threshold B target recipients stock out)
      (recipients.length * (cap * (2 * (k + 1))))
      (compactCouponBatch scale threshold B target seeds recipients stock) := by
  induction recipients generalizing stock with
  | nil =>
    apply Dialogue.Checked.ret
    intro out he
    cases he
    exact CompactCouponBatchPost.empty stock sound
  | cons i recipients ih =>
    simp only [compactCouponBatch, List.length_cons]
    rw [Nat.add_mul, Nat.one_mul, Nat.add_comm (recipients.length * (cap * (2 * (k + 1))))]
    have first := compactCycleProposals_checked v scale i (threshold i) (nonnegative i) B stock sound
      (target i) (List.ofFn (seeds i))
    rw [List.length_ofFn] at first
    apply first.bind
    intro out valid
    cases out with
    | none => exact .ret (by simp)
    | some awarded =>
      have lead := valid awarded rfl
      have rest := ih awarded.segment.trailing (fun g hg => sound g (lead.remaining g hg))
      simpa only [Nat.add_zero] using rest.bind (n := 0)
        (fun result => .ret (result.map fun r => {r with coupons := (i, awarded) :: r.coupons}))
        (p' := fun result => ∀ out, result = some out →
          CompactCouponBatchPost v scale threshold B target (i :: recipients) stock out)
        (fun result checked => .ret (by
          intro out he
          cases result with
          | none => simp at he
          | some next =>
            simp only [Option.map_some, Option.some.injEq] at he
            subst out
            have later := checked next rfl
            exact CompactCouponBatchPost.prepend lead later))

end
end Cake.Cubic
