import Cake.Cubic.CompactTrialTaggedSplit

/-! The tracked circular arc runs the ordinary two cuts and tests their
cached exact prefixes in the original parents. Neither endpoint test
asks an oracle question. -/

namespace Cake.Cubic

open NearCubic NearCubic.Physical
open scoped Classical
noncomputable section

variable {k : ℕ}

structure TaggedArcResult (k : ℕ) where
  first : TaggedSplitResult k
  second : TaggedSplitResult k

def TaggedArcResult.physical (out : TaggedArcResult k) : ArcPieces k :=
  ⟨taggedCells out.first.left, taggedCells out.first.right,
    taggedCells out.second.left, taggedCells out.second.right⟩

def TaggedArcResult.passes (scale : Fin k → ℝ) (ref : Fin k) (threshold : Fin k → ℝ)
    (out : TaggedArcResult k) : Bool :=
  (out.first.endpoint.elim false (fun p => p.2.passes scale ref threshold)) &&
    (out.second.endpoint.elim false (fun p => p.2.passes scale ref threshold))

def taggedCircularChartCut (i : Fin k) (start length : ℝ) (C : TaggedParentChart k) :
    Dialogue (Fin k) (TaggedArcResult k) :=
  (taggedParentSplit i start C).bind fun first =>
    (taggedParentSplit i length (first.right ++ first.left)).bind fun second =>
      .ret ⟨first, second⟩

structure TaggedArcPost (v : Fin k → Valuation) (i : Fin k) (start length : ℝ)
    (C : TaggedParentChart k) (out : TaggedArcResult k) : Prop where
  first : TaggedSplitPost v i start C out.first
  second : TaggedSplitPost v i length (out.first.right ++ out.first.left) out.second

theorem TaggedArcPost.physical {v : Fin k → Valuation} {i : Fin k} {start length : ℝ}
    {C : TaggedParentChart k} {out : TaggedArcResult k} (cert : TaggedArcPost v i start length C out) :
    out.physical.Correct v i (taggedCells C) start length := by
  exact ⟨cert.first.physical, by simpa [TaggedArcResult.physical, taggedCells] using cert.second.physical⟩

theorem TaggedArcPost.passes_iff {v : Fin k → Valuation} {i : Fin k} {start length : ℝ}
    {C : TaggedParentChart k} {out : TaggedArcResult k} (cert : TaggedArcPost v i start length C out)
    (scale : Fin k → ℝ) (ref : Fin k) (threshold : Fin k → ℝ) :
    out.passes scale ref threshold = true ↔
      ∃ (x y : ℝ) (p q : ParentEndpoint k),
        out.first.endpoint = some (x, p) ∧ out.second.endpoint = some (y, q) ∧
          (∀ j, trueEndpointFeature v p.parent scale ref j true p.coordinate ≤ threshold j) ∧
          ∀ j, trueEndpointFeature v q.parent scale ref j true q.coordinate ≤ threshold j := by
  unfold TaggedArcResult.passes
  cases h₁ : out.first.endpoint with
  | none => simp
  | some first =>
    rcases first with ⟨x, p⟩
    cases h₂ : out.second.endpoint with
    | none => simp
    | some second =>
      rcases second with ⟨y, q⟩
      have first := (cert.first.endpoint_correct x p h₁).2.1
      have second := (cert.second.endpoint_correct y q h₂).2.1
      simp only [Option.elim_some, Bool.and_eq_true, (ParentEndpoint.passes_iff first scale ref threshold),
        (ParentEndpoint.passes_iff second scale ref threshold), Option.some.injEq, Prod.mk.injEq]
      constructor
      · rintro ⟨hp, hq⟩
        exact ⟨x, y, p, q, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, hp, hq⟩
      · rintro ⟨_, _, _, _, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, hp, hq⟩
        exact ⟨hp, hq⟩

theorem TaggedArcResult.passes_certifies (out : TaggedArcResult k)
    (scale : Fin k → ℝ) (ref : Fin k) (threshold : Fin k → ℝ) (D : ℝ)
    (passed : out.passes scale ref threshold = true) (bounded : ∀ j, threshold j ≤ D) :
    ∃ (x y : ℝ) (p q : ParentEndpoint k),
      out.first.endpoint = some (x, p) ∧ out.second.endpoint = some (y, q) ∧
        CertifiedBoundary (fun j => scale j * total j p.parent) (fun j => scale j * p.readings j) ref D ∧
        CertifiedBoundary (fun j => scale j * total j q.parent) (fun j => scale j * q.readings j) ref D := by
  cases first : out.first.endpoint with
  | none => simp [TaggedArcResult.passes, first] at passed
  | some p =>
    cases second : out.second.endpoint with
    | none => simp [TaggedArcResult.passes, second] at passed
    | some q =>
      rcases p with ⟨x, p⟩
      rcases q with ⟨y, q⟩
      have good : p.passes scale ref threshold = true ∧ q.passes scale ref threshold = true := by
        simpa [TaggedArcResult.passes, first, second] using passed
      exact ⟨x, y, p, q, rfl, rfl, p.certifiedBoundary scale ref threshold D good.1 bounded,
        q.certifiedBoundary scale ref threshold D good.2 bounded⟩

theorem taggedCircularChartCut_checked (v : Fin k → Valuation) (i : Fin k) (start length : ℝ)
    (C : TaggedParentChart k) (known : C.Correct v) (startLow : 0 ≤ start)
    (startHigh : start ≤ total i (taggedCells C)) (lengthLow : 0 ≤ length)
    (lengthHigh : length ≤ total i (taggedCells C)) :
    Dialogue.Checked v (TaggedArcPost v i start length C) (2 * (k + 1))
      (taggedCircularChartCut i start length C) := by
  unfold taggedCircularChartCut
  rw [two_mul]
  apply (taggedParentSplit_checked v i start C known startLow startHigh).bind (n := k + 1)
  intro first checked
  have rotated : TaggedParentChart.Correct v (first.right ++ first.left) := fun c h =>
    (List.mem_append.mp h).elim (checked.right c) (checked.left c)
  have preserves : total i (taggedCells (first.right ++ first.left)) = total i (taggedCells C) := by
    rw [show taggedCells (first.right ++ first.left) = taggedCells first.right ++ taggedCells first.left by
      simp [taggedCells], total_append, add_comm]
    exact checked.physical.2.2.2.2 i
  have second := taggedParentSplit_checked v i length _ rotated lengthLow (lengthHigh.trans_eq preserves.symm)
  simpa only [Nat.add_zero] using second.bind (n := 0)
    (fun last => .ret ⟨first, last⟩) (p' := TaggedArcPost v i start length C)
    (fun last legal => .ret ⟨checked, legal⟩)

def taggedRetriedArc (ref : Fin k) (scale threshold : Fin k → ℝ) (amount : ℝ)
    (C : TaggedParentChart k) : List UnitPoint → Dialogue (Fin k) (Option (UnitPoint × TaggedArcResult k))
  | [] => .ret none
  | u :: seeds =>
    (taggedCircularChartCut ref (u.val * total ref (taggedCells C)) amount C).bind fun out =>
      if out.passes scale ref threshold then .ret (some (u, out))
      else taggedRetriedArc ref scale threshold amount C seeds

theorem taggedRetriedArc_checked (v : Fin k → Valuation) (ref : Fin k)
    (scale threshold : Fin k → ℝ) (amount : ℝ) (C : TaggedParentChart k)
    (sound : C.Correct v) (nonnegative : 0 ≤ amount) (fits : amount ≤ total ref (taggedCells C))
    (seeds : List UnitPoint) :
    Dialogue.Checked v (fun result => ∀ u out, result = some (u, out) → u ∈ seeds ∧
      out.passes scale ref threshold = true ∧
      TaggedArcPost v ref (u.val * total ref (taggedCells C)) amount C out)
      (seeds.length * (2 * (k + 1))) (taggedRetriedArc ref scale threshold amount C seeds) := by
  induction seeds with
  | nil => exact .ret (by simp)
  | cons seed rest ih =>
    simp only [taggedRetriedArc, List.length_cons]
    rw [Nat.add_mul, Nat.one_mul, Nat.add_comm (rest.length * (2 * (k + 1)))]
    have stock := nonnegative.trans fits
    have first := taggedCircularChartCut_checked v ref (seed.val * total ref (taggedCells C)) amount
      C sound (mul_nonneg seed.property.1 stock) (mul_le_of_le_one_left stock seed.property.2) nonnegative fits
    apply first.bind
    intro out certified
    by_cases passes : out.passes scale ref threshold = true
    · rw [if_pos passes]
      apply Dialogue.Checked.ret
      intro u result eq
      cases eq
      exact ⟨by simp, passes, certified⟩
    · rw [if_neg passes]
      apply Market.checked_imp ih
      intro answer legal h candidate eq
      obtain ⟨present, accepts, proof⟩ := legal h candidate eq
      exact ⟨List.mem_cons_of_mem _ present, accepts, proof⟩

end
end Cake.Cubic
