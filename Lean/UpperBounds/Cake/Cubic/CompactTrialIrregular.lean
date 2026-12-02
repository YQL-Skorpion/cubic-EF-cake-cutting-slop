import Cake.Cubic.CertificateParents
import Cake.Cubic.ScanSchedule
import Cake.Cubic.CompactTrialStocks
import Cake.Cubic.MarketPhysicalEpoch

/-! Bounded physical refinement of a parent. An observer whose cached
normalized mass exceeds twice a reference unit refines the current
fragments into smaller pieces of its own value. Costs are charged to the
original parent mass rather than to the number of current fragments. -/

namespace Cake.Cubic

open NearCubic NearCubic.Physical Market
open scoped BigOperators Classical
noncomputable section

variable {k : ℕ}

structure ParentParts (v : Fin k → Valuation) (C : List (Cell k))
    (parts : List (List (Cell k))) : Prop where
  sound : ∀ p ∈ parts, Sound v p
  content : ∀ (B : Type) [AddCommMonoid B] (w : Content B),
    w.cells parts.flatten = w.cells C

private theorem parts_total (i : Fin k) (parts : List (List (Cell k))) :
    total i parts.flatten = (parts.map (total i)).sum := by
  induction parts with
  | nil => rfl
  | cons p ps ih => rw [List.flatten_cons, total_append, ih, List.map_cons, List.sum_cons]

private theorem parts_flatten_sound {v : Fin k → Valuation} {parts : List (List (Cell k))}
    (h : ∀ p ∈ parts, Sound v p) : Sound v parts.flatten := by
  intro c hc i
  obtain ⟨p, hp, hm⟩ := List.mem_flatten.mp hc
  exact h p hp c hm i

theorem ParentParts.total_eq {v : Fin k → Valuation} {C : List (Cell k)} {parts : List (List (Cell k))}
    (post : ParentParts v C parts) (ledger : Sound v C) (i : Fin k) :
    (parts.map (total i)).sum = total i C := by
  have h := post.content ℝ (byValue (v i))
  rwa [cells_actual (parts_flatten_sound post.sound), cells_actual ledger, parts_total] at h

private theorem piece_le_parts {v : Fin k → Valuation} (i : Fin k)
    {parts : List (List (Cell k))} (sound : ∀ p ∈ parts, Sound v p)
    {p : List (Cell k)} (h : p ∈ parts) : total i p ≤ (parts.map (total i)).sum := by
  induction parts with
  | nil => simp at h
  | cons c cs ih =>
    have hs : ∀ p ∈ cs, Sound v p := fun p hp => sound p (List.mem_cons_of_mem _ hp)
    rw [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp h with hp | hp
    · subst c
      exact le_add_of_nonneg_right (List.sum_nonneg (fun _ hy => by
        obtain ⟨y, hy', he⟩ := List.mem_map.mp hy
        rw [← he]
        exact total_nonneg v y (hs y hy') i))
    · exact (ih hs hp).trans (le_add_of_nonneg_left (total_nonneg v c (sound c (by simp)) i))

theorem ParentParts.piece_le {v : Fin k → Valuation} {C : List (Cell k)} {parts : List (List (Cell k))}
    (post : ParentParts v C parts) (ledger : Sound v C) (i : Fin k)
    {p : List (Cell k)} (h : p ∈ parts) : total i p ≤ total i C := by
  exact (piece_le_parts i post.sound h).trans_eq (post.total_eq ledger i)

def compactRefinePiece (owner : Fin k) (step : ℝ) (C : List (Cell k)) :
    Dialogue (Fin k) (List (List (Cell k))) :=
  let cuts := scanMarks (total owner C) step
  cutReferenceParents owner (total owner C / ((cuts + 1 : ℕ) : ℝ)) cuts C

theorem compactRefinePiece_checked (v : Fin k → Valuation) (owner : Fin k) (step : ℝ)
    (hs : 0 < step) (C : List (Cell k)) (sound : Sound v C) :
    Dialogue.Checked v (fun pieces => ParentParts v C pieces ∧ ∀ p ∈ pieces, total owner p ≤ step)
      (scanMarks (total owner C) step * (k + 1)) (compactRefinePiece owner step C) := by
  let cuts := scanMarks (total owner C) step
  let count : ℝ := ((cuts + 1 : ℕ) : ℝ)
  let width := total owner C / count
  have countPos : 0 < count := by unfold count; positivity
  have wNonneg : 0 ≤ width := div_nonneg (total_nonneg v C sound owner) countPos.le
  have full : total owner C = count * width := by
    rw [mul_comm, div_mul_cancel₀ _ countPos.ne']
  have cover : total owner C / step ≤ count := by
    apply (Nat.le_ceil _).trans
    apply Nat.cast_le.mpr
    unfold cuts scanMarks
    omega
  have widthCap : width ≤ step := by
    apply (div_le_iff₀ countPos).mpr
    simpa only [mul_comm] using (div_le_iff₀ hs).mp cover
  apply Market.checked_imp (cutReferenceParents_checked v owner width cuts C sound wNonneg full)
  intro pieces valid
  exact ⟨⟨fun p hp => (valid.checked p hp).1, valid.preserves⟩,
    fun p hp => (valid.checked p hp).2.trans_le widthCap⟩

def compactRefineList (owner : Fin k) (step : ℝ) :
    List (List (Cell k)) → Dialogue (Fin k) (List (List (Cell k)))
  | [] => .ret []
  | C :: Cs =>
    (compactRefinePiece owner step C).bind fun sub =>
      (compactRefineList owner step Cs).bind fun rem => .ret (sub ++ rem)

def compactRefineListCharge (owner : Fin k) (step : ℝ) (parts : List (List (Cell k))) : ℕ :=
  (parts.map fun C => scanMarks (total owner C) step).sum * (k + 1)

structure RefinedParentList (v : Fin k → Valuation) (owner : Fin k) (step : ℝ)
    (before after : List (List (Cell k))) : Prop where
  conservation : ParentParts v before.flatten after
  owner_cap : ∀ p ∈ after, total owner p ≤ step
  contained : ∀ p ∈ after, ∃ q ∈ before, ∀ i, total i p ≤ total i q

theorem compactRefineList_checked (v : Fin k → Valuation) (owner : Fin k) (step : ℝ) (hs : 0 < step)
    (parts : List (List (Cell k))) (sound : ∀ p ∈ parts, Sound v p) :
    Dialogue.Checked v (RefinedParentList v owner step parts)
      (compactRefineListCharge owner step parts) (compactRefineList owner step parts) := by
  induction parts with
  | nil =>
    exact .ret ⟨⟨by simp, fun _ _ _ => rfl⟩, by simp, by simp⟩
  | cons c cs ih =>
    have hc := sound c (by simp)
    have old (p : List (Cell k)) (h : p ∈ cs) := sound p (List.mem_cons_of_mem _ h)
    simp only [compactRefineListCharge, List.map_cons, List.sum_cons, Nat.add_mul, compactRefineList]
    apply (compactRefinePiece_checked v owner step hs c hc).bind
    rintro sub ⟨new, cap⟩
    have rest := ih old
    simpa only [Nat.add_zero, compactRefineListCharge] using rest.bind (n := 0)
      (fun rem => .ret (sub ++ rem)) (p' := RefinedParentList v owner step (c :: cs))
      (fun rem remaining => .ret (by
        refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
        · intro p hp
          exact (List.mem_append.mp hp).elim (new.sound p) (remaining.conservation.sound p)
        · intro B _ w
          rw [List.flatten_append, List.flatten_cons, Content.cells_append, Content.cells_append,
            new.content B w, remaining.conservation.content B w]
        · intro p hp
          exact (List.mem_append.mp hp).elim (cap p) (remaining.owner_cap p)
        · intro p hp
          rcases List.mem_append.mp hp with hs | hr
          · exact ⟨c, by simp, fun j => new.piece_le hc j hs⟩
          · obtain ⟨q, hq, cmp⟩ := remaining.contained p hr
            exact ⟨q, List.mem_cons_of_mem _ hq, cmp⟩))

theorem compactRefineList_charge_bound (v : Fin k → Valuation) (owner : Fin k)
    (step : ℝ) (hs : 0 < step) (parts : List (List (Cell k)))
    (sound : ∀ p ∈ parts, Sound v p) :
    (compactRefineListCharge owner step parts : ℝ) ≤ total owner parts.flatten / step * (k + 1) := by
  induction parts with
  | nil => simp [compactRefineListCharge, total]
  | cons c cs ih =>
    have row := scanMarks_le_ratio (total_nonneg v c (sound c (by simp)) owner) hs
    have tail := ih (fun p hp => sound p (List.mem_cons_of_mem _ hp))
    rw [compactRefineListCharge, List.map_cons, List.sum_cons, Nat.add_mul, Nat.cast_add,
      List.flatten_cons, total_append, add_div, add_mul]
    exact add_le_add (by exact_mod_cast mul_le_mul_of_nonneg_right row (by positivity : 0 ≤ (k : ℝ) + 1)) tail

private theorem checked_raise {I X : Type*} {v : I → Valuation} {post : X → Prop}
    {d : Dialogue I X} {old new : ℕ} (check : Dialogue.Checked v post old d) (hle : old ≤ new) :
    Dialogue.Checked v post new d := by
  induction check generalizing new with
  | ret h => exact .ret h
  | ask _ ih =>
    cases new with
    | zero => omega
    | succ n => exact .ask (fun r legal => ih r legal (by omega))

variable {q : ℕ}

def compactRawUnit (H : ChartTable k (Fin q)) (i : Fin k) : ℝ := H.rowTotal i / q

def compactHeavy (H : ChartTable k (Fin q)) (p : Fin q) (i : Fin k) : Prop :=
  2 * compactRawUnit H i < total i (H.cells p)

def compactRowCharge (H : ChartTable k (Fin q)) (p : Fin q) (i : Fin k) : ℕ :=
  if compactHeavy H p i then ⌈total i (H.cells p) / compactRawUnit H i⌉₊ * (k + 1) else 0

def compactRefineRows (H : ChartTable k (Fin q)) (p : Fin q) :
    List (Fin k) → List (List (Cell k)) → Dialogue (Fin k) (List (List (Cell k)))
  | [], parts => .ret parts
  | i :: rows, parts =>
    if compactHeavy H p i then
      (compactRefineList i (compactRawUnit H i) parts).bind (compactRefineRows H p rows)
    else compactRefineRows H p rows parts

theorem compactRefineRows_checked (H : ChartTable k (Fin q)) (p : Fin q) (hq : 0 < q)
    (v : Fin k → Valuation) (ledger : Sound v (H.cells p))
    (rows prior : List (Fin k)) (parts : List (List (Cell k)))
    (known : ParentParts v (H.cells p) parts)
    (cap : ∀ i ∈ prior, ∀ C ∈ parts, total i C ≤ 2 * compactRawUnit H i) :
    Dialogue.Checked v (fun out => ParentParts v (H.cells p) out ∧
      ∀ i ∈ rows ++ prior, ∀ C ∈ out, total i C ≤ 2 * compactRawUnit H i)
      ((rows.map (compactRowCharge H p)).sum) (compactRefineRows H p rows parts) := by
  induction rows generalizing prior parts with
  | nil => exact .ret ⟨known, cap⟩
  | cons i rows ih =>
    have unit : 0 < compactRawUnit H i := div_pos (H.row_pos i) (Nat.cast_pos.mpr hq)
    rw [compactRefineRows, List.map_cons, List.sum_cons, compactRowCharge]
    by_cases large : compactHeavy H p i
    · rw [if_pos large, if_pos large]
      have priced := compactRefineList_checked v i (compactRawUnit H i) unit parts known.sound
      have count := compactRefineList_charge_bound v i (compactRawUnit H i) unit parts known.sound
      rw [parts_total, known.total_eq ledger] at count
      have ceil := mul_le_mul_of_nonneg_right
        (Nat.le_ceil (total i (H.cells p) / compactRawUnit H i)) (show 0 ≤ (k : ℝ) + 1 by positivity)
      have countNat : compactRefineListCharge i (compactRawUnit H i) parts ≤
          ⌈total i (H.cells p) / compactRawUnit H i⌉₊ * (k + 1) := by
        exact_mod_cast count.trans ceil
      apply (checked_raise priced countNat).bind
      intro refined post
      have new : ParentParts v (H.cells p) refined :=
        ⟨post.conservation.sound, fun B _ w =>
          (post.conservation.content B w).trans (known.content B w)⟩
      have newCap (j : Fin k) (hj : j ∈ i :: prior) (C : List (Cell k)) (hC : C ∈ refined) :
          total j C ≤ 2 * compactRawUnit H j := by
        rcases List.mem_cons.mp hj with same | older
        · subst j
          exact (post.owner_cap C hC).trans (by linarith only [unit])
        · obtain ⟨Q, hQ, sub⟩ := post.contained C hC
          exact (sub j).trans (cap j older Q hQ)
      apply Market.checked_imp (ih (i :: prior) refined new newCap)
      intro out h
      exact ⟨h.1, fun j hj => h.2 j (by simpa [or_assoc, or_left_comm, or_comm] using hj)⟩
    · rw [if_neg large, if_neg large, Nat.zero_add]
      have newCap (j : Fin k) (hj : j ∈ i :: prior) (C : List (Cell k)) (hC : C ∈ parts) :
          total j C ≤ 2 * compactRawUnit H j := by
        rcases List.mem_cons.mp hj with same | older
        · subst j
          exact (known.piece_le ledger i hC).trans (le_of_not_gt large)
        · exact cap j older C hC
      apply Market.checked_imp (ih (i :: prior) parts known newCap)
      intro out h
      exact ⟨h.1, fun j hj => h.2 j (by simpa [or_assoc, or_left_comm, or_comm] using hj)⟩

def compactRefineParent (H : ChartTable k (Fin q)) (p : Fin q) :
    Dialogue (Fin k) (List (List (Cell k))) := compactRefineRows H p (List.finRange k) [H.cells p]

theorem compactRefineParent_checked (H : ChartTable k (Fin q)) (p : Fin q) (hq : 0 < q)
    (v : Fin k → Valuation) (ledger : Sound v (H.cells p)) :
    Dialogue.Checked v (fun out => ParentParts v (H.cells p) out ∧
      ∀ i C, C ∈ out → total i C ≤ 2 * compactRawUnit H i)
      (((List.finRange k).map (compactRowCharge H p)).sum) (compactRefineParent H p) := by
  apply Market.checked_imp (compactRefineRows_checked H p hq v ledger (List.finRange k) [] [H.cells p]
    ⟨by simpa using ledger, fun B _ w => by simp⟩ (by simp))
  intro pieces cert
  exact ⟨cert.1, fun i => cert.2 i (by simp)⟩

def compactRefineParents (H : ChartTable k (Fin q)) :
    List (Fin q) → Dialogue (Fin k) (List (List (Cell k)))
  | [] => .ret []
  | p :: ps =>
    (compactRefineParent H p).bind fun here =>
      (compactRefineParents H ps).bind fun later => .ret (here ++ later)

def compactParentCharge (H : ChartTable k (Fin q)) (p : Fin q) : ℕ :=
  ((List.finRange k).map (compactRowCharge H p)).sum

def compactIrregular (H : ChartTable k (Fin q)) : Finset (Fin q) :=
  irregularParents H.numeric.raw (1 / (q : ℝ))

def compactRefineIrregular (H : ChartTable k (Fin q)) :
    Dialogue (Fin k) (List (List (Cell k))) := compactRefineParents H (compactIrregular H).toList

def compactIrregularCharge (H : ChartTable k (Fin q)) : ℕ :=
  ((compactIrregular H).toList.map (compactParentCharge H)).sum

structure IrregularItemsPost (v : Fin k → Valuation) (H : ChartTable k (Fin q))
    (parents : List (Fin q)) (pieces : List (List (Cell k))) : Prop where
  sound : ∀ p ∈ pieces, Sound v p
  rawCap : ∀ i p, p ∈ pieces → total i p ≤ 2 * compactRawUnit H i
  content : ∀ (B : Type) [AddCommMonoid B] (w : Content B),
    w.cells pieces.flatten = w.cells (parents.flatMap H.cells)

theorem compactRefineParents_checked (H : ChartTable k (Fin q)) (hq : 0 < q)
    (v : Fin k → Valuation) (ledger : ∀ p, Sound v (H.cells p)) (parents : List (Fin q)) :
    Dialogue.Checked v (IrregularItemsPost v H parents)
      ((parents.map (compactParentCharge H)).sum) (compactRefineParents H parents) := by
  induction parents with
  | nil => exact .ret ⟨by simp, by simp, fun _ _ _ => rfl⟩
  | cons p ps ih =>
    rw [List.map_cons, List.sum_cons, compactRefineParents]
    apply (compactRefineParent_checked H p hq v (ledger p)).bind
    rintro here ⟨h, bound⟩
    simpa only [Nat.add_zero] using ih.bind (n := 0)
      (fun later => .ret (here ++ later)) (p' := IrregularItemsPost v H (p :: ps))
      (fun later q => .ret (by
        refine ⟨?_, ?_, ?_⟩
        · intro z hz
          exact (List.mem_append.mp hz).elim (h.sound z) (q.sound z)
        · intro i z hz
          exact (List.mem_append.mp hz).elim (bound i z) (q.rawCap i z)
        · intro B _ w
          rw [List.flatten_append, List.flatMap_cons, Content.cells_append, Content.cells_append,
            h.content B w, q.content B w]))

theorem compactRefineIrregular_checked (H : ChartTable k (Fin q)) (hq : 0 < q)
    (v : Fin k → Valuation) (ledger : ∀ p, Sound v (H.cells p)) :
    Dialogue.Checked v (IrregularItemsPost v H (compactIrregular H).toList)
      (compactIrregularCharge H) (compactRefineIrregular H) :=
  compactRefineParents_checked H hq v ledger _

theorem IrregularItemsPost.scaled_cap [NeZero k] {v : Fin k → Valuation} {H : ChartTable k (Fin q)}
    {parents : List (Fin q)} {pieces : List (List (Cell k))}
    (post : IrregularItemsPost v H parents pieces) (S : CompactStock H)
    (i : Fin k) (p : List (Cell k)) (hp : p ∈ pieces) :
    S.physicalScale i * total i p ≤ 4 / (q : ℝ) := by
  have cap := post.rawCap i p hp
  have row := H.row_pos i
  have v' := mul_le_mul_of_nonneg_left cap (S.physicalScale_pos i).le
  refine v'.trans ?_
  unfold CompactStock.physicalScale compactRawUnit
  calc
    _ = S.market.scale i * (2 / (q : ℝ)) := by
      have nonzero : H.rowTotal i ≠ 0 := row.ne'
      field_simp
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_right (S.scaleBounds i).2
        (show 0 ≤ 2 / (q : ℝ) by positivity)
      exact h.trans_eq (by ring)

theorem compactRowCharge_bound (H : ChartTable k (Fin q)) (hq : 0 < q) (p : Fin q) (i : Fin k) :
    (compactRowCharge H p i : ℝ) ≤
      3 * (q : ℝ) * |H.numeric.raw i p - 1 / (q : ℝ)| * (k + 1) := by
  have qpos : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have wpos : 0 < compactRawUnit H i := div_pos (H.row_pos i) qpos
  unfold compactRowCharge
  by_cases heavy : compactHeavy H p i
  · rw [if_pos heavy]
    have relation : total i (H.cells p) / compactRawUnit H i = (q : ℝ) * H.numeric.raw i p := by
      change total i (H.cells p) / (H.rowTotal i / (q : ℝ)) =
        (q : ℝ) * (total i (H.cells p) / H.rowTotal i)
      rw [div_div_eq_mul_div]
      ring
    have large := (lt_div_iff₀ wpos).mpr heavy
    rw [relation] at large
    have above : 1 / (q : ℝ) ≤ H.numeric.raw i p := (div_le_iff₀ qpos).mpr (by
      linarith only [large, mul_comm (q : ℝ) (H.numeric.raw i p)])
    have ceil := Nat.ceil_lt_add_one (show 0 ≤ total i (H.cells p) / compactRawUnit H i by
      exact div_nonneg (H.cell_nonneg i p) wpos.le)
    rw [relation] at ceil
    rw [relation, abs_of_nonneg (sub_nonneg.mpr above), Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    refine ceil.le.trans ?_
    have e : (q : ℝ) * (1 / (q : ℝ)) = 1 := by field_simp
    nlinarith only [large, e]
  · rw [if_neg heavy, Nat.cast_zero]
    positivity

theorem compactIrregularCharge_bound [NeZero k] (H : ChartTable k (Fin q)) (hq : 0 < q)
    (β : ℝ) (passes : ∀ i, (∑ p, |H.numeric.raw i p - 1 / (q : ℝ)|) / 2 ≤ β / (k : ℝ)) :
    (compactIrregularCharge H : ℝ) ≤ 6 * β * (q : ℝ) * ((k : ℝ) + 1) := by
  have kj : 0 < Fintype.card (Fin k) := Fintype.card_pos
  have bound := histogram_total_deviation H.numeric.raw (1 / (q : ℝ)) β kj
    (by simpa only [Fintype.card_fin] using passes)
  unfold compactIrregularCharge compactParentCharge
  simp only [Finset.sum_map_toList, ← List.ofFn_eq_map, Fin.sum_ofFn, Nat.cast_sum]
  calc
    (∑ p ∈ compactIrregular H, ∑ i, (compactRowCharge H p i : ℝ)) ≤
        ∑ p, ∑ i, (compactRowCharge H p i : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ =>
        Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
    _ ≤ ∑ p, ∑ i, 3 * (q : ℝ) * |H.numeric.raw i p - 1 / (q : ℝ)| * (k + 1) :=
      Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun i _ => compactRowCharge_bound H hq p i
    _ = 3 * (q : ℝ) * (∑ p, ∑ i, |H.numeric.raw i p - 1 / (q : ℝ)|) * (k + 1) := by
      simp only [Finset.mul_sum, Finset.sum_mul]
    _ ≤ _ := by
      have mul := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left bound
        (by positivity : 0 ≤ 3 * (q : ℝ))) (by positivity : 0 ≤ (k : ℝ) + 1)
      nlinarith only [mul]

end
end Cake.Cubic
