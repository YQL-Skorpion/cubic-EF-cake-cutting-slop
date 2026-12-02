import Cake.NearCubic.ExchangeSupply

/-! The §3 scalar procedure from the current chart all the way through the
initial discrepancy test and the selection of a private supply. The search
parent is the first sliceAt, so its internal chart order agrees with that of the
bank; no second search chart or conversion of endpoints is needed. -/
namespace Cake.NearCubic.Slots
open Physical Dialogue Finset
open Classical
noncomputable section
variable {n : ℕ} [NeZero n]

def sliceAt (out : List (Slice n)) (j : ℕ) : Slice n :=
  out.getD j ⟨0,0,fun _ => 0,fun _ => 0⟩

theorem slot_mem {out : List (Slice n)} {j : ℕ} (hj : j < out.length) : sliceAt out j ∈ out := by
  simpa [sliceAt,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hj] using List.getElem_mem hj

def quota (C : List (Cell n)) (m : ℕ) (i : Fin n) := total i C/((m+1 : ℕ) : ℝ)

def stockValues (C : List (Cell n)) (m : ℕ) (out : List (Slice n)) (i : Fin n) (s : Fin m) :=
  (sliceAt out s.succ.val).cost (quota C m) i

def firstRight (out : List (Slice n)) := (sliceAt out 0).right

def Oversize (C : List (Cell n)) (m : ℕ) (out : List (Slice n))
    (ε : ℝ) (a : Fin n × Fin (m+1)) := quota C m a.1 * ε < (sliceAt out a.2.val).cost (quota C m) a.1

inductive SupplyDecision (n m : ℕ) where
  | discrepancy (a : Fin n × Fin (m+1))
  | planned (s : StockResult n (Fin m))

/-- Returns every minted slot's interval in the virtual chart and all its
readings, along with the inspection or stock selection to use next. -/
def prepareStock (C : List (Cell n)) (m : ℕ) (q η ε : ℝ) (k r : ℕ) :
    Dialogue (Fin n) (List (Slice n) × SupplyDecision n m) :=
  (mint C (quota C m) (m+1) 0 (fun _ => 0)).bind fun out =>
    if h : ∃ a, Oversize C m out ε a then .ret (out,.discrepancy h.choose)
    else (selectStock C (stockValues C m out) q η k r).bind (fun s => .ret (out,.planned s))

def PrepareSpec (v : Fin n → Valuation) (C : List (Cell n)) (m : ℕ) (q η ε : ℝ) (k r : ℕ)
    (result : List (Slice n) × SupplyDecision n m) : Prop :=
  let out := result.1
  out.length = m+1 ∧ Minted (fun i => chartPrefix (v i) C) (quota C m) 0 (fun _ => 0) out ∧
  (∀ i, total i C-finalRead (fun _ => 0) out i = (out.map fun s => s.cost (quota C m) i).sum) ∧
  match result.2 with
    | .discrepancy a => Oversize C m out ε a ∧ ∃ i, (sliceAt out a.2.val).cost (quota C m) i = 0
    | .planned s => (∀ a, ¬Oversize C m out ε a) ∧
        StockSpec v C (stockValues C m out) q η (firstRight out) k r s

theorem prepareStock_checked (v : Fin n → Valuation) (C : List (Cell n)) (hs : Sound v C)
    (bank : ∀ i, 0 < total i C) (m : ℕ) {q η ε : ℝ} (hq : 0 < q) (heta : 0 ≤ η)
    (eps0 : 0 ≤ ε) (scale : ε/q < 1-ε) {k r : ℕ} (hr : 0 < r) (kr : k ≤ r) :
    Checked v (PrepareSpec v C m q η ε k r)
      (2*n*(m+1) + 2*n*((((n*m^2)^3).log2)+1)) (prepareStock C m q η ε k r) := by
  have minted := mint_bank v C hs (k := m+1) (by omega) bank
  apply minted.bind
  rintro out ⟨sz,trace,leftover⟩
  change Minted _ (quota C m) _ _ out at trace
  have mem (a : Fin (m+1)) : sliceAt out a.val ∈ out := slot_mem (by rw [sz]; exact a.isLt)
  split
  next gross =>
    refine .ret ⟨sz,trace,leftover,gross.choose_spec,(trace.costs _ (mem gross.choose.2)).2⟩
  next normal =>
    have cap (i : Fin n) (a : Fin (m+1)) :
        (sliceAt out a.val).cost (quota C m) i ≤ quota C m i*ε :=
      le_of_not_gt (fun h => normal ⟨(i,a),h⟩)
    have cap0 (i : Fin n) (a : Fin (m+1)) : 0 ≤ (sliceAt out a.val).cost (quota C m) i :=
      ((trace.costs _ (mem a)).1 i).1
    have F0 (i : Fin n) : 0 < quota C m i := div_pos (bank i) (by positivity)
    have Fcap (i : Fin n) : quota C m i ≤ total i C := by
      apply div_le_self (bank i).le; simp
    have headVal (i : Fin n) : chartPrefix (v i) C (firstRight out) =
        quota C m i - (sliceAt out 0).cost (quota C m) i := by
      cases out with
      | nil => simp at sz
      | cons s ss =>
        cases trace with
        | cons _ value _ _ _ _ => simp [firstRight,sliceAt,Slice.cost,← value]
    have room (i : Fin n) (s t : Fin m) (_ : 0 < diffs (stockValues C m out) i s t) :
        diffs (stockValues C m out) i s t/q < chartPrefix (v i) C (firstRight out) ∧
        diffs (stockValues C m out) i s t/q ≤ total i C := by
      have spread : diffs (stockValues C m out) i s t ≤ quota C m i*ε := by
        exact abs_le.mpr ⟨by simpa only [stockValues,zero_sub] using sub_le_sub (cap0 i s.succ) (cap i t.succ),
          by simpa only [stockValues,sub_zero] using sub_le_sub (cap i s.succ) (cap0 i t.succ)⟩
      have price := div_le_div_of_nonneg_right spread hq.le
      have bound := mul_lt_mul_of_pos_left scale (F0 i)
      have eq : quota C m i*ε/q = quota C m i*(ε/q) := by ring
      rw [eq] at price
      have before : diffs (stockValues C m out) i s t/q < chartPrefix (v i) C (firstRight out) := by
        rw [headVal]
        have c := cap i 0
        change (sliceAt out 0).cost _ _ ≤ _ at c
        linarith
      exact ⟨before,by linarith [headVal i,cap0 i 0,Fcap i]⟩
    have chosen := selectStock_checked v C hs (stockValues C m out) hq heta hr kr room
    have size : (targets (diffs (stockValues C m out)) q).card ≤ n*m^2 := by
      simpa using target_count (diffs (stockValues C m out)) q
    have monotone {a b : ℕ} (h : a ≤ b) : a.log2 ≤ b.log2 := by
      by_cases ha : a=0
      · simp [ha]
      · exact (Nat.le_log2 (by omega)).mpr ((Nat.log2_self_le ha).trans h)
    have upper := monotone (Nat.pow_le_pow_left size 3)
    have pay := chosen.larger (Nat.mul_le_mul_left (2*n) (Nat.add_le_add_right upper 1))
    simpa using pay.bind (fun s => Dialogue.ret (out,SupplyDecision.planned s)) (n := 0)
      (p' := PrepareSpec v C m q η ε k r) (fun _ spec => .ret ⟨sz,trace,leftover,
        fun a h => normal ⟨a,h⟩,spec⟩)

end
end Cake.NearCubic.Slots
