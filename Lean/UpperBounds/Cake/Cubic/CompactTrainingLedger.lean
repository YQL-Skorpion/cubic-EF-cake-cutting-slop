import Cake.Cubic.CompactTrainingRecords

/-! The observed ledger has one entry for each scheduled center, in reverse
order. The finite lookup used to reconstruct the pooled table is measurable. -/

namespace Cake.Cubic

open NearCubic NearCubic.Physical MeasureTheory
open scoped Classical
noncomputable section

variable {n q m : ℕ} {v : Fin n → Valuation}

inductive CompactLedgerRun (stock : Stock q n) (scale : Fin n → ℝ) (rounds : ℕ) :
    List (Fin n) → CompactTrainingLedger n q m → CompactTrainingLedger n q m → Prop
  | done (input : CompactTrainingLedger n q m) : CompactLedgerRun stock scale rounds [] input input
  | next (h : Fin n) (rest : List (Fin n)) (input finish : CompactTrainingLedger n q m)
      (sample : Fin m → GroupedSample q n) :
      CompactLedgerRun stock scale rounds rest
        (compactNextEligible stock scale h rounds input.1 sample, (h,input.1,sample) :: input.2) finish →
      CompactLedgerRun stock scale rounds (h::rest) input finish

theorem compactTrainingObservation_run (stock : Stock q n) (fallback : Fin q) (scale : Fin n → ℝ)
    (rounds : ℕ) (centers : List (Fin n)) (input : CompactTrainingLedger n q m) (π : ReplyPolicy v)
    (tape : RandomTape) (sound : ∀ g, Sound v (stock g)) (nonnegative : ∀ h g, 0 ≤ total h (stock g)) :
    CompactLedgerRun stock scale rounds centers input
      (compactTrainingObservation stock fallback scale rounds centers input π tape) := by
  induction centers generalizing input π tape with
  | nil => exact CompactLedgerRun.done input
  | cons h cs ih =>
    let M := carryCompactCenter stock fallback h input
    have stop := carryCompactCenter_stopped stock fallback h input π sound (nonnegative h) tape
    obtain ⟨k,kle,first⟩ := M.compile.some_first_stop π tape stop
    rw [compactTrainingObservation_cons stock fallback scale rounds h cs input π tape k sound nonnegative kle first]
    exact CompactLedgerRun.next h cs input _ _ (ih _ _ _)

namespace CompactLedgerRun

theorem keeps {stock : Stock q n} {scale : Fin n → ℝ} {rounds : ℕ} {centers : List (Fin n)}
    {input finish : CompactTrainingLedger n q m} (run : CompactLedgerRun stock scale rounds centers input finish) :
    ∀ r ∈ input.2, r ∈ finish.2 := by
  induction run with
  | done _ => exact fun _ h => h
  | next h rest input finish sample step ih =>
    intro r hr
    exact ih _ (List.mem_cons_of_mem _ hr)

end CompactLedgerRun

def readCompactLedger (fallback : Fin q) (records : List (CompactCenterRecord n q m))
    (h : Fin n) : Fin m → GroupedSample q n :=
  match records with
  | [] => fun _ => ⟨fallback,0,([],[])⟩
  | r::rest => if r.1 = h then r.2.2 else readCompactLedger fallback rest h

theorem measurable_readCompactLedger (fallback : Fin q) :
    Measurable (readCompactLedger (n := n) (m := m) fallback) := by
  apply measurable_from_list
  intro k
  induction k with
  | zero => exact measurable_const
  | succ k ih =>
    apply measurable_pi_lambda
    intro h
    rw [show (fun z : Fin (k+1) → CompactCenterRecord n q m => readCompactLedger fallback (List.ofFn z) h) =
        fun z => if (z 0).1 = h then (z 0).2.2 else readCompactLedger fallback (List.ofFn (fun i => z i.succ)) h by
      funext z
      rw [List.ofFn_succ]
      rfl]
    exact ((measurable_pi_apply (0 : Fin (k+1))).snd.snd).ite
      (((measurable_pi_apply (0 : Fin (k+1))).fst) (measurableSet_singleton h))
      (((measurable_pi_apply h).comp ih).comp (measurable_pi_lambda _ fun i => measurable_pi_apply i.succ))

theorem readCompactLedger_of_mem (fallback : Fin q) (records : List (CompactCenterRecord n q m))
    (nodup : (records.map Prod.fst).Nodup) {r : CompactCenterRecord n q m} (belongs : r ∈ records) :
    readCompactLedger fallback records r.1 = r.2.2 := by
  induction records with
  | nil => simp at belongs
  | cons head rest ih =>
    rcases List.mem_cons.mp belongs with rfl | later
    · simp [readCompactLedger]
    · have apart : head.1 ≠ r.1 := by
        intro equal
        apply (List.nodup_cons.mp nodup).1
        rw [equal]
        exact List.mem_map_of_mem later
      rw [readCompactLedger, if_neg apart]
      exact ih (List.nodup_cons.mp nodup).2 later

theorem readCompactLedger_has_record (records : List (CompactCenterRecord n q m))
    (h : Fin n) (belongs : h ∈ records.map Prod.fst) : ∃ r ∈ records, r.1 = h := by
  obtain ⟨r,hr,eq⟩ := List.mem_map.mp belongs
  exact ⟨r,hr,eq⟩

end
end Cake.Cubic
