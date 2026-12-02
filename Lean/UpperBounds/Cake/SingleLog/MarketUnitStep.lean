import Cake.SingleLog.MarketUnits

namespace Cake.SingleLog.Markets
open NearCubic NearCubic.Stage NearCubic.Physical NearCubic.Recursion NearCubic.Dialogue
open Finset Classical
noncomputable section
variable {n b : ℕ}

def restoreStep (u : Units (Fin n)) : Step (Node n) (Allocation (Fin n)) → Step (Node n) (Allocation (Fin n))
  | .done x => .done x
  | .retire child => .retire (restoreNode u child)
  | .split t next join => .split t (fun i => restoreNode u (next i)) join

def runInUnits (u : Units (Fin n)) (d : Dialogue (Fin n) (Step (Node n) (Allocation (Fin n)))) :=
  (d.inUnits id u).bind fun o => .ret (restoreStep u o)

theorem restore_checks (u : Units (Fin n)) (f : Program n) (v : Fin n → Valuation)
    {ρ : ℝ} {base fee q : ℕ} (z : Node n) (o : Step (Node n) (Allocation (Fin n)))
    (ok : Checks b f (u.local id v) ρ base fee z o q) :
    Checks b f v ρ base fee (restoreNode u z) (restoreStep u o) q := by
  have cert (z : Node n) : (machine f).certs (restoreNode u z)=(machine f).certs z := restore_potential u _
  have debt (z : Node n) : (restoreNode u z).debt = z.debt := rfl
  cases o with
  | done X =>
    obtain ⟨good,pop,live,hd,hq⟩ := ok
    exact ⟨(restore_correct u _ v X).mpr good,pop,(cert z).symm ▸ live,hd,hq⟩
  | retire next =>
    obtain ⟨good,tr,live,cc,pop,hρ,hd,hq⟩ := ok
    refine ⟨restore_ready u next v good,fun X h => (restore_correct u _ v X).mpr (tr X ((restore_correct u _ v X).mp h)),
      (cert z).symm ▸ live,(cert next).symm ▸ cc,pop,?_,hd,hq⟩
    simpa only [cert] using hρ
  | split t next join =>
    obtain ⟨good,tr,two,pos,live,pop,prod,hd,hq⟩ := ok
    refine ⟨fun i => restore_ready u (next i) v (good i),
      fun xs h => (restore_correct u _ v _).mpr (tr xs (fun i => (restore_correct u _ v _).mp (h i))),
      two,pos,fun i => (cert (next i)).symm ▸ live i,pop,?_,hd,?_⟩
    · change (∏ i,(machine f).certs (restoreNode u (next i))) ≤ (machine f).certs (restoreNode u z)
      simpa only [cert] using prod
    · exact hq

/-- Restore children while still counting scalar queries on the real profile. -/
theorem runInUnits_checked (u : Units (Fin n)) (s : Market n) (v : Fin n → Valuation)
    (f : Program n) (d : StageProgram s) {ρ : ℝ} {base fee : ℕ}
    (ok : ∀ o q, Completes (u.local id v) d o q →
      Checks b f (u.local id v) ρ base fee (ordinary (normalizeMarket u s)) o q)
    {o q} (run : Completes v (runInUnits u d) o q) : Checks b f v ρ base fee (ordinary s) o q := by
  obtain ⟨z,started,rfl⟩ := Completes.map_iff.mp run
  have paid := restore_checks u f v _ _ (ok _ _ (Completes.of_inUnits id u v d started))
  change Checks b f v ρ base fee (ordinary (restoreMarket u (normalizeMarket u s))) _ _ at paid
  rwa [restore_normalize] at paid

/-- A market uses its current bank as each participant's unit. Observers
outside the market keep their original units. -/
def marketUnits (s : Market n) (pos : PositiveBank s) : Units (Fin n) where
  amount j := if h : ∃ i,s.buyer i=j then total h.choose s.bank else 1
  positive j := by split <;> first | exact pos _ | norm_num

theorem own_unit (s : Market n) (pos : PositiveBank s) (i : Fin s.k) :
    (marketUnits s pos).amount (s.buyer i)=total i s.bank := by
  have h : ∃ j,s.buyer j=s.buyer i := ⟨i,rfl⟩
  change (if hh : ∃ j,s.buyer j=s.buyer i then total hh.choose s.bank else 1) = _
  rw [dif_pos h,s.buyer.injective h.choose_spec]

theorem local_units (s : Market n) (pos : PositiveBank s) :
    restrictedUnits (marketUnits s pos) s = bankUnits s pos := by
  cases h : restrictedUnits (marketUnits s pos) s with
  | mk a ha =>
    have eq : a = (bankUnits s pos).amount := funext fun i =>
      (congrArg (fun r : Units (Fin s.k) => r.amount i) h).symm.trans (own_unit s pos i)
    cases eq
    rfl

theorem local_normalized (s : Market n) (pos : PositiveBank s) (v : Fin n → Valuation) :
    s.localValues ((marketUnits s pos).local id v) = (bankUnits s pos).local s.buyer v := by
  funext i
  apply congrArg ((v (s.buyer i)).withScale ·)
  exact Subtype.ext (congrArg (·⁻¹) (own_unit s pos i))

theorem normalize_ready (s : Market n) (pos : PositiveBank s) (v : Fin n → Valuation) (valid : Market.Ready v s) :
    Market.Ready ((marketUnits s pos).local id v) (normalizeMarket (marketUnits s pos) s) := by
  let u := marketUnits s pos
  let t := normalizeMarket u s
  have w : t.localValues (u.local id v) = (restrictedUnits u s).local id (s.localValues v) := rfl
  have norm (i) : total i t.bank = 1 := by
    change total i (s.bank.map _) = 1
    rw [inRowUnits_total,show (restrictedUnits u s).amount i=total i s.bank from own_unit s pos i,div_self (pos i).ne']
  have amounts (i j : Fin s.k) : t.fixedAmount i j = s.fixedAmount i j := by
    change total i ((s.fixed j).map _) / total i t.bank = _
    rw [norm,div_one,inRowUnits_total]; exact congrArg (total i (s.fixed j) / ·) (own_unit s pos i)
  refine ⟨fun j => w ▸ inRowUnits_sound _ _ _ (valid.fixedSound j),
    w ▸ inRowUnits_sound _ _ _ valid.bankSound,fun _ i => by rw [norm]; norm_num,
    valid.feasible,fun i j edge => (amounts i j).le.trans ((valid.near i j edge).trans_eq (congrArg (· + _) (amounts i (s.incumbent i)).symm)),valid.elementary,?_⟩
  intro x
  change (∑ j, (atPoint x).cells ((s.fixed j).map _))+(atPoint x).cells (s.bank.map _) ≤ 1
  simp only [inRowUnits_content]; exact valid.disjoint x

end
end Cake.SingleLog.Markets
