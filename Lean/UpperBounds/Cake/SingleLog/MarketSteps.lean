import Cake.SingleLog.Schedule
import Cake.SingleLog.GraphPotential
import Cake.SingleLog.QueryBound
import Cake.NearCubic.StageMarketSteps

/-! Physical market states for the single-logarithm recursion. An instruction
retains both the unspent rate and the particular two-way partition. Its debt is
the cubic decrease of that very partition. Raw zero-bank rows retain a favorite
in their original units. -/
namespace Cake.SingleLog.Markets
open NearCubic NearCubic.Stage NearCubic.Physical NearCubic.Matching NearCubic.Certificates
open NearCubic.Frontier NearCubic.Recursion NearCubic.Dialogue
open Classical Finset
noncomputable section
variable {n : ℕ}

structure Instruction (k : ℕ) where
  side : Fin k → Bool
  rate : Fin k → ℝ
  margin : ℝ

def Instruction.charge {k : ℕ} (p : Instruction k) :=
  k^3 - ((univ.filter (fun i => p.side i = true)).card^3 +
         (univ.filter (fun i => p.side i = false)).card^3)

structure Node (n : ℕ) where
  market : Market n
  prescribed : Option (Instruction market.k)

def Node.debt (z : Node n) := z.prescribed.elim 0 Instruction.charge

/-- Ordinary input, including a buyer who gives the whole active bank zero value. -/
structure Eligible (v : Fin n → Valuation) (s : Market n) : Prop where
  fixedSound : ∀ j, Sound (s.localValues v) (s.fixed j)
  bankSound : Sound (s.localValues v) s.bank
  feasible : Feasible s.graph s.incumbent
  near : NearFavorite s.graph s.fixedAmount s.incumbent (tolerance s.k)
  nullFavorite : ∀ i, total i s.bank = 0 → ∀ j, s.graph i j →
    total i (s.fixed j) ≤ total i (s.fixed (s.incumbent i))
  disjoint : ∀ x, s.sheet (atPoint x) ≤ 1

/-- The old ledger can be provisionally parked. Only the physical records
and nonoverlap are needed when a verified fractional seed is already known. -/
structure Recorded (v : Fin n → Valuation) (s : Market n) : Prop where
  fixedSound : ∀ j, Sound (s.localValues v) (s.fixed j)
  bankSound : Sound (s.localValues v) s.bank
  disjoint : ∀ x, s.sheet (atPoint x) ≤ 1

theorem Eligible.recorded {v : Fin n → Valuation} {s : Market n} (ok : Eligible v s) : Recorded v s :=
  ⟨ok.fixedSound,ok.bankSound,ok.disjoint⟩

theorem eligible_of_pending {v : Fin n → Valuation} {s : Market n} (h : Market.Pending v s) :
    Eligible v s := by
  refine ⟨h.fixedSound,h.bankSound,h.feasible,h.near,?_,h.disjoint⟩
  intro i zero j _
  by_cases large : 1 < s.k
  · exact ((h.bankPositive large i).ne' zero).elim
  · have e : j = s.incumbent i := Fin.ext (by have := j.isLt; have := (s.incumbent i).isLt; omega)
    rw [e]

def Node.ready (b : ℕ) (v : Fin n → Valuation) (z : Node n) :=
  Eligible v z.market ∧ ∀ p, z.prescribed = some p →
    let s := z.market
    (∀ i, 0 < total i s.bank) ∧ 0 < p.margin ∧ p.margin ≤ 3/4 ∧
    Schedule.lambda b s.k ^ 30 ≤ p.margin ∧
    (∀ j, 0 ≤ p.rate j) ∧ (∑ j, p.rate j) ≤ 1/4 ∧
    (∃ i j, p.side i ≠ p.side j) ∧
    (∀ i j, s.graph i (s.incumbent j) → p.side i = p.side j →
      s.fixedAmount i (s.incumbent j) + p.rate (s.incumbent j) ≤
        s.fixedAmount i (s.incumbent i) + p.rate (s.incumbent i) + tolerance s.k*p.margin) ∧
    (∀ i j, s.graph i (s.incumbent j) → p.side i ≠ p.side j →
      s.fixedAmount i (s.incumbent j) + p.rate (s.incumbent j) + 4*p.margin ≤
        s.fixedAmount i (s.incumbent i) + p.rate (s.incumbent i))

def ordinary (s : Market n) : Node n := ⟨s,none⟩
theorem ordinary_ready {b : ℕ} {v : Fin n → Valuation} {s : Market n} (h : Eligible v s) :
    (ordinary s).ready b v := ⟨h,fun _ eq => by cases eq⟩

abbrev Program (n : ℕ) := Node n → Dialogue (Fin n) (Step (Node n) (Allocation (Fin n)))
def machine (f : Program n) : Machine (Fin n) (Node n) (Allocation (Fin n)) :=
  ⟨fun z => z.market.k,fun z => GraphPotential.potential z.market,f,fun _ => ∅⟩

abbrev Checks (b : ℕ) (program : Program n) (v : Fin n → Valuation) (ρ : ℝ) (base fee : ℕ) :=
  StageChecks (machine program) Node.debt (Node.ready b v) (fun z => Market.Correct v z.market) ρ base fee

theorem terminal (b : ℕ) (f : Program n) (v : Fin n → Valuation) (s : Market n) (ok : Eligible v s)
    (one : s.k=1) (ρ : ℝ) (base fee : ℕ) :
    Checks b f v ρ base fee (ordinary s) (.done s.singletonAllocation) 0 := by
  have same (i j : Fin s.k) : i=j := Fin.ext (by have := i.isLt; have := j.isLt; omega)
  have elem : Elementary s.graph := by intro _ _ i j; rw [same i j]
  have r : Market.Ready v s := ⟨ok.fixedSound,ok.bankSound,fun large => by omega,ok.feasible,
    ok.near,elem,ok.disjoint⟩
  exact ⟨Market.singleton_correct v r one,s.positive,GraphPotential.positive s.incumbent ok.feasible,
    rfl,Nat.zero_le _⟩

/-- Transfer a previously checked elementary ordinary retirement to the new account. -/
theorem retirement (b : ℕ) (f : Program n) (older : Market.StageFn n) (v : Fin n → Valuation)
    (s next : Market n) (elem : Elementary s.graph) {ρ feeOld : ℝ} {q base fee : ℕ}
    (paid : Certified (Market.machine older) (Market.Ready v) (Market.Correct v) ρ base feeOld s (.retire next) q) :
    Checks b f v ρ base fee (ordinary s) (.retire (ordinary next)) q := by
  obtain ⟨ok,transfer,oldCount,newCount,pop,less,bill⟩ := paid
  change 0 < s.count at oldCount
  change 0 < next.count at newCount
  change (next.count:ℝ) ≤ ρ*s.count at less
  change (q:ℝ) ≤ (base:ℝ)*(s.k:ℝ)^2 at bill
  refine ⟨ordinary_ready (eligible_of_pending ok.pending),transfer,?_,?_,pop,?_,rfl,?_⟩
  · change 0 < GraphPotential.potential s
    rwa [GraphPotential.elementary elem]
  · change 0 < GraphPotential.potential next
    rwa [GraphPotential.elementary ok.elementary]
  · change (GraphPotential.potential next:ℝ) ≤ ρ*GraphPotential.potential s
    rwa [GraphPotential.elementary ok.elementary,GraphPotential.elementary elem]
  · exact_mod_cast bill

/-- A concrete division with arbitrary child graphs pays its debt immediately
and carries the checked allocations back to their original global buyer names. -/
theorem division_of_recorded (exponent : ℕ) (f : Program n) (v : Fin n → Valuation) (z : Node n)
    (d : Market.Division z.market) (orders : ∀ b, Option (Instruction (d.size b)))
    (two : 2≤d.t) (before : Recorded v z.market)
    (after : ∀ b, (Node.mk (d.child b) (orders b)).ready exponent v)
    (geomFlow : ∀ x, d.Flow (atPoint x)) (valFlow : ∀ w, d.Flow (byValue w))
    (sub : ∀ b i j, d.graph b i j → z.market.graph (d.row b i) (d.lab b j)) (defend : d.Defends v)
    {q base fee : ℕ} {ρ : ℝ} (incoming : z.debt ≤ decrease z.market.k d.size)
    (bill : q ≤ base*z.market.k^2 + fee*logFactor z.market.k*
      (decrease z.market.k d.size + ∑ b, (Node.mk (d.child b) (orders b)).debt)) :
    Checks exponent f v ρ base fee z (.split d.t (fun b => ⟨d.child b,orders b⟩) d.join) q := by
  letI : Nonempty (Fin d.t) := ⟨⟨0,by omega⟩⟩
  let p : Parts n := ⟨Fin d.t,inferInstance,inferInstance,d.child,d.join⟩
  let tiles : Cover z.market p := ⟨d.buyers,d.labels,sub⟩
  exact ⟨after,d.correct v before.disjoint geomFlow valFlow sub defend,two,d.positive,
    fun b => GraphPotential.positive _ (after b).1.feasible,tiles.population,GraphPotential.split tiles,
    incoming,bill⟩

theorem division_of_eligible (exponent : ℕ) (f : Program n) (v : Fin n → Valuation) (z : Node n)
    (d : Market.Division z.market) (orders : ∀ b, Option (Instruction (d.size b)))
    (two : 2≤d.t) (before : Eligible v z.market)
    (after : ∀ b, (Node.mk (d.child b) (orders b)).ready exponent v)
    (geomFlow : ∀ x, d.Flow (atPoint x)) (valFlow : ∀ w, d.Flow (byValue w))
    (sub : ∀ b i j, d.graph b i j → z.market.graph (d.row b i) (d.lab b j)) (defend : d.Defends v)
    {q base fee : ℕ} {ρ : ℝ} (incoming : z.debt ≤ decrease z.market.k d.size)
    (bill : q ≤ base*z.market.k^2 + fee*logFactor z.market.k*
      (decrease z.market.k d.size + ∑ b, (Node.mk (d.child b) (orders b)).debt)) :
    Checks exponent f v ρ base fee z (.split d.t (fun b => ⟨d.child b,orders b⟩) d.join) q :=
  division_of_recorded exponent f v z d orders two before.recorded after geomFlow valFlow sub defend incoming bill

/-- Specialization to a market with a checked incoming order. -/
theorem division (exponent : ℕ) (f : Program n) (v : Fin n → Valuation) (z : Node n)
    (d : Market.Division z.market) (orders : ∀ b, Option (Instruction (d.size b)))
    (two : 2≤d.t) (before : z.ready exponent v)
    (after : ∀ b, (Node.mk (d.child b) (orders b)).ready exponent v)
    (geomFlow : ∀ x, d.Flow (atPoint x)) (valFlow : ∀ w, d.Flow (byValue w))
    (sub : ∀ b i j, d.graph b i j → z.market.graph (d.row b i) (d.lab b j)) (defend : d.Defends v)
    {q base fee : ℕ} {ρ : ℝ} (incoming : z.debt ≤ decrease z.market.k d.size)
    (bill : q ≤ base*z.market.k^2 + fee*logFactor z.market.k*
      (decrease z.market.k d.size + ∑ b, (Node.mk (d.child b) (orders b)).debt)) :
    Checks exponent f v ρ base fee z (.split d.t (fun b => ⟨d.child b,orders b⟩) d.join) q :=
  division_of_eligible exponent f v z d orders two before.1 after geomFlow valFlow sub defend incoming bill

/-- With concrete verified market programs the initial state, terminal
allocation specification, graph count and entire global recursion are fixed. -/
def localStages (b : ℕ) (hn : 0<n) (program : Program n) {ρ : ℝ} {base fee : ℕ}
    (verified : ∀ v z, z.ready b v → ∀ out q, Completes v (program z) out q →
      Checks b program v ρ base fee z out q) : LocalStages n ρ base fee where
  State := Node n
  machine := machine program
  debt := Node.debt
  initial := ordinary (Market.initial hn)
  population := rfl
  initialCount := GraphPotential.initial hn
  ready := Node.ready b
  correct v z := Market.Correct v z.market
  start v norm := ordinary_ready (eligible_of_pending (Market.initial_ready hn v norm).pending)
  finish v X := Market.initial_complete hn v X
  step := verified

theorem from_market_programs (b : ℕ) {ρ : ℝ} {base fee : ℕ} (hρ : 0<ρ) (lt : ρ<1)
    (program : ∀ n, 0<n → Program n)
    (ok : ∀ n hn v z, z.ready b v → ∀ out q, Completes v (program n hn z) out q →
      Checks b (program n hn) v ρ base fee z out q) : UpperBound :=
  upper_bound_of_stages hρ lt (fun n hn => ⟨localStages b hn (program n hn) (ok n hn)⟩)

end
end Cake.SingleLog.Markets
