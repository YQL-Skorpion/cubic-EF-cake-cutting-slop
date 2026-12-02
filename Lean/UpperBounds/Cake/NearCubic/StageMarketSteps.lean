import Cake.NearCubic.StageMarketStop
import Cake.NearCubic.StageMarketJoin
import Cake.NearCubic.StageRetire

/-! The stop, payment, and population-split constructors of the actual
guarded recursion, with its certificate and query accounts. -/
namespace Cake.NearCubic.Stage.Market
open Classical Finset Physical Matching Certificates Exchange
open scoped BigOperators
noncomputable section
variable {n : ℕ}
abbrev StageFn (n : ℕ) := Market n → Dialogue (Fin n) (Recursion.Step (Market n) (Allocation (Fin n)))
def machine (program : StageFn n) : Recursion.Machine (Fin n) (Market n) (Allocation (Fin n)) :=
  ⟨Market.k,count,program,fun _ => ∅⟩

theorem count_positive {s : Market n} {v} (ok : Ready v s) : 0<s.count := by
  letI : Nonempty (Fin s.k) := ⟨⟨0,s.positive⟩⟩
  letI := exists_certificate s.graph s.incumbent ok.feasible (ok.elementary s.incumbent ok.feasible)
  exact Fintype.card_pos

theorem stop_certified (program : StageFn n) {s : Market n} {v} (ok : Ready v s) (one : s.k=1)
    {ρ base fee : ℝ} (base0 : 0≤base) :
    Recursion.Certified (machine program) (Ready v) (Correct v) ρ base fee s
      (.done s.singletonAllocation) 0 :=
  ⟨singleton_correct v ok one,s.positive,count_positive ok,by simp; positivity⟩

theorem retirement_certified (program : StageFn n) {s : Market n} (v : Fin n → Valuation)
    (ok : Ready v s) (large : 1<s.k) {out : Grants s.k} (M : Equiv.Perm (Fin s.k))
    (u : ℝ) {r : Fin s.k} {p : Fin s.k → ℝ}
    (paid : PaySpec (s.localValues v) s.bank r p s.graph (marked s.graph s.fixedAmount M u)
      s.fixedAmount M (tolerance s.k) (u/(s.k:ℝ)) (out,none))
    (el : Elementary (remaining s.graph s.fixedAmount M u)) (l : ℕ) (lp : 0<l)
    (hits : s.count≤l*(univ.filter (Broken s.graph s.fixedAmount M u)).card)
    {q : ℕ} {base fee : ℝ} (cost : (q:ℝ)≤base*(s.k:ℝ)^2) :
    Recursion.Certified (machine program) (Ready v) (Correct v) (1-1/(l:ℝ)) base fee s
      (.retire (s.afterPay out (marked s.graph s.fixedAmount M u) M)) q := by
  letI : NeZero s.k := ⟨Nat.ne_of_gt s.positive⟩
  let next := s.afterPay out (marked s.graph s.fixedAmount M u) M
  have good : Ready v next := afterPay_ready s v ok large paid el
  have cnt := remaining_count s.graph s.fixedAmount M u l hits
  change l*next.count+s.count≤l*s.count at cnt
  have cast : (l:ℝ)*next.count+s.count≤(l:ℝ)*s.count := by exact_mod_cast cnt
  have lp' : 0<(l:ℝ) := by exact_mod_cast lp
  refine ⟨good,afterPay_correct s v ok large paid,count_positive ok,count_positive good,rfl,?_,cost⟩
  change (next.count:ℝ) ≤ (1-1/(l:ℝ))*s.count
  field_simp [lp'.ne']; nlinarith

theorem Division.split_certified (program : StageFn n) {s : Market n} (d : Division s) (v : Fin n → Valuation)
    (old : Ready v s) (t2 : 2≤d.t) (ready : ∀ b, Ready v (d.child b))
    (geomFlow : ∀ x, d.Flow (atPoint x)) (valFlow : ∀ w, d.Flow (byValue w))
    (sub : ∀ b x y, d.graph b x y → s.graph (d.row b x) (d.lab b y)) (defend : d.Defends v)
    {q : ℕ} {ρ base fee : ℝ} (cost : (q:ℝ)≤base*(s.k:ℝ)^2+fee*(s.k:ℝ)^2*d.t*(1+(s.k.log2:ℝ))^2) :
    Recursion.Certified (machine program) (Ready v) (Correct v) ρ base fee s
      (.split d.t d.child d.join) q := by
  letI : Nonempty (Fin d.t) := ⟨⟨0,by omega⟩⟩
  letI (b : Fin d.t) : Nonempty (Fin (d.size b)) := ⟨⟨0,d.positive b⟩⟩
  have sizes := Fintype.card_congr d.buyers
  have count := named_partition_count d.buyers d.labels d.graph s.graph old.elementary sub
  exact ⟨ready,d.correct v old.disjoint geomFlow valFlow sub defend,t2,d.positive,fun b => count_positive (ready b),
    by simpa [machine,Fintype.card_sigma] using sizes,count,cost⟩

end
end Cake.NearCubic.Stage.Market
