import Cake.SingleLog.PreparedDivision
import Cake.SingleLog.RoundingMixed
import Cake.NearCubic.ScaledStock

/-! A complete query entry point on the original mixed profile. The cheap
round and all two-pass retries use ordinary queries in the old buyers' units.
Both returns deliver original-unit stock lists, a perfect matching, and the
branch-specific bound charged by the recursive stage. -/
namespace Cake.SingleLog.Preparation
open NearCubic NearCubic.Physical NearCubic.Rounding Finset
open Cake.SingleLog.Mint Cake.SingleLog.Balanced Cake.SingleLog.PhysicalSplit
noncomputable section
variable {k a b : ℕ} {B : Type*} [DecidableEq B]

/-- The prepared result is arithmetic on the recorded bank and old labels;
`prepareOnBank` constructs it from the original Section 1 hypotheses. -/
structure MixedCall (k a b : ℕ) (B : Type*) [DecidableEq B] where
  bank : Fin a → Cell k
  fixed : Fin k → Stock k
  old : Fin k → B
  graph : Fin k → Fin k → Prop
  unspent : ℝ
  margin : ℝ
  active : 0 < k
  margin_pos : 0 < margin
  fits : margin ≤ unspent
  funded : Rounding.stageScale (Schedule.populationScale b k) (Schedule.quarter b) ≤ margin ∨ 3/4 ≤ unspent
  ready : Ready (rowName bank) old graph (localBank bank) (normalizedFixed bank (fixedTable fixed))
    unspent margin (margin/(Schedule.populationScale b k : ℝ)^3)

namespace MixedCall
variable (x : MixedCall k a b B)

def data : DivisionData (positiveSet x.bank).card k a b B where
  name := rowName x.bank
  old := x.old
  graph := x.graph
  bank := localBank x.bank
  stock := localStock x.bank x.fixed
  table := normalizedFixed x.bank (fixedTable x.fixed)
  remaining := x.unspent
  margin := x.margin
  positive := x.active
  margin_pos := x.margin_pos
  margin_fits := x.fits
  funded := x.funded
  ready := x.ready

abbrev Raw := Attempts.DivisionReturn (positiveSet x.bank).card (k+x.data.groups) x.data.Result

/-- The source exposes the actual prescribed child and its physical matchings
on the expensive branch. The parcels on both branches have the parent row set. -/
structure Output (x : MixedCall k a b B) where
  source : x.Raw
  matching : Equiv.Perm (Fin k)
  grant : Fin k → Stock k
  bank : Fin x.data.groups → Stock k

def decode (r : x.Raw) : x.Output := match r with
  | .first p => ⟨r,x.ready.matching,
      fun j => inOriginal x.bank (p (Fin.castAdd x.data.groups j)),
      fun g => inOriginal x.bank (p (Fin.natAdd k g))⟩
  | .prepared a =>
    let p := a.value
    let grants := globalGrants p.menu p.grants x.ready.labels p.placed.baseMatch p.placed.extraMatch
    ⟨r,x.ready.finalMatch p.placed.baseMatch,fun j => inOriginal x.bank (grants j),
      fun g => inOriginal x.bank (p.pieces (groupColor g))⟩

variable [NeZero a] [NeZero (positiveSet x.bank).card]

def run : Dialogue (Fin k) (Option x.Output) :=
  (x.data.divide.inUnits (rowName x.bank) (rowUnits x.bank)).bind
    fun z => .ret (z.map x.decode)

structure Correct (v : Fin k → Valuation) (z : x.Output) : Prop where
  feasible : ∀ i, x.graph i (z.matching i)
  frozen : ∀ i, i ∉ positiveSet x.bank → z.matching i = i
  grants : ∀ j, Sound v (z.grant j)
  banks : ∀ b, Sound v (z.bank b)
  tiles : ∀ p, (∑ j, (atPoint p).cells (z.grant j)) + (∑ b, (atPoint p).cells (z.bank b)) =
    ∑ a, (atPoint p).cells [x.bank a]
  comparisons : OriginalDivision x.bank (fixedTable x.fixed) x.graph z.matching (groupCode (rowName x.bank) x.old)
    z.grant z.bank (tolerance k)

def Bill (v : Fin k → Valuation) (q : ℕ) : x.Raw → Prop
  | .first _ => q ≤ 16*DivisionData.factor (b:=b)*logFactor k*decrease k x.data.size
  | .prepared p =>
    let w := (rowUnits x.bank).local (rowName x.bank) v
    TestHistory w x.data.gap x.data.start p.signature p.tests ∧
    (∃ sig, p.width=(classes sig).card ∧ PaidFacts w x.data.working x.data.bank x.data.primary sig p.value ∧
      x.data.primary.card = x.data.size x.data.largest ∧ k < 2*x.data.primary.card) ∧
    q ≤ 512*DivisionData.factor (b:=b)*logFactor k*x.data.prescribedDecrease p.value

theorem run_spec (v : Fin k → Valuation)
    (unit : x.margin ≤ 1) (precision : Schedule.lambda b k^30 ≤ x.margin)
    (split : ∃ i j, groupCode (rowName x.bank) x.old i ≠ groupCode (rowName x.bank) x.old j)
    (sound : ∀ z, Sound v [x.bank z]) (fixedSound : ∀ j, Sound v (x.fixed j))
    (distinct : ∀ p, (∑ z, (atPoint p).cells [x.bank z]) ≤ 1)
    {out q} (branch : Dialogue.Completes v x.run out q) :
    ∃ r : x.Raw, out=some (x.decode r) ∧ x.Correct v (x.decode r) ∧ x.Bill v q r := by
  let name := rowName x.bank
  let u := rowUnits x.bank
  let w := u.local name v
  let d := x.data
  obtain ⟨source,path,rfl⟩ := Dialogue.Completes.map_iff.mp branch
  have localPath := Dialogue.Completes.of_inUnits name u v d.divide path
  have normalized := local_normalized x.bank
  have sf (j) : Sound w (d.stock j) := by
    intro y hy; obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hy
    exact local_sound name u v (z:=z) (fun p hp => (List.mem_singleton.mp hp) ▸ fixedSound j z hz)
      (localCell name u z) (by simp)
  have table (i j) : d.table (d.name i) j = total i (d.stock j) :=
    (localStock_value x.bank x.fixed i j).symm
  obtain ⟨r,eq,complete⟩ := d.divide_spec w unit precision split
    (fun z => local_sound name u v (sound z)) normalized distinct sf table localPath
  subst source
  refine ⟨r,rfl,?_⟩
  cases r with
  | first p =>
    obtain ⟨⟨pts,observed,favorites⟩,bill⟩ := complete
    have nullFav (i) (hi : i ∉ positives name) (j) (edge : x.graph i j) :
        fixedTable x.fixed i j ≤ fixedTable x.fixed i (x.ready.matching i) := by
      have h := x.ready.nullFavorite i hi j edge
      simpa only [normalizedFixed_null x.bank _ hi] using h
    obtain ⟨ledger,flow,outer⟩ := restore_success x.bank v (fixedTable x.fixed) x.graph x.ready.matching
      (groupCode name x.old) p (tolerance k) sound pts observed nullFav favorites
    refine ⟨⟨x.ready.openMatch,fun i no => x.ready.frozen i (by simpa only [name,names_exact] using no),
      fun j => ledger (Fin.castAdd _ j),fun g => ledger (Fin.natAdd _ g),?_,outer⟩,bill⟩
    intro y
    have h := flow y
    rw [Fin.sum_univ_add] at h
    exact h
  | prepared accepted =>
    obtain ⟨hist,⟨sig,width,facts,primary,majority⟩,bill⟩ := complete
    have nle : (positiveSet x.bank).card ≤ k := by simpa using (positiveSet x.bank).card_le_univ
    have phys := Schedule.physical (b:=b) x.active nle x.margin_pos unit
    have deg := (Schedule.bounds b k x.active).1
    have prec : Precision (k:ℝ) (Schedule.lambda b k) d.working.bank :=
      precision_from_power phys.2.2.1 (by exact_mod_cast x.active) (by omega) phys.1
    obtain ⟨feasible,fr,gs,bs,tiles,ok⟩ := paidOnBank x.bank x.old x.graph x.fixed x.ready
      d.working rfl rfl accepted.value v sound facts prec rfl
    exact ⟨⟨feasible,fr,gs,bs,tiles,ok⟩,hist,⟨sig,width,facts,primary,majority⟩,bill⟩

end MixedCall
end
end Cake.SingleLog.Preparation
