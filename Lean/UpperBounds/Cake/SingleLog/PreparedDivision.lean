import Cake.SingleLog.BalancedProposalExecution
import Cake.SingleLog.BalancedProposalGroups
import Cake.SingleLog.DivisionCharge
import Cake.SingleLog.Schedule

/-! The actual division dialogue of Sections 3–4, with a prepared fractional
bank, mixed positive and null buyers, and the manuscript's fixed schedule. -/
namespace Cake.SingleLog.Preparation
open NearCubic NearCubic.Physical NearCubic.Rounding Finset Classical
open Cake.SingleLog.Balanced Cake.SingleLog.PhysicalSplit Cake.SingleLog.Rounding
noncomputable section
variable {n k a b : ℕ} {B : Type*} [DecidableEq B]

/-- All fields are public inputs to a single division. Positive buyer names
and labels can differ, and the input may contain frozen null buyers. -/
structure DivisionData (n k a b : ℕ) (B : Type*) [DecidableEq B] where
  name : Fin n ↪ Fin k
  old : Fin k → B
  graph : Fin k → Fin k → Prop
  bank : Fin a → Cell n
  stock : Fin k → Stock n
  table : Fin k → Fin k → ℝ
  remaining : ℝ
  margin : ℝ
  positive : 0 < k
  margin_pos : 0 < margin
  margin_fits : margin ≤ remaining
  funded : stageScale (Schedule.populationScale b k) (Schedule.quarter b) ≤ margin ∨ 3/4 ≤ remaining
  ready : Ready name old graph bank table remaining margin (margin/(Schedule.populationScale b k : ℝ)^3)

namespace DivisionData
variable (d : DivisionData n k a b B)
abbrev groups := (occupied d.name d.old).card
abbrev labels := d.name.trans d.ready.matching.toEmbedding
abbrev home (i : Fin n) := groupCode d.name d.old (d.labels i)
abbrev edge (i j : Fin n) := d.graph (d.name i) (d.labels j)
abbrev start := startingClasses (fun i => d.old (d.name i))
abbrev size := groupSizes d.name d.old
abbrev largest [NeZero n] := largestGroup d.name d.old
abbrev primary [NeZero n] := groupBuyers d.name d.old d.largest
abbrev outside [NeZero n] := k-d.size d.largest
abbrev working := d.ready.familyBudget d.positive (Schedule.bounds b k d.positive).2.2.1
  (show 1≤Schedule.quarter b by unfold Schedule.quarter; omega) d.margin_pos d.margin_fits d.funded
abbrev bankPos := (group_scale d.positive (occupied_le d.name d.old)
  (Schedule.bounds b k d.positive).2.2.1 d.margin_pos).1
abbrev Result := PaidPlacement d.stock d.labels d.edge d.home
  (coarseAccuracy (Schedule.populationScale b k) (Schedule.degree b) d.margin)
  (Schedule.lambda b k) d.working.auxiliary (tolerance k)

def paid [NeZero n] [NeZero a] : Attempts.Attempt n d.Result := fun sig logs =>
  runExpensive d.working d.bank d.primary sig logs d.stock d.labels d.edge d.home
    (2*(classes sig).card) (Schedule.populationScale b k) (Schedule.degree b) d.margin (tolerance k)

theorem active_largest [NeZero n] (sig : Signature n) (grew : 8*(d.outside+1)<(classes sig).card) :
    d.primary.card = d.size d.largest ∧ k < 2*d.primary.card := by
  have nk : n≤k := by simpa using Fintype.card_le_of_injective d.name d.name.injective
  have csize : d.primary.card = d.size d.largest := by
    rcases whole_or_outside d.name d.old d.largest with all|empty
    · exact all
    · change n ≤ d.outside at empty
      have := classes_le sig
      omega
  have grow : 8*(k-d.primary.card+1)<(classes sig).card := by rw [csize]; exact grew
  exact ⟨csize,(overflow_pairs d.primary sig nk grow).2.1⟩

/-- The program itself has no access to the semantic valuation profile. -/
def divide [NeZero n] [NeZero a] : Dialogue (Fin n) (Option (Attempts.DivisionReturn n (k+d.groups) d.Result)) :=
  Attempts.divide (d.ready.first d.positive d.bankPos (8*(d.outside+1)) (Schedule.degree b)) d.paid

def FirstFacts (v : Fin n → Valuation) (pieces : Attempts.Pieces n (k+d.groups)) : Prop :=
  (∀ x, (∑ j, (atPoint x).cells (pieces j)) = ∑ z, (atPoint x).cells [d.bank z]) ∧
  (∀ j, Sound v (pieces j)) ∧
  FirstDivision.Protected (fun i => d.table (d.name i)) (fun i => d.labels i)
    (groupCode d.name d.old) (fun i => d.graph (d.name i))
    (fun j => pieces (Fin.castAdd d.groups j)) (fun z => pieces (Fin.natAdd k z)) (tolerance k)

def prescribedDecrease [NeZero n] (res : d.Result) : ℕ :=
  let H := (d.primary.filter (chooseFirst res.menu.first res.menu.second res.menu.threshold)).card
  let T := (d.primary.filter (fun i => ¬chooseFirst res.menu.first res.menu.second res.menu.threshold i)).card
  (H+T)^3-(H^3+T^3)

abbrev factor := Attempts.attemptFactor (Schedule.multiplier b) (Schedule.degree b)
abbrev gap := Schedule.lambda b k * coarseAccuracy (Schedule.populationScale b k) (Schedule.degree b) d.margin / (2*n)

/-- Every complete legal execution returns either a protected physical first
allocation or a paid placement with a genuine prescribed child division. The
query bound refers to the branch actually returned, including all retries. -/
theorem divide_spec [NeZero n] [NeZero a] (v : Fin n → Valuation)
    (marginUnit : d.margin ≤ 1) (precision : Schedule.lambda b k^30 ≤ d.margin)
    (split : ∃ i j, groupCode d.name d.old i ≠ groupCode d.name d.old j)
    (sound : ∀ z, Sound v [d.bank z]) (one : ∀ i, (∑ z, (d.bank z).mass i) = 1)
    (distinct : ∀ x, (∑ z, (atPoint x).cells [d.bank z]) ≤ 1)
    (fixedSound : ∀ j, Sound v (d.stock j))
    (recorded : ∀ i j, d.table (d.name i) j = total i (d.stock j))
    {out q} (path : Dialogue.Completes v d.divide out q) :
    ∃ result, out=some result ∧ match result with
      | .first p => d.FirstFacts v p ∧ q ≤ 16*factor (b:=b)*logFactor k*decrease k d.size
      | .prepared accepted => TestHistory v d.gap d.start accepted.signature accepted.tests ∧
        (∃ sig, accepted.width=(classes sig).card ∧
          PaidFacts v d.working d.bank d.primary sig accepted.value ∧
          d.primary.card = d.size d.largest ∧ k < 2*d.primary.card) ∧
        q ≤ 512*factor (b:=b)*logFactor k*d.prescribedDecrease accepted.value := by
  let P := Schedule.populationScale b k
  let deg := Schedule.degree b
  have nk : n≤k := by simpa using Fintype.card_le_of_injective d.name d.name.injective
  have tk := occupied_le d.name d.old
  have hk := d.positive
  have hn : 0<n := NeZero.pos _
  obtain ⟨deg12,plarge,klarge,Lpos⟩ := Schedule.bounds b k hk
  have phys := Schedule.physical (b:=b) hk nk d.margin_pos marginUnit
  obtain ⟨_,bankUnit,_,auxPos,auxFits,invoice,tau⟩ := phys
  have notAlone := groupSizes_lt d.name d.old split d.largest
  have hsize := groupSizes_le d.name d.old d.largest
  have hs : 0<d.outside := by change 0<k-groupSizes d.name d.old d.largest; omega
  have hsk : d.outside≤k := Nat.sub_le ..
  have maxSize (j) : d.size j ≤ k-d.outside := by
    have h := largest_spec d.name d.old j
    change groupSizes d.name d.old j ≤ groupSizes d.name d.old d.largest at h
    change groupSizes d.name d.old j ≤ k-(k-groupSizes d.name d.old d.largest)
    omega
  let usable (sig : Signature n) (log : List (PhysicalTest n)) :=
    TestHistory v d.gap d.start sig log ∧ 8*(d.outside+1)<(classes sig).card ∧ ValidLogs d.bank log
  let good (sig : Signature n) (_ : List (PhysicalTest n)) (res : d.Result) :=
    PaidFacts v d.working d.bank d.primary sig res ∧ d.primary.card = d.size d.largest ∧ k < 2*d.primary.card
  have hs0 : 8*(d.outside+1)≤P := by
    dsimp [P]
    omega
  have cheap := d.ready.first_checked v hk klarge d.margin_pos (8*(d.outside+1)) deg
    (by omega) plarge hs0 precision sound one
  let initialFacts : PassResult n (k+d.groups) → Prop := fun
    | .allocated pieces _ _ => d.FirstFacts v pieces
    | .overflow e log => TestHistory v d.gap d.start e log ∧ 8*(d.outside+1)<(classes e).card ∧ usable e log
  have initial (out : PassResult n (k+d.groups)) (cost : ℕ) (exec : Dialogue.Completes v
      (d.ready.first (P:=P) d.positive d.bankPos (8*(d.outside+1)) deg) out cost) :
      cost ≤ (factor (b:=b)*logFactor k*k^2)*(8*(d.outside+1)) ∧ initialFacts out := by
    obtain ⟨facts,length⟩ := exec.checked cheap
    refine ⟨length.trans (Attempts.cheap_budget (D:=deg) Lpos nk tk hk (by omega)),?_⟩
    clear exec
    cases out with
    | allocated pieces e tests => exact facts.2.2
    | overflow e tests => exact ⟨facts.1,facts.2.1,facts⟩
  have localProof (sig : Signature n) (log : List (PhysicalTest n)) (ready : usable sig log) :=
    by
      have width := classes_le sig
      have csize := (d.active_largest sig ready.2.1).1
      have grew : 8*(k-d.primary.card+1)<(classes sig).card := by rw [csize]; exact ready.2.1
      have size : 2*(classes sig).card ≤ P := by dsimp [P]; omega
      have fav (i j) (edge : d.edge i j) (same : d.home i=d.home j) := d.ready.favorite i (d.labels j) edge same
      have apart (i j) (edge : d.edge i j) (diff : d.home i≠d.home j) := d.ready.margin i (d.labels j) edge diff
      have eqBase : d.working.base = d.ready.base := rfl
      have eqLabel (i : Fin n) : d.ready.matching (d.name i) = d.labels i := rfl
      have run := runExpensive_checked d.working d.bank d.primary d.start sig log d.stock d.labels d.edge d.home
        (2*(classes sig).card) P deg d.margin (tolerance k) v (by omega) plarge nk (by dsimp [P]; omega)
        (by dsimp [P]; omega)
        size precision rfl rfl bankUnit auxPos auxFits invoice tau sound one distinct ready.2.2
        (same_group d.name d.old d.largest) grew fixedSound (fun i => d.ready.openMatch (d.name i))
        (fun i j edge same => by
          simpa only [value,recorded,eqBase,eqLabel,P] using fav i j edge same)
        (fun i j edge diff => by
          simpa only [value,recorded,eqBase,eqLabel,P] using apart i j edge diff) ready.1
      exact run
  have step (sig : Signature n) (logs : List (PhysicalTest n)) (ready : usable sig logs)
      (out : Attempts.Outcome n d.Result) (cost : ℕ) (exec : Dialogue.Completes v (d.paid sig logs) out cost) :
      Attempts.Report v d.gap sig (2*(classes sig).card) (good sig logs) out ∧
        cost ≤ (factor (b:=b)*logFactor k*k^2)*(classes sig).card := by
    obtain ⟨facts,length⟩ := exec.checked (localProof sig logs ready)
    have few := Attempts.history_length ready.1
    have pairs : (d.primary.image sig).card ≤ (classes sig).card :=
      card_le_card (image_mono _ (subset_univ d.primary))
    have wm : 0<(classes sig).card := by have := ready.2.1; omega
    refine ⟨?_,length.trans (Attempts.funded_budget (t:=d.groups) (D:=deg) Lpos nk tk hk wm (by omega) (by omega))⟩
    clear exec
    cases out with
    | overflow e tests => exact ⟨facts.1,facts.2.1⟩
    | done res e tests => exact ⟨facts.1,facts.2.2,d.active_largest sig ready.2.1⟩
  have advance sig logs e tests cost (ready : usable sig logs)
      (exec : Dialogue.Completes v (d.paid sig logs) (.overflow e tests) cost)
      (hist : TestHistory v d.gap sig e tests) (growth : 2*(classes sig).card < (classes e).card) :
      usable e (logs++tests) := by
    have newer := (exec.checked (localProof sig logs ready)).1.2.2
    refine ⟨ready.1.append hist,by have := ready.2.1; omega,?_⟩
    intro z mem
    exact (List.mem_append.mp mem).elim (ready.2.2 z) (newer z)
  have charge sig logs res (facts : good sig logs res) :
      k^2*(classes sig).card ≤ 256*d.prescribedDecrease res := facts.1.bill.2.2.2
  obtain ⟨result,eq,ok⟩ := Attempts.divide_charge d.start d.size (groupSizes_total d.name d.old) hs hsk
    maxSize (d.FirstFacts v) usable good d.prescribedDecrease _ d.paid
    (fun out cost p => by
      obtain ⟨a,x⟩ := initial out cost p
      refine ⟨a,?_⟩
      clear p
      cases out <;> exact x) step advance charge path
  refine ⟨result,eq,?_⟩
  cases result with
  | first p => exact ok
  | prepared p =>
    obtain ⟨hist,⟨sig,logs,w,facts⟩,cost⟩ := ok
    exact ⟨hist,⟨sig,w,facts⟩,cost⟩

end DivisionData
end
end Cake.SingleLog.Preparation
