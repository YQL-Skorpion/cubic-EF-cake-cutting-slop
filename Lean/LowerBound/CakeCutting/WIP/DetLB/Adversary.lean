import CakeCutting.WIP.DetLB.Grid

/-!
# The adaptive adversary (paper: §"The adaptive transcript")

The adversary is a function from a protocol (and a state) to a result: either the protocol
output an allocation (`Res.fin`) or it would exceed the budget of `Q` prefix queries (`Res.exc`).

* Prefix queries (`PQ`): evaluation of `V` at a point, inversion of `V` at a target.
* Unselected agents answer uniformly.  At the end of block `g` (after `g k²` prefix queries)
  five least-queried unselected agents form group `g` (positive pair, negative pair, observer);
  their grid `init g` consists of `0,1` and their query points so far, with zero balances.
* A selected agent's query inside a cell of her group grid splits the cell; the new cell receives
  balance `h = c B^{-p}` (position rule `choosePos`, coefficient rule `chooseCoef`).
* Every split is logged (`Tr`), with a snapshot of the grid before the split.
-/

namespace CakeCutting.DetLB

open CakeCutting.Model Finset Classical

/-- Parameters of the construction. -/
structure Par where
  n : ℕ
  k : ℕ
  Q : ℕ
  D : ℕ
  B : ℕ
  η : ℝ

/-- Signs of the five members of a group: positive pair (0,1), negative pair (2,3), observer (4). -/
noncomputable def sgn (j : Fin 5) : ℝ := if j.val < 2 then 1 else if j.val < 4 then -1 else 0

lemma abs_sgn_le (j : Fin 5) : |sgn j| ≤ 1 := by
  unfold sgn; split_ifs <;> simp

/-- The public grid `P_g = {0,1} ∪ (query points up to the end of block g)`. -/
noncomputable def PsetOf (pub : ℕ → List ℝ) (g : ℕ) : Finset ℝ := insert 0 (insert 1 (pub g).toFinset)

/-- A logged transfer (split of a cell of group `grp`). -/
structure Tr where
  grp : ℕ
  pos : ℕ
  coef : ℕ
  src : ℕ
  s : ℝ
  y : ℝ
  right : Bool
  before : GGrid
  usedAt : Finset ℕ
  pset : Finset ℝ

/-- Adversary state. -/
structure St (n : ℕ) where
  cnt : ℕ
  nsel : ℕ
  role : Fin n → Option (ℕ × Fin 5)
  mem : ℕ → Fin 5 → Fin n
  qp : Fin n → List ℝ
  recent : Fin n → List ℝ
  allp : List ℝ
  pub : ℕ → List ℝ
  grid : ℕ → GGrid
  init : ℕ → GGrid
  gp : ℕ → Finset ℝ
  log : List Tr

/-- Prefix queries. -/
inductive PQ where
  | ev (x : ℝ)
  | inv (τ : ℝ)

/-- Result of the adversary. -/
inductive Res (n : ℕ) where
  | fin (A : Allocation n) (F : St n)
  | exc (F : St n)

def Res.st {n : ℕ} : Res n → St n
  | .fin _ F => F
  | .exc F => F

section
variable {n : ℕ}
/-- Used positions. -/
def used (st : St n) : Finset ℕ := (st.log.map Tr.pos).toFinset

/-- Current cumulative function of agent `a`. -/
noncomputable def agentV (st : St n) (a : Fin n) (x : ℝ) : ℝ :=
  match st.role a with
  | none => clamp01 x
  | some (g, j) => (st.grid g).Vσ (sgn j) x

end

namespace Par

variable (pr : Par)

/-- Unit of digit position `p`: `B^{-p}`. -/
noncomputable def unit (p : ℕ) : ℝ := (pr.B : ℝ) ^ (-(p : ℤ))

/-- Predictions of a grid (superset of the paper's `nℓ-1`, `ℓ ∈ 𝓛(P)`). -/
noncomputable def Pred (P : Finset ℝ) : Finset ℝ :=
  (P ×ˢ P).powerset.image (fun X => (pr.n : ℝ) * ∑ x ∈ X, (x.2 - x.1) - 1)

/-- Rule 2: no prediction rounded to `p` places has last digit `c` or `2c`. -/
def CoefRule (P : Finset ℝ) (p c : ℕ) : Prop :=
  ∀ y ∈ pr.Pred P, ∀ m : ℤ, |y - m * pr.unit p| < pr.unit p / 2 →
    m % (pr.B : ℤ) ≠ c ∧ m % (pr.B : ℤ) ≠ 2 * c

def GoodCoef (P : Finset ℝ) (p c : ℕ) : Prop := Odd c ∧ 1 ≤ c ∧ c ≤ pr.D ∧ pr.CoefRule P p c

/-- A position of group `g`. -/
def GrpPos (g p : ℕ) : Prop := 1 ≤ p ∧ (pr.Q + 2) ^ (pr.k - g) ∣ p

/-- Rule 1 candidates. -/
def ValidPos (used : Finset ℕ) (g : ℕ) (s : ℝ) (p : ℕ) : Prop :=
  pr.GrpPos g p ∧ p ∉ used ∧ (pr.D : ℝ) * pr.unit p < pr.η * s

noncomputable def choosePos (used : Finset ℕ) (g : ℕ) (s : ℝ) : ℕ :=
  if h : ∃ p, pr.ValidPos used g s p then Nat.find h else 0

noncomputable def chooseCoef (P : Finset ℝ) (p : ℕ) : ℕ :=
  if h : ∃ c, pr.GoodCoef P p c then Classical.choose h else 1

/-- Transferred amount. -/
noncomputable def h (τ : Tr) : ℝ := τ.coef * pr.unit τ.pos

/-- Grid after the split. -/
noncomputable def after (τ : Tr) : GGrid := τ.before.cut τ.src τ.y τ.right (pr.h τ)

/-- Id of the new cell. -/
def dst (τ : Tr) : ℕ := τ.before.N

/-- Length of the new cell `J`. -/
def jlen (τ : Tr) : ℝ := if τ.right then τ.before.hi τ.src - τ.y else τ.y - τ.before.lo τ.src

variable {n : ℕ}

/-- Perform a split of cell `i` of group `g` at `y` with position `p` and coefficient `c`. -/
noncomputable def doSplit (st : St n) (g i : ℕ) (s y : ℝ) (right : Bool) (p c : ℕ) : St n :=
  let τ : Tr := ⟨g, p, c, i, s, y, right, st.grid g, used st, PsetOf st.pub g⟩
  { st with
    grid := Function.update st.grid g (pr.after τ)
    log := st.log ++ [τ] }

/-- A prefix query of a member (sign `σ`) of group `g`: returns the new state and the query
point. -/
noncomputable def groupStep (st : St n) (g : ℕ) (σ : ℝ) : PQ → St n × ℝ
  | .ev x0 =>
    let x := clamp01 x0
    let G := st.grid g
    if hx : ∃ i, i < G.N ∧ G.lo i < x ∧ x < G.hi i then
      let i := Classical.choose hx
      let s := min (x - G.lo i) (G.hi i - x)
      let right := decide (G.hi i - x ≤ x - G.lo i)
      let p := pr.choosePos (used st) g s
      let c := pr.chooseCoef (PsetOf st.pub g) p
      (pr.doSplit st g i s x right p c, x)
    else (st, x)
  | .inv τ0 =>
    let τ := clamp01 τ0
    let G := st.grid g
    let y0 := if hy : ∃ y, (0 ≤ y ∧ y ≤ 1) ∧ G.Vσ σ y = τ then Classical.choose hy else 0
    if hy : ∃ i, i < G.N ∧ G.lo i < y0 ∧ y0 < G.hi i then
      let i := Classical.choose hy
      let L := τ - G.Vσ σ (G.lo i)
      let R := G.Vσ σ (G.hi i) - τ
      let s := min L R
      let right := decide (R ≤ L)
      let p := pr.choosePos (used st) g s
      let c := pr.chooseCoef (PsetOf st.pub g) p
      let jl := s - σ * (c * pr.unit p)
      let y := if right then G.hi i - jl else G.lo i + jl
      (pr.doSplit st g i s y right p c, y)
    else (st, y0)

/-- Insert a point into a grid (zero transfer). -/
noncomputable def insertPt (G : GGrid) (y : ℝ) : GGrid :=
  if hy : ∃ i, i < G.N ∧ G.lo i < y ∧ y < G.hi i then G.cut (Classical.choose hy) y true 0 else G

noncomputable def insertAll (G : GGrid) (l : List ℝ) : GGrid := l.foldl insertPt G

/-- Selection condition for group `g`: five distinct unselected agents with at most `k` queries
in the current block. -/
def SelOK (st : St n) (f : Fin 5 → Fin n) : Prop :=
  Function.Injective f ∧ (∀ j, st.role (f j) = none) ∧ ∑ j, (st.recent (f j)).length ≤ pr.k

noncomputable def selFun (st : St n) (g : ℕ) : Fin 5 → Fin n :=
  if h : ∃ f, pr.SelOK st f then Classical.choose h else st.mem g

/-- Query points of the selected agents. -/
def selPts (st : St n) (f : Fin 5 → Fin n) : List ℝ := (List.finRange 5).flatMap (fun j => st.qp (f j))

/-- End of block `g`: snapshot the public grid, select group `g`, build its grid. -/
noncomputable def endBlock (st : St n) (g : ℕ) : St n :=
  let f := pr.selFun st g
  let G0 := insertAll GGrid.triv (selPts st f)
  { st with
    nsel := g
    role := fun a => if hj : ∃ j, f j = a then some (g, Classical.choose hj) else st.role a
    mem := Function.update st.mem g f
    recent := fun _ => []
    pub := Function.update st.pub g st.allp
    grid := Function.update st.grid g G0
    init := Function.update st.init g G0
    gp := Function.update st.gp g (insert 0 (insert 1 (selPts st f).toFinset)) }

/-- Record the query point of agent `a` and count the query. -/
def record (st : St n) (a : Fin n) (y : ℝ) : St n :=
  { st with
    cnt := st.cnt + 1
    qp := Function.update st.qp a (y :: st.qp a)
    recent := Function.update st.recent a (y :: st.recent a)
    allp := y :: st.allp }

/-- End the block if the count is a multiple of `k²`. -/
noncomputable def maybeEnd (st : St n) : St n :=
  if pr.k ^ 2 ∣ st.cnt ∧ st.cnt ≤ pr.Q then pr.endBlock st (st.cnt / pr.k ^ 2) else st

/-- One prefix query of agent `a`. -/
noncomputable def pstep (st : St n) (a : Fin n) (q : PQ) : St n × ℝ :=
  let r : St n × ℝ := match st.role a with
    | none => (st, match q with | .ev x => clamp01 x | .inv τ => clamp01 τ)
    | some (g, j) => pr.groupStep st g (sgn j) q
  (pr.maybeEnd (record r.1 a r.2), r.2)

/-- One RW query: returns the answer and the new state. -/
noncomputable def rwStep (st : St n) (a : Fin n) : Query → ℝ × St n
  | .eval x y =>
    let s1 := (pr.pstep st a (.ev x)).1
    let s2 := (pr.pstep s1 a (.ev y)).1
    (agentV s2 a y - agentV s2 a x, s2)
  | .cut x α =>
    let s1 := (pr.pstep st a (.ev x)).1
    let u := agentV s1 a x
    let r := pr.pstep s1 a (.inv (min (u + max α 0) 1))
    (r.2, r.1)

/-- Select all remaining groups (when the protocol stops early). -/
noncomputable def finalize (st : St n) : St n :=
  (List.range' (st.nsel + 1) (pr.k - st.nsel)).foldl pr.endBlock st

/-- The adversary. -/
noncomputable def adv : Protocol n → St n → Res n
  | .output A, st => .fin A (pr.finalize st)
  | .query a q k, st =>
    if st.cnt + 2 ≤ pr.Q then adv (k (pr.rwStep st a q).1) (pr.rwStep st a q).2 else .exc st

/-- Initial state. -/
noncomputable def st0 (a0 : Fin n) : St n where
  cnt := 0
  nsel := 0
  role := fun _ => none
  mem := fun _ _ => a0
  qp := fun _ => []
  recent := fun _ => []
  allp := []
  pub := fun _ => []
  grid := fun _ => GGrid.triv
  init := fun _ => GGrid.triv
  gp := fun _ => {0, 1}
  log := []

end Par

/-- A valuation from a cumulative function satisfying the axioms (uniform otherwise). -/
noncomputable def toVal (f : ℝ → ℝ) : Valuation :=
  if h : Continuous f ∧ (∀ x, f (clamp01 x) = f x) ∧ f 0 = 0 ∧ f 1 = 1 ∧
      (∀ x y, 0 ≤ x → x ≤ y → y ≤ 1 → f x ≤ f y) then
    mkVal f h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2
  else Valuation.uniform

lemma toVal_V {f : ℝ → ℝ} (h : Continuous f ∧ (∀ x, f (clamp01 x) = f x) ∧ f 0 = 0 ∧ f 1 = 1 ∧
      (∀ x y, 0 ≤ x → x ≤ y → y ≤ 1 → f x ≤ f y)) : (toVal f).V = f := by
  unfold toVal; rw [dite_eq_left h]; rfl

/-- The realized profile of a state. -/
noncomputable def profOf {n : ℕ} (st : St n) : Profile n :=
  fun a => toVal (agentV st a)

end CakeCutting.DetLB
