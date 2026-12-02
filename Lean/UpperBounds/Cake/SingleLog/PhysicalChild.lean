import Cake.SingleLog.PhysicalConservation
import Cake.SingleLog.RoundingPrepare
import Cake.NearCubic.StageMarketSplit
import Cake.NearCubic.FlattenSeed

/-! Construct the prescribed child's prepared group-division input on its
actual interval bank. Every cell keeps its endpoints, and each child buyer's
recorded values are expressed in units of that buyer's bank value. -/
namespace Cake.SingleLog.PhysicalSplit
open Cake.NearCubic Cake.NearCubic.Physical Cake.NearCubic.Stage
open Cake.SingleLog.Preparation Finset Classical
noncomputable section
variable {n m a : ℕ}

/-- The child's unspent rate before the new preparatory rematching. -/
def ChildPlan.unspent {G : Fin m → Fin m → Prop} {fixed : Fin m → Fin m → ℝ}
    {side : Fin m → Bool} {τ β : ℝ} (seed : ChildPlan G fixed side τ β) :=
  1-∑ j, seed.rate j

theorem ChildPlan.reserve {G : Fin m → Fin m → Prop} {fixed : Fin m → Fin m → ℝ}
    {side : Fin m → Bool} {τ β : ℝ} (seed : ChildPlan G fixed side τ β) :
    3/4 ≤ seed.unspent := by dsimp only [ChildPlan.unspent]; linarith [seed.spent]

/-- Repeat the same seed rates on all components of the child's actual bank.
The new matching and rates satisfy the cheap and expensive division interfaces. -/
theorem ChildPlan.prepare [NeZero m] {G : Fin m → Fin m → Prop} {fixed : Fin m → Fin m → ℝ}
    {side : Fin m → Bool} {β : ℝ} (seed : ChildPlan G fixed side (Preparation.tolerance m) β)
    (D : Fin a → Cell m) (normalized : ∀ i, (∑ z, (D z).mass i)=1)
    (openId : ∀ i, G i i) (P : ℕ) (large : 1000*m ≤ P) (β0 : 0 < β) (small : β ≤ 3/4) :
    Nonempty (Ready (positiveNames m) side G D fixed seed.unspent β (β/(P:ℝ)^3)) := by
  have calcValue (i j : Fin m) : value D (fun _ l => seed.rate l) fixed i j =
      fixed i j + seed.rate j := by
    simp only [value, ← mul_sum,normalized,mul_one]
  apply Preparation.prepare (positiveNames m) side G D fixed (fun _ j => seed.rate j) _ _ P
    large β0 (small.trans seed.reserve) normalized (fun _ j => seed.nonneg j)
    (fun _ => by dsimp only [ChildPlan.unspent]; ring) openId
  · intro i j edge same
    simp only [positiveNames_apply,calcValue]
    exact seed.internal i j edge same
  · intro i j edge diff
    simp only [positiveNames_apply,calcValue]
    exact seed.apart i j edge diff
  · simp [positives_all]

/-- The actual chart of a child, including the original buyer names used when
lifting its Robertson–Webb queries. -/
structure ChildCharts (n m : ℕ) where
  row : Fin m → Fin n
  bank : Stock n
  owned : Fin m → Stock n
  positive : ∀ i, 0 < total (row i) bank

namespace ChildCharts
variable (C : ChildCharts n m)
def unit : NearCubic.Units (Fin m) := ⟨_,C.positive⟩
def localStock (xs : Stock n) : Stock m := (Market.restrictStock C.row xs).map (inRowUnits C.unit)
def localBank := C.localStock C.bank
def atom (z : Fin C.localBank.length) := C.localBank.get z
def fixed (i j : Fin m) : ℝ := total i (C.localStock (C.owned j))

theorem stock_value (xs : Stock n) (i : Fin m) :
    total i (C.localStock xs) = total (C.row i) xs / total (C.row i) C.bank := by
  rw [localStock,inRowUnits_total,Market.restrict_total]; rfl

theorem stock_content {A : Type*} [AddCommMonoid A] (w : Content A) (xs : Stock n) :
    w.cells (C.localStock xs) = w.cells xs :=
  (inRowUnits_content w _ _).trans (Market.restrict_content ..)

theorem stock_sound (v : Fin n → Valuation) (xs : Stock n) (ok : Sound v xs) :
    Sound (C.unit.local C.row v) (C.localStock xs) :=
  inRowUnits_sound _ (v ∘ C.row) _ (Market.restrict_sound _ _ v ok)

theorem atom_sound (v : Fin n → Valuation) (ok : Sound v C.bank) :
    ∀ z, Sound (C.unit.local C.row v) [C.atom z] := by
  intro z b mem i
  obtain rfl := List.mem_singleton.mp mem
  exact C.stock_sound v _ ok _ (List.get_mem ..) _

/-- A query on the normalized interval list uses the exact same occupied cake
as the original physical child bank. -/
theorem atom_content {A : Type*} [AddCommMonoid A] (w : Content A) :
    (∑ z, w.cells [C.atom z]) = w.cells C.bank := by
  calc
    (∑ z, w.cells [C.atom z]) = ∑ z, w.weight (C.atom z).interval := by
      simp only [Content.cells,Content.chart,List.map_singleton,List.sum_singleton]
    _ = (C.localBank.map (fun c => w.weight c.interval)).sum :=
      sum_atom_list C.localBank (fun c => w.weight c.interval)
    _ = w.cells C.localBank := by simp only [Content.cells,Content.chart,List.map_map,Function.comp_def]
    _ = w.cells C.bank := C.stock_content w C.bank

theorem atom_distinct (one : ∀ x, (atPoint x).cells C.bank ≤ 1) :
    ∀ x, (∑ z, (atPoint x).cells [C.atom z]) ≤ 1 :=
  fun x => (C.atom_content _).trans_le (one x)

/-- Direct calls on the normalized child bank lift to scalar queries on the
original buyers at the same worst-case cost, for all legal replies. -/
theorem lift {T : Type*} {post : T → Prop} {q : ℕ} (v : Fin n → Valuation)
    (run : Dialogue (Fin m) T) (verified : Dialogue.Checked (C.unit.local C.row v) post q run) :
    Dialogue.Checked v post q (run.inUnits C.row C.unit) :=
  Dialogue.Checked.inUnits _ _ _ verified

theorem normalized (i : Fin m) : (∑ z, (C.atom z).mass i) = 1 := by
  rw [show (∑ z, (C.atom z).mass i) = total i C.localBank from
    sum_atom_list C.localBank (fun c => c.mass i),localBank,C.stock_value,div_self (C.positive i).ne']

theorem atom_count_positive [NeZero m] : 0 < C.localBank.length := by
  by_contra! wrong
  have len : C.localBank.length = 0 := by omega
  have : IsEmpty (Fin C.localBank.length) := len ▸ inferInstanceAs (IsEmpty (Fin 0))
  have h := C.normalized (0 : Fin m)
  simp at h

end ChildCharts

variable {I B : Type*} [Fintype I] {s : Stocks n I B}
    {G : I → I → Prop} {home : I → B} {d c τ β : ℝ}
    {X : Assignment s.leftValue d} {Y : Assignment s.rightValue d}

/-- The physical input for a named prescribed child, with no evaluation calls. -/
def Placement.childCharts (out : Placement s G home X Y c τ β) (child : Fin m ↪ I)
    (g : B) (inGroup : ∀ i, home (child i)=g) : ChildCharts n m where
  row i := s.row (child i)
  bank := s.bank g
  owned j := finalStock X Y c s.base s.left s.right s.payment out.baseMatch out.extraMatch (child j)
  positive i := by
    have p := out.bankPositive (child i); simpa only [Stocks.bankValue,inGroup] using p

/-- The preceding paid outcome supplies the prescribed next call with its actual
chart, an exact open matching, and the large reserve needed to run the next
expensive pass. Both groups must occur among the enumerated buyers. -/
theorem Placement.prepared_child [NeZero m] (out : Placement s G home X Y c τ β) (child : Fin m ↪ I)
    (g : B) (inGroup : ∀ i, home (child i)=g)
    (different : ∃ i j, decide (chooseFirst X Y c (child i)) ≠ decide (chooseFirst X Y c (child j)))
    (τbig : τ ≤ Preparation.tolerance m) (P : ℕ) (large : 1000*m ≤ P) (β0 : 0 < β) (small : β ≤ 3/4) :
    let C := out.childCharts child g inGroup
    let graph := fun i j => G (child i) (out.baseMatch (child j))
    let side := fun i => decide (chooseFirst X Y c (child i))
    ∃ S : ℝ, 3/4 ≤ S ∧ Nonempty (Ready (positiveNames m) side graph C.atom C.fixed S β (β/(P:ℝ)^3)) := by
  intro C graph side
  obtain ⟨seed⟩ := out.childPlan child (Preparation.tolerance m) τbig (fun i j => (inGroup i).trans (inGroup j).symm) different
  have fixedEq (i j : Fin m) : C.fixed i j =
      total (s.row (child i)) (finalStock X Y c s.base s.left s.right s.payment
        out.baseMatch out.extraMatch (child j)) / s.bankValue (child i) (home (child i)) := by
    rw [ChildCharts.fixed,C.stock_value]
    simp only [C,Placement.childCharts,Stocks.bankValue,inGroup]
  have physical : ChildPlan graph C.fixed side (Preparation.tolerance m) β := by
    simpa only [funext fun i => funext (fixedEq i)] using seed
  exact ⟨physical.unspent,physical.reserve,physical.prepare _ C.normalized
    (fun i => out.openMatch (child i)) P large β0 small⟩

end
end Cake.SingleLog.PhysicalSplit
