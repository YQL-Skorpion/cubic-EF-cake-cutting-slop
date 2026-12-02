import Cake.NearCubic.Invoices
import Cake.NearCubic.Gather

/-! Cross-read only the O(k) final witnesses of the two actual trials, and
choose which undisturbed trial to retain after the withdrawal race. -/
namespace Cake.NearCubic.CrossRead
open Cake.NearCubic.Physical Cake.NearCubic.Witness Cake.NearCubic.Pricing
noncomputable section
variable {n m : ℕ} {P : Type}

def read (C : P → List (Cell n)) (i : Fin n) (a : Piece P) : Dialogue (Fin n) ℝ :=
  (readPrefix i (C a.parent) a.left.position).bind fun x =>
    (readPrefix i (C a.parent) a.right.position).bind fun y => .ret (y-x)

def amount (v : Valuation) (C : P → List (Cell n)) (a : Piece P) :=
  chartPrefix v (C a.parent) a.right.position-chartPrefix v (C a.parent) a.left.position

theorem read_checked (v : Fin n → Valuation) (C : P → List (Cell n)) (i : Fin n) (a : Piece P)
    (sound : ∀ s, Sound v (C s)) : Dialogue.Checked v (fun t => t=amount (v i) C a) 2 (read C i a) := by
  apply (readPrefix_checked v i _ (sound _) _).bind (n:=1); rintro _ rfl
  apply (readPrefix_checked v i _ (sound _) _).bind (n:=0); rintro _ rfl; exact .ret rfl

theorem read_agrees (v : Fin n → Valuation) (C : P → List (Cell n)) (r i : Fin n) (a : Piece P)
    (good : Good v r i C a) : amount (v r) C a=ref a ∧ amount (v i) C a=val a := by
  simp only [amount,ref,val,good.2.1.1,good.2.1.2,good.2.2.1,good.2.2.2]
  constructor <;> trivial

structure Listed (P : Type) where
  trial : Bool
  left : Piece P
  right : Piece P

def observe (C : Bool → P → List (Cell n)) (w : Fin m → Listed P) : Dialogue (Fin n) (Fin m → Fin n → ℝ) :=
  Dialogue.gather m fun a => Dialogue.gather n fun i =>
    (read (C (w a).trial) i (w a).left).bind fun x =>
      (read (C (w a).trial) i (w a).right).bind fun y => .ret (x-y)

theorem observe_checked (v : Fin n → Valuation) (C : Bool → P → List (Cell n)) (w : Fin m → Listed P)
    (sound : ∀ t s, Sound v (C t s)) :
    Dialogue.Checked v (fun z => ∀ a i, z a i=amount (v i) (C (w a).trial) (w a).left -
      amount (v i) (C (w a).trial) (w a).right) (m*(n*4)) (observe C w) := by
  unfold observe
  apply Dialogue.gather_checked v m (n*4) _ (fun a (row : Fin n → ℝ) => ∀ i, row i=amount (v i) (C (w a).trial) (w a).left - amount (v i) (C (w a).trial) (w a).right)
  intro a
  apply Dialogue.gather_checked v n 4 _ (fun i (value : ℝ) => value = amount (v i) (C (w a).trial) (w a).left - amount (v i) (C (w a).trial) (w a).right)
  intro i
  apply (read_checked v _ i _ (sound _)).bind (n:=2); rintro _ rfl
  apply (read_checked v _ i _ (sound _)).bind (n:=0); rintro _ rfl; exact .ret rfl

/-- On a positive row, a winner is chosen from the observed list and so
records both the physical pair and the source trial. -/
def winner [NeZero m] (z : Fin m → Fin n → ℝ) (i : Fin n) : Fin m :=
  Classical.choose (Finset.univ.exists_max_image (fun a => |z a i|) Finset.univ_nonempty)

def D [NeZero m] (z : Fin m → Fin n → ℝ) (i : Fin n) := |z (winner z i) i|

theorem bounds [NeZero m] (z : Fin m → Fin n → ℝ) (a : Fin m) (i : Fin n) : |z a i| ≤ D z i :=
  (Classical.choose_spec (Finset.univ.exists_max_image (fun a => |z a i|) Finset.univ_nonempty)).2 _ (Finset.mem_univ _)

/-- (P3) for both tested layouts jointly; their witness lists need not
agree. A relabeling of either trial cannot change this observed bound. -/
theorem shortfalls [NeZero m] (z : Fin m → Fin n → ℝ) (delta : Bool → Fin n → ℝ) {N : ℝ} (np : 0<N)
    (tested : ∀ t i, 0<delta t i → ∃ a, delta t i/(8*N) ≤ |z a i|) :
    ∀ t i, delta t i ≤ 8*N*D z i := by
  intro t i
  by_cases pos : 0<delta t i
  · obtain ⟨a,large⟩ := tested t i pos
    have := (div_le_iff₀ (show 0<8*N by positivity)).mp (large.trans (bounds z a i)); linarith
  · exact (le_of_not_gt pos).trans (mul_nonneg (by positivity) (abs_nonneg _))

/-- A large discrepancy for the pivot exists in one source trial, and the
other trial is provably different, before any subpiece is transposed. -/
theorem source_choice [NeZero m] (w : Fin m → Listed P) (z : Fin m → Fin n → ℝ) (r pivot : Fin n)
    (B : Fin n → ℝ) {t K : ℝ} (reference : ∀ a, z a r=0)
    (upper : ∀ i, 0<B i → D z i/B i ≤ 1/K) (lower : t/2 ≤ D z pivot/B pivot) :
    ∃ (a : Fin m) (keep : Bool), keep≠(w a).trial ∧ z a r=0 ∧
      t/2 ≤ |z a pivot|/B pivot ∧ ∀ i, 0<B i → |z a i|/B i ≤ 1/K := by
  let a := winner z pivot
  refine ⟨a,!(w a).trial,by simp,reference a,lower,?_⟩
  intro i pos; exact (div_le_div_of_nonneg_right (bounds z a i) pos.le).trans (upper i pos)

end
end Cake.NearCubic.CrossRead
