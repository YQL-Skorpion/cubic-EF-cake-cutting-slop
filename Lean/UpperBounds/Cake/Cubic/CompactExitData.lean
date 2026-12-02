import Cake.Cubic.CompactRecordedSplit
import Cake.Cubic.CompactRepairController
import Cake.Cubic.StageOpening

/-! Proof-free arithmetic and output records for the compact exit. -/
namespace Cake.Cubic

open NearCubic NearCubic.Physical Market
open scoped Classical
noncomputable section

variable {n q : ℕ} [NeZero n]

abbrev CompactExitData (n q : ℕ) := CompactPreparedCoupons n q × CompactCouponBatch n
abbrev CompactExitBalanced (n q : ℕ) := CompactExitData n q × CompactFreshOutput n

def compactExitAwards (p : CompactExitData n q) : BankAwards n :=
  fun i => p.1.before i ++ p.2.award i

def compactExitScale (p : CompactExitData n q) (i : Fin n) : ℝ :=
  p.1.scale i / pricedRowValue p.1.scale i p.2.residue

def compactExitGamma (p : CompactExitData n q) : ℝ := CompactParameters.bufferFraction n (compactRecordedMargin p.1)

def compactExitLarge (p : CompactExitData n q) : Prop := 1 / (8 * (n : ℝ)) ≤ compactExitGamma p

def compactOpeningLarge (p : CompactExitData n q) : OpeningData n :=
  (compactExitAwards p, some (compactRecordedSide p.1,p.2.residue,compactExitScale p,compactRecordedMargin p.1))

def compactOpeningZero (p : CompactExitData n q) (bins : TaggedReferenceBins (Fin n) n) : OpeningData n :=
  (fun i => compactExitAwards p i ++ taggedBinsPhysical bins i, none)

def compactOpeningRepaired (p : CompactExitData n q) (repaired : DrainOutput n) : OpeningData n :=
  (fun i => compactExitAwards p i ++ repaired.1 i,
    some (compactRecordedSide p.1,repaired.2,compactExitScale p,compactRecordedMargin p.1))

end
end Cake.Cubic
