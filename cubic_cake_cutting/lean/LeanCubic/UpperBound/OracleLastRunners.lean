import LeanCubic.UpperBound.OracleLastFillerBridge
import LeanCubic.UpperBound.OracleLastFine

/-!
# The last-scale trial runners

The trial loop (`OracleDenseLoop`) takes two last-scale trials as parameters, the direct sparse
trial (`DirectSparseRunner`) and the trial below the population cutoff (`SmallSubtreeRunner`). Both
are built from a completion step and a runner of the fine branch (`OracleLastDirectGlue`,
`OracleSmallSubtree`). We now plug in the calibrated filler (`OracleLastFillerBridge`) and the
assembled fine branch (`OracleLastFine`), which gives both runners without further hypotheses.

## Main results

* `smallSubtreeRunner : OracleDenseLoop.SmallSubtreeRunner`.
* `directSparseRunner : OracleDenseLoop.DirectSparseRunner`.
-/

namespace LeanCubic.UpperBound.OracleLastRunners

open LeanCubic LeanCubic.UpperBound

/-- **The trial below the population cutoff**, from the calibrated filler at stock size `m = 1`
and the fine branch at `m = 1`. -/
noncomputable def smallSubtreeRunner : OracleDenseLoop.SmallSubtreeRunner :=
  OracleSmallSubtree.mkSmallSubtreeRunner OracleLastFillerBridge.fillerFamily
    OracleLastFine.smallFineRunner

/-- **The direct sparse trial**, from the calibrated filler and the fine branch. -/
noncomputable def directSparseRunner : OracleDenseLoop.DirectSparseRunner :=
  OracleLastDirectGlue.mkDirectSparseRunner OracleLastFillerBridge.fillerProvider
    OracleLastFine.directFineRunner

end LeanCubic.UpperBound.OracleLastRunners
