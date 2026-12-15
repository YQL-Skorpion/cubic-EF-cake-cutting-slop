import LeanAlmostCubic.Section4.OrdinaryStageProg
import LeanAlmostCubic.Section5.ProtocolCore
import LeanAlmostCubic.Section5.DivisionBridge

/-!
# Section 5: The End-to-End Protocol (Theorem 1)

Connects the ordinary stage runner of Section 4 (`Section4.ordinaryStageRunner`) and the
group division runner of Section 2 (`Section5.divisionRunner`) to the global driver
`Section5.near_cubic_protocol_of_runners` (PDF p. 14), discharging Theorem 1 (PDF p. 1).
-/

namespace LeanAlmostCubic.Section5

/-- **Theorem 1** (p. 1, proof p. 14): instantiated with the concrete Section 4 ordinary-stage
runner and Section 2 group-division runner. -/
theorem near_cubic_protocol_proof :
    ∃ (C_q C_a d : ℕ), ∀ n : ℕ, 1 ≤ n →
      ∃ P : RWProg n,
        RunsWithinQueriesAndOps P
          (Nat.floor ((C_q : ℝ) * (n : ℝ) ^ 3 * Real.log (2 * (n : ℝ))))
          (C_a * n ^ d) :=
  near_cubic_protocol_of_runners Section4.ordinaryStageRunner divisionRunner

end LeanAlmostCubic.Section5
