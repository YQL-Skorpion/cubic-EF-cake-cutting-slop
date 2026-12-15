import LeanCubic.Model
import LeanCubic.UpperBound.ProtocolDriver
import LeanCubic.UpperBound.OracleDenseLoop

/-!
# Master assembly of the cubic upper bound from the oracle runners

`OracleDenseLoop.assembleGenuineTrialOracle` builds a `GenuineTrialOracle` from the five trial
runners, with constants `c_r = 84`, `c_gap = 19000`, `C_ref = 4` and `C_atom = 10`.
`ProtocolDriver.cubic_upper_bound_from_oracles` asks for a division oracle of type
`PhysicalDivisionOracle T.c_r (planBetaExp T) T.C_ref T.C_atom`, where
`planBetaExp T = T.c_r + T.c_gap + 20`. For the assembled oracle this is
`PhysicalDivisionOracle 84 19104 4 10`.

* `planBetaExp_assembleGenuineTrialOracle` evaluates `planBetaExp` on the assembled oracle.
* `PhysicalDivisionOracle.congr` transports a division oracle across equal parameters, keeping
  `C_div` and `run` unchanged.
* `cubic_upper_bound_assembled` states the conclusion of `LeanCubic.cubic_upper_bound` from the
  five runners and a `PhysicalDivisionOracle 84 19104 4 10`.
-/

namespace LeanCubic.UpperBound.OracleMasterGlue

open LeanCubic.UpperBound

/-! ## The constants of the assembled trial oracle -/

section Constants

variable (sm : OracleDenseLoop.SmallSubtreeRunner) (ds : OracleDenseLoop.DirectSparseRunner)
  (bot : OracleDenseLoop.EnclosedBottomBuilder) (prelim : OracleDenseLoop.DensePrelimRunner)
  (audit : OracleDenseLoop.DenseAuditRunner)

@[simp]
lemma c_r_assembleGenuineTrialOracle :
    (OracleDenseLoop.assembleGenuineTrialOracle sm ds bot prelim audit).c_r = 84 := by
  show TrialToolkit.TK.c_r_trial = 84
  unfold TrialToolkit.TK.c_r_trial
  rfl

@[simp]
lemma c_gap_assembleGenuineTrialOracle :
    (OracleDenseLoop.assembleGenuineTrialOracle sm ds bot prelim audit).c_gap = 19000 := by
  show TrialToolkit.TK.c_gap_trial = 19000
  unfold TrialToolkit.TK.c_gap_trial
  rfl

@[simp]
lemma C_ref_assembleGenuineTrialOracle :
    (OracleDenseLoop.assembleGenuineTrialOracle sm ds bot prelim audit).C_ref = 4 := rfl

@[simp]
lemma C_atom_assembleGenuineTrialOracle :
    (OracleDenseLoop.assembleGenuineTrialOracle sm ds bot prelim audit).C_atom = 10 := rfl

/-- The fractional-division margin exponent of the assembled oracle is
`b_0 = 84 + 19000 + 20 = 19104`. -/
@[simp]
lemma planBetaExp_assembleGenuineTrialOracle :
    planBetaExp (OracleDenseLoop.assembleGenuineTrialOracle sm ds bot prelim audit) = 19104 := by
  rw [planBetaExp, c_r_assembleGenuineTrialOracle, c_gap_assembleGenuineTrialOracle]

end Constants

/-! ## Transport of division oracles across equal parameters -/

/-- Transport a division oracle across equal parameters. The cost constant `C_div` and the query
tree `run` are kept as they are, and only the specification is rewritten. -/
def PhysicalDivisionOracle.congr {c_r b_0 C_ref C_atom c_r' b_0' C_ref' C_atom' : ℕ}
    (hc_r : c_r = c_r') (hb_0 : b_0 = b_0') (hC_ref : C_ref = C_ref')
    (hC_atom : C_atom = C_atom') (D : PhysicalDivisionOracle c_r b_0 C_ref C_atom) :
    PhysicalDivisionOracle c_r' b_0' C_ref' C_atom' where
  C_div := D.C_div
  run := D.run
  spec := by
    subst hc_r hb_0 hC_ref hC_atom
    exact D.spec

@[simp]
lemma PhysicalDivisionOracle.congr_C_div {c_r b_0 C_ref C_atom c_r' b_0' C_ref' C_atom' : ℕ}
    (hc_r : c_r = c_r') (hb_0 : b_0 = b_0') (hC_ref : C_ref = C_ref')
    (hC_atom : C_atom = C_atom') (D : PhysicalDivisionOracle c_r b_0 C_ref C_atom) :
    (PhysicalDivisionOracle.congr hc_r hb_0 hC_ref hC_atom D).C_div = D.C_div := rfl

/-- The division oracle with the explicit parameters `(84, 19104, 4, 10)`, retyped with the
parameters that `cubic_upper_bound_from_oracles` expects for the assembled trial oracle. -/
noncomputable def assembledDivisionOracle
    (sm : OracleDenseLoop.SmallSubtreeRunner) (ds : OracleDenseLoop.DirectSparseRunner)
    (bot : OracleDenseLoop.EnclosedBottomBuilder) (prelim : OracleDenseLoop.DensePrelimRunner)
    (audit : OracleDenseLoop.DenseAuditRunner) (divOracle : PhysicalDivisionOracle 84 19104 4 10) :
    let T := OracleDenseLoop.assembleGenuineTrialOracle sm ds bot prelim audit
    PhysicalDivisionOracle T.c_r (planBetaExp T) T.C_ref T.C_atom :=
  PhysicalDivisionOracle.congr (c_r_assembleGenuineTrialOracle sm ds bot prelim audit).symm
    (planBetaExp_assembleGenuineTrialOracle sm ds bot prelim audit).symm
    (C_ref_assembleGenuineTrialOracle sm ds bot prelim audit).symm
    (C_atom_assembleGenuineTrialOracle sm ds bot prelim audit).symm divOracle

/-! ## The master theorem -/

/-- **Section 3 upper bound from the trial runners.** Given the five runners of the genuine trial
and a physical-division oracle with parameters `(c_r, b_0, C_ref, C_atom) = (84, 19104, 4, 10)`,
there is a constant `C` such that for every `n ≥ 1` some Robertson–Webb protocol on `n` buyers
returns a complete, exactly envy-free allocation within `C * n ^ 3` queries. -/
theorem cubic_upper_bound_assembled
    (sm : OracleDenseLoop.SmallSubtreeRunner)
    (ds : OracleDenseLoop.DirectSparseRunner)
    (bot : OracleDenseLoop.EnclosedBottomBuilder)
    (prelim : OracleDenseLoop.DensePrelimRunner)
    (audit : OracleDenseLoop.DenseAuditRunner)
    (divOracle : PhysicalDivisionOracle 84 19104 4 10) :
    ∃ C : ℕ, ∀ n : ℕ, 1 ≤ n →
      ∃ U : RWProtocol n, RunsWithinQueries U (C * n ^ 3) :=
  cubic_upper_bound_from_oracles
    (OracleDenseLoop.assembleGenuineTrialOracle sm ds bot prelim audit)
    (assembledDivisionOracle sm ds bot prelim audit divOracle)

end LeanCubic.UpperBound.OracleMasterGlue
