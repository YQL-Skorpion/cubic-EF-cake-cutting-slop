import Cake
import Lean.Util.CollectAxioms

#check Cake.SingleLog.deterministic_envy_free
#check Cake.Cubic.cubic_expected_query_bound
#check Cake.Cubic.RandomProtocol.closed_outcome
#print Cake.Cubic.CubicExpectedQueryBound
#print Cake.Cubic.RandomProtocol.Solves

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let results := #[``Cake.SingleLog.deterministic_envy_free,
    ``Cake.Cubic.cubic_expected_query_bound,
    ``Cake.Cubic.RandomProtocol.closed_outcome]
  for result in results do
    let dependencies ← collectAxioms result
    for ax in dependencies do
      unless allowed.contains ax do
        throwError "{result} depends on an unexpected axiom: {ax}"
    logInfo m!"{result} uses {dependencies}"
  logInfo "Intermediate upper-bounds axiom audit passed."
