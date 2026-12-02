import CakeCutting
import Lean.Util.CollectAxioms

#check CakeCutting.DetLB.det_lower_bound
#check CakeCutting.DetLB.det_lower_bound_cubic

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let results := #[``CakeCutting.DetLB.det_lower_bound,
    ``CakeCutting.DetLB.det_lower_bound_cubic]
  for result in results do
    let dependencies ← collectAxioms result
    for ax in dependencies do
      unless allowed.contains ax do
        throwError "{result} depends on an unexpected axiom: {ax}"
    logInfo m!"{result} uses {dependencies}"
  logInfo "Deterministic lower-bound axiom audit passed."
