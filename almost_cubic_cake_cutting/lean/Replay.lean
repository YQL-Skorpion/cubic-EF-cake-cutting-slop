import Lean.Replay

/-!
Run with lake env lean --run Replay.lean
from this directory after running lake build. Lean's kernel checks the proof terms
and all mathematical dependencies again from an empty environment.
-/
open Lean

abbrev Decls := Std.HashMap Name ConstantInfo

partial def collectProof (env : Kernel.Environment) (n : Name) : StateT Decls IO Unit := do
  if (← get).contains n then return
  let some ci := env.find? n | throw (IO.userError s!"Missing declaration {n}")
  if ci.isUnsafe || ci.isPartial then throw (IO.userError s!"Unsafe or partial declaration {n}")
  modify (·.insert n ci)
  match ci with
  | .axiomInfo _ =>
    IO.println s!"Axiom {n}"
    unless [`propext, `Classical.choice, `Quot.sound].contains n do
      throw (IO.userError s!"Unexpected axiom {n}")
  | .inductInfo i => for m in i.all do collectProof env m
  | .quotInfo _ => collectProof env `Quot
  | _ => pure ()
  for m in ci.getUsedConstantsAsSet do collectProof env m

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := `LeanAlmostCubic }] {}
  let targets := [`LeanAlmostCubic.near_cubic_protocol,
    `LeanAlmostCubic.near_cubic_real_trace_bound, `LeanAlmostCubic.near_cubic_rw_protocol]
  let (_, core) ← (targets.forM (collectProof env.toKernelEnv)).run {}
  IO.println s!"Declarations reachable from the three results (including the results): {core.size}"
  for name in [`LeanAlmostCubic.Section4.ordinaryStageRunner, `LeanAlmostCubic.Section5.divisionRunner,
      `LeanAlmostCubic.Section5.near_cubic_protocol_of_runners] do
    unless core.contains name do throw (IO.userError s!"Missing expected dependency {name}")
    IO.println s!"Confirmed dependency {name}"
  let mut thms := #[]
  let mut count := 0
  for nm in env.header.moduleNames, md in env.header.moduleData do
    if (`LeanCubic).isPrefixOf nm then throw (IO.userError s!"Imported companion proof {nm}")
    if (`LeanAlmostCubic).isPrefixOf nm then
      count := count + 1
      for c in md.constants do
        match c with
        | .thmInfo v => thms := thms.push v.name
        | .axiomInfo v => throw (IO.userError s!"Local axiom {v.name}")
        | _ => pure ()
  IO.println s!"Project modules: {count}. Theorem entries (including generated ones): {thms.size}"
  let (_, ds) ← (thms.forM (collectProof env.toKernelEnv)).run core
  IO.println s!"Replaying {ds.size} declarations including dependencies"
  (← IO.getStdout).flush
  let init ← mkEmptyEnvironment
  -- The kernel generates the three quotient operations when Quot is added.
  let replayed ← init.toKernelEnv.replay (((ds.erase `Quot.mk).erase `Quot.lift).erase `Quot.ind)
  for n in targets ++ [`Quot, `Quot.mk, `Quot.lift, `Quot.ind] do
    let some ci := ds[n]? | throw (IO.userError s!"Missing {n}")
    unless replayed.find? n == some ci do throw (IO.userError s!"Mismatch {n}")
    IO.println s!"Verified {n}"
  IO.println "Kernel replay complete"
