/-
Run from this directory with the project's Lean 4.36.0 toolchain.

    lake build
    lake env lean --run Replay.lean

Replay the main results and their transitive dependencies from the built
Lean modules, using Lean's own kernel with an initially empty environment.
Only propext, Classical.choice and Quot.sound are permitted as axioms.

This checks proof terms. Comparing their statements with the manuscript
and checking that the built modules match the source are separate steps.
The two named dependencies printed below identify the small-population
trial in the checked proof.

As in LeanChecker.checkExport, adding Quot also generates its three
operations. Leave those operations out of the replay input and compare
the kernel-generated declarations with the originals afterwards.
-/
import Lean.Replay
open Lean

abbrev Decls := Std.HashMap Name ConstantInfo

partial def walk (env : Kernel.Environment) (n : Name) : StateT Decls IO Unit := do
  if (← get).contains n then return
  let some ci := env.find? n | throw (IO.userError s!"Missing: {n}")
  if ci.isUnsafe || ci.isPartial then throw (IO.userError s!"Unsafe/partial: {n}")
  modify (·.insert n ci)
  match ci with
  | .axiomInfo _ =>
    IO.println s!"Axiom {n}"
    unless [`propext, `Classical.choice, `Quot.sound].contains n do
      throw (IO.userError s!"Non-standard axiom: {n}")
  | .inductInfo i => for m in i.all do walk env m
  | .quotInfo _ => walk env `Quot
  | _ => pure ()
  for m in ci.getUsedConstantsAsSet do walk env m

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := `LeanCubic.Results }] {}
  let targets := [`LeanCubic.optimal_query_complexity_theta_cubic, `LeanCubic.cubic_lower_bound, `LeanCubic.cubic_upper_bound]
  let (_, ds) ← (targets.forM (walk env.toKernelEnv)).run {}
  IO.println s!"Closure size: {ds.size}"
  let mut used : NameSet := {}
  for (n, _) in ds do
    if let some idx := env.getModuleIdxFor? n then
      let mod := env.header.moduleNames[idx.toNat]!
      if (`LeanCubic).isPrefixOf mod then
        used := used.insert mod
        if n == `LeanCubic.UpperBound.OracleSmallSubtree.runSmall || n == `LeanCubic.UpperBound.OracleSmallSubtree.P1 then
          IO.println s!"Named dependency: {n}"
  for mod in used do IO.println s!"Used: {mod}"
  IO.println "Starting kernel replay"
  (← IO.getStdout).flush
  let init ← mkEmptyEnvironment
  let replayed ← init.toKernelEnv.replay (((ds.erase `Quot.mk).erase `Quot.lift).erase `Quot.ind)
  for n in targets ++ [`Quot, `Quot.mk, `Quot.lift, `Quot.ind] do
    if let some ci := ds[n]? then
      unless replayed.find? n == some ci do throw (IO.userError s!"Mismatch: {n}")
      IO.println s!"Verified {n}"
  IO.println "Kernel replay complete"
