# Lean proof guide

Run `sh Lean/check.sh` from the repository root to build and audit all three results. The two developments use different pinned Lean and Mathlib releases. Each has its own `lean-toolchain` and `lake-manifest.json`. To check one project, use the corresponding commands below.

## Deterministic lower bound

```sh
cd Lean/LowerBound
lake exe cache get
lake build
lake env lean Audit.lean
```

[`CakeCutting.DetLB.det_lower_bound`](LowerBound/CakeCutting/WIP/DetLB/Main.lean) proves the general-$\varepsilon$ lower bound. For every deterministic protocol correct on the specified class, Lean produces one profile on which **every legal oracle** forces more than $\lfloor n/10\rfloor^3/2$ queries. The model allows protocols to choose arbitrary finite output endpoints, including endpoints they have never queried. The companion theorem `CakeCutting.DetLB.det_lower_bound_cubic` gives the explicit consequence $q>n^3/16000$ for $n\ge20$ and protocols correct on all profiles.

The [query model](LowerBound/CakeCutting/WIP/Model/RW.lean) defines protocols, complete allocations, and legal oracle replies. [`HardClass`](LowerBound/CakeCutting/WIP/DetLB/Basic.lean) specifies normalized step densities with a strict margin inside the prescribed band around one. The [adversary](LowerBound/CakeCutting/WIP/DetLB/Adversary.lean) and [digit argument](LowerBound/CakeCutting/WIP/DetLB/Digits.lean) lead to the lower bound. The [realization lemma](LowerBound/CakeCutting/WIP/DetLB/Realize.lean), `profOf_mem`, places the adversary’s profile in this step-density class. Lemma 4.7 in the manuscript gives the smooth realization. The completed lower-bound proof retains its original Lean module path, which includes the directory name `WIP`.

## Intermediate upper bounds

```sh
cd Lean/UpperBounds
lake exe cache get
lake build
lake env lean Audit.lean
```

**Randomized protocol.** [`Cake.Cubic.cubic_expected_query_bound`](UpperBounds/Cake/Cubic/CubicResult.lean) gives one universal constant $C$ and, for each $n\ge2$, a Las Vegas protocol. [`RandomProtocol.Solves`](UpperBounds/Cake/Cubic/RandomOracle.lean) requires almost-sure termination and at most $Cn^3$ expected queries for every valuation profile and measurable nonanticipating legal reply policy. The expectation is unconditional. Every terminating legal trace gives a complete, exactly envy-free allocation. [`closed_outcome`](UpperBounds/Cake/Cubic/Outcome.lean) interprets the returned intervals as a partition of the closed cake.

**Deterministic protocol.** [`Cake.SingleLog.deterministic_envy_free`](UpperBounds/Cake/SingleLog/ExactCake.lean) gives a universal constant $C$ and, for each $n>0$, a protocol with query budget $Cn^3(1+\lfloor\log_2 n\rfloor)$. The protocol is chosen before the valuations. Its cuts are feasible on every legal history, and the returned shares form an exactly envy-free partition of $[0,1]$. The proof combines the [query bound](UpperBounds/Cake/SingleLog/Deterministic.lean), [cut feasibility](UpperBounds/Cake/SingleLog/FeasibleQueries.lean), and [closed-interval interpretation](UpperBounds/Cake/SingleLog/ClosedCake.lean).

## What the audits check

Each project builds its proof modules through a single root import. The [lower-bound audit](LowerBound/Audit.lean) and [upper-bounds audit](UpperBounds/Audit.lean) print the types of the main theorems and check their transitive axiom dependencies. Either audit exits with an error for any axiom outside `propext`, `Classical.choice`, and `Quot.sound`, including the `sorryAx` introduced by an unfinished proof. The randomized audit also prints the definitions of the expected-query guarantee and its termination and correctness conditions.
