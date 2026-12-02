# Tight Deterministic Bounds for Exact Envy-Free Cake Cutting

**Contributors**  
Haris Aziz, Simina Brânzei, Alireza Farhadi, MohammadTaghi Hajiaghayi, Simon Mackenzie, Ariel D. Procaccia, Alexandros Psomas, Prasanna Ramakrishnan, Nisarg Shah, Mashbat Suzuki, and Qilin Ye.

[Read the paper (PDF)](Tight%20Deterministic%20Bounds%20for%20Exact%20Envy-Free%20Cake%20Cutting.pdf) · [LaTeX source](latex/main.tex) · [Lean proof guide](Lean/README.md)

The paper proves that the deterministic Robertson–Webb query complexity of complete, exactly envy-free cake cutting among $n$ agents is $\Theta(n^3)$. End-to-end Lean verification of the paper’s deterministic $O(n^3)$ protocol (Theorem 1.1) is in progress. This release contains three completed proofs.

## Which results are formalized?

| Result | Guarantee checked by Lean | Theorem |
| --- | --- | --- |
| Deterministic lower bound, $\Omega(n^3)$ | For $n\ge 10$ and every $\varepsilon>0$, some normalized step-density profile with densities strictly between $1-\varepsilon$ and $1+\varepsilon$ forces more than $\lfloor n/10\rfloor^3/2$ queries. This is the step-density version of Theorems 1.2 and 4.1. The paper proves the smooth-density version. | [`CakeCutting.DetLB.det_lower_bound`](Lean/LowerBound/CakeCutting/WIP/DetLB/Main.lean) |
| Intermediate randomized upper bound, $O(n^3)$ **in expectation** | For $n\ge 2$, the protocol terminates almost surely and every returned allocation is complete and exactly envy-free. The expected query bound holds for every measurable legal reply policy that sees only the current query and past history. | [`Cake.Cubic.cubic_expected_query_bound`](Lean/UpperBounds/Cake/Cubic/CubicResult.lean) |
| Intermediate deterministic upper bound, $O(n^3\log n)$ **in the worst case** | For every $n\ge 1$, the protocol returns a complete, exactly envy-free allocation within the query bound for every finite nonatomic valuation profile and every legal choice of cut replies. | [`Cake.SingleLog.deterministic_envy_free`](Lean/UpperBounds/Cake/SingleLog/ExactCake.lean) |

Each bound counts individual cut and evaluation queries. An agent’s share may be a finite union of intervals.

## Build and check all three proofs

Install Git and [Elan](https://github.com/leanprover/elan), Lean’s toolchain manager. From the repository root, run

```sh
sh Lean/check.sh
```

The script fetches the Mathlib cache, builds both projects, and audits the theorem statements. The lower-bound project pins Lean and Mathlib 4.35.0. The two intermediate upper bounds share a project pinned to 4.32.0. Elan selects each toolchain automatically. The first run needs internet access and builds the project proofs from source.

A successful check ends with `All three query bounds passed their axiom audits.` The [proof guide](Lean/README.md) gives commands for either project and explains what the audits check.

## Rebuild the PDF

With pdfLaTeX, BibTeX, and latexmk installed, run the following from the repository root.

```sh
cd latex
latexmk -pdf -interaction=nonstopmode -halt-on-error -outdir=build main.tex
```

The output is `latex/build/main.pdf`. To verify the distributed files against [SHA256SUMS](SHA256SUMS), run `shasum -a 256 -c SHA256SUMS` on macOS or `sha256sum -c SHA256SUMS` on Linux from the repository root.
