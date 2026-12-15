### Tight Deterministic Bounds for Exact Envy-Free Cake Cutting

**Contributors**  
Haris Aziz, Simina Brânzei, Alireza Farhadi, MohammadTaghi Hajiaghayi, Simon Mackenzie, Ariel D. Procaccia, Alexandros Psomas, Prasanna Ramakrishnan, Nisarg Shah, Mashbat Suzuki, and Qilin Ye.

[Tight $\Theta(n^3)$ query bounds (PDF)](cubic_cake_cutting/cubic_cake_cutting.pdf) · [Simpler $O(n^3\log n)$ protocol (PDF)](almost_cubic_cake_cutting/almost_cubic_cake_cutting.pdf) · [Lean verification](#build-and-check-the-lean-proofs)

> [!NOTE]
> **Update — December 14, 2026**
>
> We now have streamlined proofs of both the $O(n^3)$ and $O(n^3\log n)$ deterministic upper bounds. Lean verification of both upper bounds and the matching $\Omega(n^3)$ lower bound is complete!

We prove that the deterministic Robertson–Webb query complexity of complete, exactly envy-free cake cutting among $n$ agents is $\Theta(n^3)$. We give a deterministic protocol using $O(n^3)$ queries and prove a matching $\Omega(n^3)$ lower bound.

The second paper gives a different, simpler deterministic protocol. Its $O(n^3\log n)$ query bound is within a logarithmic factor of optimal. It uses a polynomial number of exact real arithmetic operations and comparisons.

Both protocols work for arbitrary finite nonnegative nonatomic valuations and every legal choice of answers to cut queries.

### Which results are formalized?

| Result | Guarantee verified in Lean | Main theorem |
|---|---|---|
| Deterministic lower bound | $\Omega(n^3)$ worst-case queries | [`cubic_lower_bound`](cubic_cake_cutting/lean/LeanCubic/Results.lean#L29) |
| Deterministic upper bound | $O(n^3)$ worst-case queries | [`cubic_upper_bound`](cubic_cake_cutting/lean/LeanCubic/Results.lean#L41) |
| Optimal deterministic query complexity | $\Theta(n^3)$ | [`optimal_query_complexity_theta_cubic`](cubic_cake_cutting/lean/LeanCubic/Results.lean#L71) |
| Simpler deterministic protocol | $O(n^3\log n)$ queries and $n^{O(1)}$ arithmetic operations and comparisons | [`near_cubic_protocol`](almost_cubic_cake_cutting/lean/LeanAlmostCubic/Results.lean#L36) |

The two Lean projects are independent. Each uses Lean 4.36.0 and Mathlib 4.36.0.

### Build and check the Lean proofs

Install Git and [Elan](https://github.com/leanprover/elan), then run the following command from the repository root.

```sh
sh check.sh
```

To verify either paper separately, run one of these commands.

```sh
sh check.sh cubic_cake_cutting
sh check.sh almost_cubic_cake_cutting
```

The [verification script](check.sh) downloads the required dependencies, builds each selected Lean project, and replays the proof terms and their transitive dependencies in an empty Lean kernel environment.

Only the three standard Lean axioms `propext`, `Classical.choice`, and `Quot.sound` are permitted. No `sorry` is used.

A successful run ends with

```text
All requested proof checks passed.
```

The first build requires an internet connection and several gigabytes of disk space.

### Rebuild the PDFs

Install LuaLaTeX and latexmk. From the repository root, run either or both commands.

```sh
(cd cubic_cake_cutting/latex && latexmk -lualatex -interaction=nonstopmode -halt-on-error -outdir=build main.tex)
(cd almost_cubic_cake_cutting/latex && latexmk -lualatex -interaction=nonstopmode -halt-on-error -outdir=build main.tex)
```

Each command produces `build/main.pdf` in the corresponding `latex` directory. The LaTeX sources are split by section. Line numbers in the Lean comments refer to the original single-file manuscripts.

### Verify file integrity

[SHA256SUMS](SHA256SUMS) contains checksums for the distributed files. Run the appropriate command from the repository root.

**macOS**

```sh
shasum -a 256 -c SHA256SUMS
```

**Linux**

```sh
sha256sum -c SHA256SUMS
```
