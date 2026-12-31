# Permutation interval bounds in Lean

[Read the statements](PatternAntichains.lean) · [Compiler audit](AXIOMS.txt) · [Construction proof](CONSTRUCTION.md) · [Comparison with the paper](../STATEMENTS.md)

Lean checks the deletion lemma, all four finite upper bounds and a construction approaching the bounds. For each 0 < λ < 1 there is one sequence of intervals with R/Bₙ → λ that realizes the sharp widths for every fixed length budget and for unrestricted width. The maximum gains divided by Bₙ converge to (1−1/r)^r for fixed r ≥ 2 and to 1/e without a length limit.

The public statements are `Patterns.attainment` and `Patterns.sharp_maxima` in [PatternAntichains.lean](PatternAntichains.lean). The construction and changes to the finite layout are described in [CONSTRUCTION.md](CONSTRUCTION.md). The near-equality and general profile theorems are outside the formal proof. No human mathematician has read the work.

## Check the result

Install [elan](https://github.com/leanprover/elan) and Git. The [toolchain](lean-toolchain) pins Lean 4.24.0 and the [manifest](lake-manifest.json) pins Mathlib v4.24.0 at `f897ebcf72cd16f89ab4577d0c826cd14afaafc7`. The initial downloads need a network connection. Allow 12 GB of free space.

Run these commands from the repository root. The cache supplies precompiled dependencies. The project itself builds from source.

```sh
cd lean
lake exe cache get
lake build
lake env lean Audit.lean
lake env lean Reader.lean
```

[Audit.lean](Audit.lean) prints the axiom dependencies of 1,101 named results. Compare its output with [AXIOMS.txt](AXIOMS.txt). Only `propext`, `Classical.choice` and `Quot.sound` appear. [Reader.lean](Reader.lean) checks the definitions of the maxima and restates the bounds and simultaneous limits. It prints its own shorter list.

A clean Linux build with 16 CPUs used about 9 GB including Lean, dependencies, the Mathlib cache and project output. With the dependency sources and compressed cache already on disk, `lake exe cache get` took 21 seconds, `lake build` took 5 minutes 28 seconds and the audit took about 5 minutes. Allow extra time for downloads and for slower machines.

A separate rebuild from the same proof sources passed a kernel replay with [lean4checker](https://github.com/leanprover/lean4checker) v4.24.0 for all 180 project modules. This checks the formal proofs. Comparing their statements with the intended mathematics is a separate step.

## Statement comparison

| Paper quantity | Definition or theorem |
| --- | --- |
| Permutation of length n | `Pattern` stores n and an `Equiv.Perm (Fin n)`. Both indices and ranks start at zero. |
| Pattern of selected positions | `pattern` enumerates the positions and their values in increasing order separately, then maps position ranks to value ranks. |
| σ ≤ π | `Matches` requires a strictly increasing map of positions preserving and reflecting all value comparisons. `exists_pattern_iff` proves equivalence with selecting a position set. |
| [σ, π] | `mem_interval` gives exactly σ ≤ β and β ≤ π. The finite set removes duplicate patterns. |
| R, w, wᵣ | `largest`, `width`, `widthAtMost` take finite maxima. `Anti` uses Mathlib's `IsAntichain`. The length bound counts different lengths, with no adjacency requirement. |
| B, λ or a, ε | `central n` is choose(n, ⌊n/2⌋), `fraction σ π` is R/B, and `error n` is 2^(n+1)/((n+1)B). |
| ρₛ, Dₛ or Δₛ | `density` divides the distinct level size by choose(n,s). `dropMean` averages positive weight decreases over s-sets and their s possible deletions. |
| Finite theorem | `finite_width`, `finite_restricted`, `finite_gain`, `finite_restricted_gain` give the four formulas verbatim up to notation. Subtraction and division in these formulas are real. |
| Upper limits | `vanishing_error`, `limit_gain` and `limit_restricted_gain` give the rate and the eventual inequalities for any positive tolerance. |
| Attainment | `attainment` gives the same sequence for all fixed r ≥ 2, unrestricted width and the largest level. |
| Maximum gains | `sharp_maxima` gives both limits. [Extrema](PatternAntichains/Extrema.lean) defines the finite set of intervals and proves that maximizers exist. |

These are the main differences from the paper.

* The finite bounds also cover n = 0. The deletion lemma requires 1 ≤ s ≤ n and works even if the bottom is absent. The width bounds assume σ ≤ π, including an empty bottom.
* The deletion experiment is the uniform average over incident pairs of position sets. A uniform ordering gives the same weight to every pair. There is no separate formal random-ordering model.
* The explicit estimate ε ≤ √(32/(n+1)) proves ε → 0. The sharper asymptotic equivalent √(2π/n) is outside this proof.
* The upper error bound is uniform in r. In the attainment theorem the limit is taken for each fixed r along the same sequence.
* The extension to general upward closed families and the stability results are outside the checked statements. The [construction proof](CONSTRUCTION.md) uses wider tiles and a chain bound valid for every graph. It gives the sharp limits without a separate estimate of order √n for the bottom length of a fixed menu.

Sanity checks include w₁ = R for every interval, width one for increasing tops of any length, and R = w = 2 for all patterns of 213. The three position pairs in 213 give two distinct patterns.

## Proof guide

1. [Basic](PatternAntichains/Basic.lean) and [Counting](PatternAntichains/Counting.lean) relate positional embeddings to the actual permutations. Reciprocal multiplicity sums to one on each eligible pattern.
2. [Deletion](PatternAntichains/Deletion.lean) counts ordered collisions after deleting a specified rank. Cauchy–Schwarz bounds the loss for one rank. For a fixed occurrence each other occurrence can collide at only one rank.
3. [Flow](PatternAntichains/Flow.lean) counts edges between two consecutive layers. Write Hₖ for the number of distinct patterns above the antichain at length k and xₖ for the number in the antichain there. Then (n−k)Hₖ + (k+1)xₖ₊₁ ≤ (k+1)Hₖ₊₁ + choose(n,k+1). This replaces the random-chain calculation.
4. [Prices](PatternAntichains/Prices.lean) divides the layer size by its running maximum to obtain a nonincreasing price. The volume is Hₖ divided by this price. The total error before division by B is bounded by summing choose(n,k)/(k+1) over k < n. This handles both parities together.
5. [Potential](PatternAntichains/Potential.lean) and [Running](PatternAntichains/Running.lean) clip each payment at the available volume. They charge a logarithmic tangent correction only after the first occupied length. [Optimize](PatternAntichains/Optimize.lean) sets the tangent parameter to 1 or λ^(1/(r−1)) and maximizes the two gains.
6. [Limits](PatternAntichains/Limits.lean) proves 16^m ≤ (4m+1) choose(2m,m)² by induction, then bounds the error for both parities and takes the limit.
7. [Moments](PatternAntichains/AsymptoticMoments.lean) and [thresholds](PatternAntichains/UniformThreshold.lean) control when the required pattern occurs. [Realization](PatternAntichains/Realize.lean) gives the array, with padding to the requested top length.
8. [Joint menus](PatternAntichains/JointMenu.lean) and [diagonal selection](PatternAntichains/Diagonal.lean) give a common sequence for all fixed budgets. [Sharp values](PatternAntichains/SharpValues.lean) passes to unrestricted width. [Extrema](PatternAntichains/Extrema.lean) takes the finite maxima before the limits.

The Lean code is covered by the repository’s [MIT license](../LICENSE-MIT.txt). The documentation is licensed under [CC BY 4.0](../LICENSE-CC-BY-4.0.txt).
