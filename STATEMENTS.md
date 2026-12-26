# The upper bound: paper and Lean side by side

The upper bound has been checked by the Lean proof assistant; the construction that reaches it has not.

The Lean project belongs in `lean/`. Names below are in the namespace `Patterns`, and the statements are in `PatternAntichains.lean`. They were compared by reading the Lean definitions at commit `2c1d978` of that project.

## Definitions

| Paper | Lean | Same? |
|---|---|---|
| pattern of length *n*, the empty one included | `Pattern`: a length `len` and a permutation `perm` of `Fin len` | yes |
| σ ≤ τ: τ contains σ | `Contains`: a strictly increasing choice of positions that keeps every order relation | yes |
| interval [σ, π], each pattern counted once | `interval σ π`, a finite set | yes |
| *R*, the largest level | `largest σ π`: the maximum over lengths 0, …, π.len | yes |
| *w*, the largest antichain | `width σ π` | yes |
| *w_r*, at most *r* different lengths | `widthAtMost σ π r`: antichains with at most `r` different lengths | yes |
| *B_n* = C(n, ⌊n/2⌋) | `central n` | yes |
| λ = *R* / *B_n* | `fraction σ π` | yes |
| ε_n = 2^(n+1) / ((n+1) *B_n*) | `error n` | yes |
| ρ_s, the density of level *s* | `density σ π s` | yes |
| Δ_s, the expected decrease in the deletion lemma | `dropMean σ π s`: the average over all *s*-sets and all deletions | yes |

## Theorem 2.1

Let σ ≤ π and n = |π|. In Lean the only hypotheses are `σ ≤ π` and, where *r* occurs, `2 ≤ r`.

1. For every r ≥ 2: *w_r* / *B_n* ≤ λ [1 + (r − 1)(1 − λ^(1/(r−1)))] + ε_n. In Lean: `finite_restricted`.
2. *w* / *B_n* ≤ λ (1 + log(1/λ)) + ε_n, with the natural logarithm. In Lean: `finite_width`.
3. For every r ≥ 2: (*w_r* − *R*) / *B_n* ≤ (1 − 1/r)^r + ε_n. In Lean: `finite_restricted_gain`.
4. (*w* − *R*) / *B_n* ≤ 1/e + ε_n. In Lean: `finite_gain`.

## Lemma 3.1 (deletion lemma)

For 1 ≤ s ≤ n: Δ_s ≤ (1 − ρ_s) / s. In Lean: `deletion`.

## Differences

- The paper assumes n ≥ 1. Lean also covers n = 0.
- Remark 2.2 extends the bounds to every nonempty upward closed family of patterns of π. Lean covers intervals only.
- The estimate ε_n = O(n^(−1/2)), the theorems on near-equality (Section 4) and everything from Section 5 on are not part of the statements listed here.
