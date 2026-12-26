# What Lean checks, and what it doesn't

The upper bound has been checked by the Lean proof assistant; the construction that reaches it has not.

The project is in [`lean/`](lean/). Its main statements are in [`lean/PatternAntichains.lean`](lean/PatternAntichains.lean), in the namespace `Patterns`. Numbers below refer to [the paper](paper.pdf).

## Definitions

| Paper | Lean | Same? |
|---|---|---|
| pattern of length *n*, the empty one included | `Pattern`: a length `len` and a permutation `perm` of `Fin len` (counting from 0) | yes |
| σ ≤ τ: τ contains σ | a strictly increasing choice of positions that keeps every order relation | yes |
| interval [σ, π], each pattern counted once | `interval σ π`, a finite set | yes |
| *R*, the largest level | `largest σ π` | yes |
| *w*, the largest antichain | `width σ π` | yes |
| *w_r*, at most *r* different lengths | `widthAtMost σ π r` | yes |
| *B_n* = C(n, ⌊n/2⌋) | `central n` | yes |
| λ = *R* / *B_n* | `fraction σ π` | yes |
| ε_n = 2^(n+1) / ((n+1) *B_n*) | `error n` | yes |
| ρ_s, the density of level *s* | `density σ π s` | yes |
| Δ_s, the expected decrease | `dropMean σ π s`: the average over all *s*-sets and all their *s* deletions | yes, with the average written as a finite sum |

[`lean/Reader.lean`](lean/Reader.lean) proves that the three maxima mean what this table says.

## Proved: Theorem 2.1 and the deletion lemma

Let σ ≤ π and n = |π|.

| Paper | Lean |
|---|---|
| *w_r* / *B_n* ≤ λ [1 + (r − 1)(1 − λ^(1/(r−1)))] + ε_n for r ≥ 2 | `finite_restricted` |
| *w* / *B_n* ≤ λ (1 + log(1/λ)) + ε_n | `finite_width` |
| (*w_r* − *R*) / *B_n* ≤ (1 − 1/r)^r + ε_n for r ≥ 2 | `finite_restricted_gain` |
| (*w* − *R*) / *B_n* ≤ 1/e + ε_n | `finite_gain` |
| Lemma 3.1: Δ_s ≤ (1 − ρ_s) / s for 1 ≤ s ≤ n | `deletion` |
| ε_n = O(n^(−1/2)) | `vanishing_error`: ε_n ≤ √(32/(n+1)), and ε_n → 0 |
| the upper halves of the two limits in Theorem 2.3 | `limit_gain`, `limit_restricted_gain`: for every δ > 0 and all large n, every gain is at most the constant plus δ, for all r ≥ 2 at once |

Differences:

- The paper assumes n ≥ 1. Lean also covers n = 0.
- Remark 2.2 extends the bounds to every nonempty upward closed family. Lean covers intervals only.
- The paper says ε_n ~ √(2π/n). Lean proves the order of magnitude, not this constant.
- After the deletion lemma, Lean's proof takes a different route from Section 3. So Lean confirms the theorem, but not Lemma 3.2 or the other steps there.

## Proved, but only as separate pieces

These concern the construction. Each has hypotheses that have **not** been checked in Lean for the array of Section 8, so together they don't prove that the constants are approached.

| Lean | What it says | Belongs to |
|---|---|---|
| `gates` | a hub class *I* can be used exactly when *I* ⊆ *A* | Lemma 8.5, Steps 3 and 4 |
| `two_triples` | two successive triples in one gate need its distinguished mark | Lemma 8.6 |
| `threshold_shift` | the inequalities t_A − ℓ log 2/s ≤ t̂_A ≤ t_A, for any s > 0 | (7.6), with s = √α |
| `menu` | grouping sets by threshold gives an antichain, if patterns determine sets and words can only grow | Section 5.2 |
| `anchors` | a long enough increasing sequence uses only anchors, given the bounds counted in the paper | Lemma 8.2 |
| `unique_decoding` | the pattern determines the set, given the required marks near every boundary | Lemma 8.9 |
| `canonical_pairs` | where two canonical solutions differ, no component has one or two vertices | Section 6.4 |

[`lean/CONSTRUCTION.md`](lean/CONSTRUCTION.md) lists what is missing.

## Not checked in Lean

- Theorem 2.3 beyond the upper halves: that intervals approaching the constants exist.
- Theorems 4.1 and 4.2 on near-equality.
- Theorem 5.1 on profiles, and Lemma 5.2.
- Every estimate with probabilities in Sections 6, 7 and 9, in particular the second moment in Section 6.5.
- That the array of Section 8 exists as described and has the properties claimed for it.
