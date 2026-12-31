# What Lean checks, and what it doesn't

Lean checks the four finite upper bounds, a construction approaching them and both limits of the maximum gain. The formal proof differs in places from the paper. No human mathematician has read the work.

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
| Δ_s, the expected positive part of the decrease | `dropMean σ π s`: the average over all *s*-sets and all their *s* deletions | yes, with the average written as a finite sum |

[`lean/Reader.lean`](lean/Reader.lean) checks these three maxima, restates the simultaneous limits with the binomial coefficient written out and verifies the maximum over intervals at each length.

## Theorem 2.1 and the deletion lemma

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

The upper proof differs from the paper in a few places.

- The paper assumes n ≥ 1. Lean also covers n = 0.
- Remark 2.2 extends the bounds to every nonempty upward closed family. Lean covers intervals only.
- The paper says ε_n ~ √(2π/n). Lean proves the displayed upper estimate and convergence to zero. The asymptotic equivalent is outside the proof.
- After the deletion lemma, Lean's proof takes a different route from Section 3. So Lean confirms the theorem, but not Lemma 3.2 or the other steps there.

## Theorem 2.3 · Attainment and maximum gains

For each real 0 < λ < 1, [`attainment`](lean/PatternAntichains.lean#L313) gives **one sequence** of intervals, with top length *n* for every *n*. On that sequence

- *R* / *B_n* → λ,
- *w_r* / *B_n* → λ [1 + (r − 1)(1 − λ^(1/(r−1)))] for every fixed integer r ≥ 2,
- *w* / *B_n* → λ (1 + log(1/λ)).

The sequence can depend on λ. It works for all the fixed budgets at once. The proof gives no matching rate of convergence for the lower bounds.

[`sharp_maxima`](lean/PatternAntichains.lean#L324) takes the maximum **at each n** before taking the limit. The maximum of (*w_r* − *R*) / *B_n* tends to (1 − 1/r)^r for each fixed r ≥ 2. The maximum of (*w* − *R*) / *B_n* tends to 1/e. [`Array.mem_allIntervals`, `max_witness` and `gain_le`](lean/PatternAntichains/Extrema.lean) check the range, existence and optimality of the finite maximizers.

These statements allow both ends to vary. Hughes’s question about taking all patterns of a single permutation fixes the bottom to the empty pattern. The upper bounds apply there. The construction leaves that question open.

## How the construction fits together

The formal proof combines the following ingredients with probability estimates and a concrete array. The two main theorems have no additional hypotheses about the construction.

| Lean | What it says | Belongs to |
|---|---|---|
| `gates` | a hub class *I* can be used exactly when *I* ⊆ *A* | Lemma 8.5, Steps 3 and 4 |
| `two_triples` | two successive triples in one gate need its distinguished mark | Lemma 8.6 |
| `threshold_shift` | the inequalities t_A − ℓ log 2/s ≤ t̂_A ≤ t_A, for any s > 0 | (7.6), with s = √α |
| `menu` | grouping sets by threshold gives an antichain, if patterns determine sets and words can only grow | Section 5.2 |
| `anchors` | a long enough increasing sequence uses only anchors, given the bounds counted in the paper | Lemma 8.2 |
| `unique_decoding` | the pattern determines the set, given the required marks near every boundary | Lemma 8.9 |
| `canonical_pairs` | where two canonical solutions differ, no component has one or two vertices | Section 6.4 |

[The moments proof](lean/PatternAntichains/AsymptoticMoments.lean) includes the second moment. [Threshold estimates](lean/PatternAntichains/SharpThreshold.lean), [one array for several requests](lean/PatternAntichains/JointMenu.lean) and [diagonal selection](lean/PatternAntichains/Diagonal.lean) lead to attainment. For Proposition 7.1 the [formal estimate](lean/PatternAntichains/UniformThreshold.lean) bounds the sum of the two tails by twice the leading term plus a vanishing error. The paper gives a separate bound for each tail. The [construction guide](lean/CONSTRUCTION.md) explains the wider tiles and the simpler chain bound used in Lean.

## Outside the formal proof

- Theorems 4.1 and 4.2 on near-equality and Theorem 5.1 on general profiles.
- The extension to upward closed families in Remark 2.2.
- Lemma 5.2 as stated, in particular the bottom length of order √n for a fixed menu and accuracy. The modified array suffices for Theorem 2.3.
- The sharper equivalent ε_n ∼ √(2π/n) and the paper’s individual arguments where Lean takes a different route.
