# The upper bound in Lean

The upper bound has been checked by the Lean proof assistant; the construction that reaches it has not.

[Statements](PatternAntichains.lean) · [Compiler audit](AXIOMS.txt) · [What is missing for the construction](CONSTRUCTION.md) · [Comparison with the paper](../STATEMENTS.md)

Lean proves the deletion lemma and all four inequalities of Theorem 2.1, for every interval, and that the error term tends to zero. It does not prove that the constants are approached, the results on near-equality, or the result on profiles. Some finite pieces of the construction are proved too, each under extra hypotheses that nobody has checked for the actual array.

## How to check

You need [elan](https://github.com/leanprover/elan) or Lean 4.24.0, about 9 GB of disk, and a few minutes, most of it for downloading Mathlib. In this folder:

```sh
lake exe cache get
lake build
lake env lean Audit.lean
lake env lean Reader.lean
```

The third command should print exactly [AXIOMS.txt](AXIOMS.txt). Every audited result uses only `propext`, `Classical.choice` and `Quot.sound`, the three standard axioms. The fourth checks [Reader.lean](Reader.lean), which restates the definitions and bounds in plain terms.

Lean and Mathlib are both at v4.24.0, Mathlib at commit `f897ebcf72cd16f89ab4577d0c826cd14afaafc7`. Before this folder was added here, an AI agent that had not written the proof rebuilt it from a fresh clone with Mathlib's official cache. The build gave no warnings and the audit matched. [lean4checker](https://github.com/leanprover/lean4checker) v4.24.0, which replays compiled proofs in Lean's kernel, accepted all 16 modules of the project. It was not used to replay Mathlib itself.

## How the proof goes

After the deletion lemma it takes a different route from Section 3 of the paper. So Lean confirms the theorem, not every step of the paper's proof.

1. [Basic](PatternAntichains/Basic.lean) and [Counting](PatternAntichains/Counting.lean) relate positional embeddings to the actual permutations. Reciprocal multiplicity sums to one on each eligible pattern.
2. [Deletion](PatternAntichains/Deletion.lean) counts ordered collisions after deleting a specified rank. Cauchy–Schwarz bounds the loss for one rank. For a fixed occurrence each other occurrence can collide at only one rank.
3. [Flow](PatternAntichains/Flow.lean) counts edges between two consecutive layers. Write Hₖ for the number of distinct patterns above the antichain at length k and xₖ for the number in the antichain there. Then (n−k)Hₖ + (k+1)xₖ₊₁ ≤ (k+1)Hₖ₊₁ + choose(n,k+1). This replaces the random-chain calculation.
4. [Prices](PatternAntichains/Prices.lean) divides the layer size by its running maximum to obtain a nonincreasing price. The volume is Hₖ divided by this price. The total error before division by B is bounded by summing choose(n,k)/(k+1) over k < n. This handles both parities together.
5. [Potential](PatternAntichains/Potential.lean) and [Running](PatternAntichains/Running.lean) clip each payment at the available volume. They charge a logarithmic tangent correction only after the first occupied length. [Optimize](PatternAntichains/Optimize.lean) sets the tangent parameter to 1 or λ^(1/(r−1)) and maximizes the two gains.
6. [Limits](PatternAntichains/Limits.lean) proves 16^m ≤ (4m+1) choose(2m,m)² by induction, then bounds the error for both parities and takes the limit.

[Checks](PatternAntichains/Checks.lean) and [Small](PatternAntichains/Small.lean) contain small examples. [Selector](PatternAntichains/Selector.lean), [Anchors](PatternAntichains/Anchors.lean), [Decode](PatternAntichains/Decode.lean) and [Pairs](PatternAntichains/Pairs.lean) contain the pieces of the construction.
