# What remains for the construction

**The full lower bound is unproved here.** The finite lemmas below are separate. In particular, there is no checked instance of the entire marked array or proof of the threshold probability.

## Checked pieces and missing hypotheses

* [Selector](PatternAntichains/Selector.lean) proves the exact class rule I ⊆ A, the bound on the logarithmic threshold shift for every positive scale s (use s = √α), and the antichain count once good-set injectivity, bit monotonicity, qualification and the strict separation of threshold groups hold. It does not construct the groups with the required sizes or probabilities.
* The same file proves that two successive triples force the retained bit. Its gate model assumes the tie order by label, the row order and the relative positions of the intervening core marks. It derives the two possible pairs of rows. A full proof must show that every relevant embedding supplies such triples in the correct target band, and must prove the correspondence between occurrences and solutions.
* [Anchors](PatternAntichains/Anchors.lean) proves the counting argument from the five chain capacities (fill, left ties, right ties, ordinary core and gates) and inversions blocking a sufficiently large set of anchor rows. A chain reaching the height uses exactly one anchor in every anchor row. Still needed are those capacities and inversions for the specified layout, a full-height witness, and the localization of other marks by an embedding.
* [Decode](PatternAntichains/Decode.lean) proves injectivity on actual subsets of positions. The layout must be injective. In each order the line numbers must be monotone without gaps below any occupied line, entries within one line must be in the specified order, and each neighboring pair of lines must have a witness for the boundary turn. The proof derives the turns at the actual boundaries and recovers both coordinates. Verifying all the witnesses for full anchors, sparse tiles, fill and reserve pieces, and peeling off the skew components, remains to be done.
* [Pairs](PatternAntichains/Pairs.lean) proves exclusion of components of size one and two for any two canonical solutions of the same bipartite table system. It constructs the competing assignments and checks every affected edge. Labels are natural numbers with arbitrary availability predicates. This is the deterministic exclusion in the near-pair sum only.

## Suggested order and scale

These are rough estimates of additional Lean source lines for one experienced formalizer, assuming the paper's arguments work. They are planning estimates, with substantial uncertainty. The current upper proof and its basic checks take about 1,300 lines.

| Stage | Deliverable | Additional lines |
| --- | --- | ---: |
| 1 | Ordered marked array, anchor capacity estimates, full-height witnesses, band localization, gate and ordinary solution equivalence, all decoding boundaries | 3,000–7,000 |
| 2 | Random matchings, independent sites and labels, uniform finite estimates, first moment, and the local dependence bound | 4,000–9,000 |
| 3 | Near and far pair estimates, including the exact exponential factor and all truncated errors | 7,000–18,000 |
| 4 | Likelihood ratio transfer, label rounding, a common graph, fixed-size conditioning, normal approximation and exact-length reserves | 4,000–10,000 |
| 5 | Menu approximation, diagonal sequence, lower constants and matching upper limits | 2,000–5,000 |

The total is roughly **20,000–49,000 additional lines**. The second moment alone looks like **months of work** for one formalizer. A useful first milestone is a finite inequality for the weighted contribution of exceptional agreement sets. It can be checked before developing the rest of the asymptotics.

## The critical probability calculation

1. Separate the graph average, the two independent biased label draws and the conditional site experiment. Prove an exact finite expansion of the second moment with the diagonal isolated.
2. On the near side, apply the checked component exclusion. Prove the rooted-component counts and the two tail estimates uniformly over the graph parameters.
3. On the far side, keep the cutoff on the second agreement count k₂ ≤ h/(ζd) **inside** the squared expectation. Average over k₁ first. The argument does not supply an untruncated second moment for the exponential majorant. Remove the large-k₂ range using the separate coarse estimate.
4. On the smaller agreement range, obtain a graph-averaged bound for the squared weight. Use Cauchy–Schwarz separately for discarded events depending on the graph. Track shared sites of single changes, independence after conditioning, and the possible shared bridge of two double changes.
5. Preserve the coefficient of α throughout. A bound of the form exp(O(α)) cannot replace exp(α) in the cancellation with the likelihood ratio. Only after this step is proved should the threshold argument consume the moment estimate.
