# Attainment for permutation intervals

[Patterns.attainment](PatternAntichains.lean) proves the sharp simultaneous limits for each 0 < λ < 1. [Patterns.sharp_maxima](PatternAntichains.lean) proves the two limits of finite maxima. Both statements use the same `Pattern`, `largest`, `widthAtMost`, `width` and `central` definitions as the finite upper bounds. Neither has any construction or probability hypotheses.

The construction uses a graph-dependent sparse anchor and wider tiles. The quantitative claim that the fixed-menu bottom can have length of order √n and the separate theorem about arbitrary central profiles are outside these proofs.

## Interfaces used in the construction

* [Selector](PatternAntichains/Selector.lean) proves the exact class rule I ⊆ A, the bound on the logarithmic threshold shift for every positive scale s (use s = √α), and the antichain count once good-set injectivity, bit monotonicity, qualification and the strict separation of threshold groups hold. It does not construct the groups with the required sizes or probabilities.
* [Anchors](PatternAntichains/Anchors.lean) proves rigidity from five chain capacities and blocked rows. [Localization](PatternAntichains/Localization.lean) now constructs a full-height witness from a marked, weakly increasing column choice, aligns each anchor row in an arbitrary occurrence and proves interior band localization for two occurrences of a common pattern. The array lemmas below derive the capacities, inversions, track and interior isolation from a frame, covers, sizes and the ordinary graph chain bound.
* [GateWords](PatternAntichains/GateWords.lean) constructs the two triples from gate coverage, transports them using localization and proves word monotonicity on actual subsets. The theorem `covered_menu` combines this with decoding and selection. It assumes gate layout, coverage of the three long ties and two chunks per gate, grid witnesses, a full chain in the bottom, qualification and group separation. The new physical lemmas construct the gate and check coverage from single-cell and strip tests. They extend word monotonicity through the reserve pieces.
* [Decode](PatternAntichains/Decode.lean) proves injectivity on actual subsets of positions. The layout must be injective. In each order the line numbers must be monotone without gaps below any occupied line, entries within one line must be in the specified order, and each neighboring pair of lines must have a witness for the boundary turn. The proof derives the turns at the actual boundaries and recovers both coordinates. The witnesses now follow from tile and fill hits on the main array and strip hits on the reserve pieces. The skew components can be peeled independently.
* [Pairs](PatternAntichains/Pairs.lean) proves exclusion of components of size one and two for any two canonical solutions of the same bipartite table system. It constructs the competing assignments and checks every affected edge. Labels are natural numbers with arbitrary availability predicates. This deterministic result now restricts the support of the actual near sum below.

## Checked probability estimates

* [Matching](PatternAntichains/Matching.lean) proves the edge MGF for the independent uniform matchings by swapping inputs and expanding over subsets. [Agreement](PatternAntichains/Agreement.lean) proves the exact agreement law and its MGF. [Sites](PatternAntichains/Sites.lean) counts forced sites and shared sites. [Moment](PatternAntichains/Moment.lean) expands the second moment for the fixed-graph canonical predicate, separates the diagonal and gives the conditional reweighting for arbitrary positive factors B and M.
* [LineBlocks](PatternAntichains/LineBlocks.lean) proves the disjoint-line and paired-line products, including a finite multiplicative error for overlap at most two. [Bridge](PatternAntichains/Bridge.lean) gives the exact multiplier when forcing residual sites after the lower-line tests, including four disjoint residuals with a common bridge. [Dependence](PatternAntichains/Dependence.lean) proves the local dependence inequality given independence from joint avoidance of non-neighbors.
* [Discarded](PatternAntichains/Discarded.lean) proves a finite upper bound on the **whole weighted exceptional set** for the independent graph and label draws. [Contribution](PatternAntichains/Contribution.lean) combines it with the moderate estimate and mean-square replacement, conditional on the two canonicality bounds. [SharpWeight](PatternAntichains/SharpWeight.lean) proves that the leading majorant tends to exp(α) under three scalar limits. These are upper estimates.

### Using the far-pair theorem

For the actual matching and site experiment use [`Patterns.Trial.Model.sharp_moments`](PatternAntichains/SharpMoments.lean). Under M₁ = M exp(3α/8) it proves the fixed-graph and averaged first moments are within `firstError` of M. It also gives

    far(H) ≤ M² · graphBound(m) + farError(H,m,δ,3α/8),
    E Z² ≤ E Z + near(H) + M² · graphBound(m) + farError(H,m,δ,3α/8).

Take H = h and m = 2h/D. The theorem assumes a nonempty class size, d ≥ 3, H < 2h, nonnegative m, α and δ, the normalization above, the collision cap δ on each side, 2β ≤ 1 and the slope bound ≤ 3 from the truncated weight estimate. The underlying experiment requires nonempty availability sets and 0 < p < 1. All site and concentration estimates are discharged. The error terms are explicit functions of the parameters and the label sets.

Take C to index the d classes and V the h′ vertices per class. In `Patterns.Far.contribution`, P and Q are the left and right vertex label laws. Set y = 1/p, β = −Dd log(1−q), H = h, m = 2h/D and δ at least every collision probability. Set F to the canonicality ratio, b = (1−q)^(−4h), f to a nonnegative upper bound on typical pairs, and a = exp(−3α/4). The conclusion is before multiplying by M₁². The graph and two full label draws are explicit. The site experiment enters as hypotheses on F and f.

Here z = (y−1)/h′ already includes the factor d/h. The cut is z k₂ ≤ 1. [Far](PatternAntichains/Far.lean) sums over k₁ first and retains the cut inside the squared expectation. [FarGraph](PatternAntichains/FarGraph.lean) uses the graph MGF at y² separately on moderate pairs. [Exceptions](PatternAntichains/Exceptions.lean) bounds the actual probabilities of nonmoderate counts and of three agreeing neighbors. [FarTail](PatternAntichains/FarTail.lean) tilts the total count by exp(k) on k ≤ H, avoiding the coarse exponent .485. [Draws](PatternAntichains/Draws.lean) allows a multiplier depending on all labels and the graph.

## Earlier finite estimates, before the exponential correction

[Marked](PatternAntichains/Marked.lean) constructs the permutation of **any** finite set of marked cells, with the two lexicographic orders from §8. It proves the increasing-pair criterion and injectivity on actual position sets from four coordinate witnesses (no gaps and one crossing per boundary in each order). The tile and fill conditions implying these witnesses are given below.

[Encoding](PatternAntichains/Encoding.lean), [SlotOrder](PatternAntichains/SlotOrder.lean) and [Occurrence](PatternAntichains/Occurrence.lean) prove the finite equivalence for the table read directly from any subset. In `Encoding.encoding` the bottom occurs exactly when the subset has a full anchor chain and its tie pairs and sites admit a solution. The source is a single reading of the bottom. All readings give the same pattern, of length Λ + 2(|L|+|R|) + |E|. The physical lemmas below derive these hypotheses from constraints on individual marked cells, full-array availability and placement of the bands.

[EdgeSet](PatternAntichains/EdgeSet.lean) and [LabelWeights](PatternAntichains/LabelWeights.lean) instantiate the simple regular graph and the two label laws on Fin D. Nonempty availability sets may have gaps. The sums give exactly M₁ with its square-root denominators. [CanonicalDraws](PatternAntichains/CanonicalDraws.lean) uses the entire table of |E|D² sites. Unavailable assignments cannot be canonical and have zero mass. The matching edge count equals the internal count of the two assignments. [FarSplit](PatternAntichains/FarSplit.lean) combines the exact fixed-graph expansion with the normalized far sum and `Far.contribution` in `Trial.Model.second_le`. The count is the number of canonical solutions. At a cut H < 2h the diagonal is in the first moment, distinct pairs with k > H are near, and k ≤ H is far.

[ActualLines](PatternAntichains/ActualLines.lean) defines all alternative lines in the matching table and proves size, support, disjointness from forced sites, and the exact necessary conditions for line intersection. [SingleChanges](PatternAntichains/SingleChanges.lean) proves that a valid assignment is a solution with no improving single change precisely when its sites are open and every lower line fails. Its probability is p^(hd) times the baseline. Summing gives exactly M₁, hence the finite canonical first-moment upper bound M₁ for every graph. The conditional double moves below give the exponential correction.

[Retained](PatternAntichains/Retained.lean) bounds the number of lost lower lines by 4h + Ddk, proves all remaining tests are disjoint and charges the correct conditioning denominator. [RoughBound](PatternAntichains/RoughBound.lean) proves the rough estimate for every pair, including the diagonal and unavailable draws. The canonicality ratio is at most (1−q)^(−4h) exp(βk) with β = −Dd log(1−q). Use `Trial.Model.second_of_typical` to obtain the finite second-moment bound without a rough site hypothesis.

[PairedLines](PatternAntichains/PairedLines.lean) and [TypicalLines](PatternAntichains/TypicalLines.lean) prove Step 6 on the actual lines. Absence of three agreeing neighbors bounds each overlap by two. For d ≥ 3 a repeated test and two distinct tests have the correct different baseline factors. `Trial.Model.second_lines` needs only scalar bounds on the parameters and collision probabilities. It retains the first moment and near sum and bounds the far sum with a leading M₁² and line correction (1−q)^(−4h) exp(2hD · correction). The stronger bound below uses Step 7.

[DoubleChanges](PatternAntichains/DoubleChanges.lean), [DoubleProbability](PatternAntichains/DoubleProbability.lean) and [DoubleMean](PatternAntichains/DoubleMean.lean) treat one assignment at a time. A successful move requires exactly the two residual lines and one bridge. Conditional on being a solution with no improving single change, its probability is p r₋ r₋ or p r₋ r₊ according to the right move. `Trial.Model.conditional_mean` proves the paper's formula for μ from the count of actual successful moves. `Trial.Model.first_lower` gives M₁(1−Eν μ) ≤ Eₚ Z for every fixed graph by a union bound. The two-sided estimate below controls the difference from the exponential expression.

[CanonicalSupport](PatternAntichains/CanonicalSupport.lean) proves existence of a canonical solution by minimizing the sum of the left labels, then the sum of the right labels. `Trial.Model.positive_iff` identifies positivity of the actual finite count with solvability. `Trial.Model.near_support` restricts the near sum to H < k ≤ 2h−3 using component exclusion. The uniform moments proof below covers the full range of disagreement sizes.

## Conditional double moves

[Sieve](PatternAntichains/Sieve.lean), [SievePoisson](PatternAntichains/SievePoisson.lean) and [MoveLocal](PatternAntichains/MoveLocal.lean) treat conditional avoidance on an actual site table. Remote prohibitions leave an isolated move's probability unchanged. The joint estimate uses a lower bound of 3(d−1)+1 distinct required sites. It also covers two copies of one bridge when the endpoints have no agreeing neighbors.

[MovePoisson](PatternAntichains/MovePoisson.lean) and [FirstPoisson](PatternAntichains/FirstPoisson.lean) give the exponential correction for one assignment and the actual canonical count. With d classes, h vertices per side, m = p^(2(d−1)+1) and b = p^(3(d−1)+1), the error for n copies is

    ε(n) = n hdD² · (2n dD · (b + m²) + m²).

Indeed a move has at most 2dD neighbors per copy, including itself. For every fixed graph, `Trial.Model.first_poisson` proves |Eₚ Z − M₁ Eν exp(−μ)| ≤ M₁ ε(1). The result includes unavailable assignments with zero mass. The concentration and scalar estimates used for the asymptotic first moment are below.

[MoveLoss](PatternAntichains/MoveLoss.lean), [PairPoisson](PatternAntichains/PairPoisson.lean) and [PairCorrection](PatternAntichains/PairCorrection.lean) prove Step 7. For k total agreements, each copy loses at most d²kD² + 2hdD candidates. Every edge touching an agreeing endpoint is already incident to a vertex with an agreeing neighbor. The other deletions exclude the two label strips. Tags distinguish the two copies of a shared bridge. The same coarse joint bound b works for all neighboring pairs. For d ≥ 3 with no three agreeing neighbors, the canonicality ratio is at most

    lineFactor · [exp(−μ(x)−μ(u)) + ε(2) + 2(d²kD² + 2hdD)m].

[CorrectedMoment](PatternAntichains/CorrectedMoment.lean) substitutes that estimate into the actual second moment, taking k at most twice the moderate cutoff. The coefficient of the sharp graph bound is (M₁ exp(−t))². It equals M² at t = 3α/8 when M₁ = M exp(3α/8). The remaining terms are the first moment, near sum, discarded contribution, and a mean-square replacement error. The exact finite inequality alone does not establish that those errors vanish.

[LocalVariance](PatternAntichains/LocalVariance.lean), [MeanVariance](PatternAntichains/MeanVariance.lean), [RankBounds](PatternAntichains/RankBounds.lean) and [CenterBounds](PatternAntichains/CenterBounds.lean) prove a graph-uniform finite mean-square bound for μ. Put ρ = (1−q)^D, c = p r₋(r₋ + r₊)/4, B = 2p(D r₊)² and S = ∑ᵥ(D+1−|labels(v)|), over both sides. The bounds are

    L = ρ² c (hdD² − DdS) ≤ Eν μ ≤ ρ⁻² c hdD² = U,
    Eν (μ−t)² ≤ 2hd² B² + max(t−L,U−t)².

For disjoint edges the full product law gives zero covariance. Each edge meets at most 2d edges including itself. The rank comparison applies to arbitrary nonempty availability sets. The deficit S charges a sparse hub by its actual number of missing ranks. See `Trial.Model.mu_concentration`.

[MomentErrors](PatternAntichains/MomentErrors.lean) proves the exponential replacement for each draw, then averages both draws over the same graph. Write V(t) for the preceding bound on Eν (μ−t)², F for the line factor and R for `pairError(2m)`, where m now denotes the moderate cutoff. The absolute error in the first moment is at most M₁ [ε(1) + √V(t)]. The full mean square in `second_corrected` is bounded by

    2 (|F−1| + F R)² + 8 V(t).

[SharpMoments](PatternAntichains/SharpMoments.lean) applies these estimates with t = 3α/8. The weighted discarded contribution and the square-root error from Step 5 still carry M₁². Only the main graph term carries M². The finite estimates do not assert the uniform limits or bound the near sum.

## The paper's parameters

[Parameters](PatternAntichains/Parameters.lean) bundles the actual experiment as
`Trial.Paper c K`. It enforces D = 2^κ + 1, d = 2κ, h = dh′, D²|p − 1/2| ≤ K,
at most one missing label per ordinary vertex, and at least cD labels at the
right hub. The sets themselves can be arbitrary. The definitions of α and M
are the paper's exact normalizations. `Reg s a` means that c > 0, κ tends to
infinity, and α tends to a positive a along the sequence s.

[Scales](PatternAntichains/Scales.lean) proves D²q → 1 and D²(−log(1−q)) → 1.
[Collisions](PatternAntichains/Collisions.lean) bounds the tilted collision
probabilities by δ = (2 + 1/c)/(D(1−q)^D), uses the sharper ordinary bound
outside the hub and proves S ≤ 4h + D for the total rank deficit.
[GraphLimit](PatternAntichains/GraphLimit.lean) proves both mean agreement
counts are asymptotic to h/D, the three hypotheses of `Far.sharp_limit`,
the beta and slope conditions and the full finite specialization with H = h.
[ExpTail](PatternAntichains/ExpTail.lean) and
[DiscardLimit](PatternAntichains/DiscardLimit.lean) show that the entire
`discardBound` goes to zero. The estimate above the right cut uses
exp((1/p−1)d/4) d/D → 0. This works with the exponential graph MGF already
proved in the library.

### Uniform moments

[CenterLimit](PatternAntichains/CenterLimit.lean) proves D²r₊ → 2, D²r₋ → 1,
both bounds on the center tend to 3a/8, and the variance and total deviation
bounds vanish. [MoveLimit](PatternAntichains/MoveLimit.lean) and
[AsymptoticErrors](PatternAntichains/AsymptoticErrors.lean) handle the move
costs, the paired-line correction, the first error and the entire far error.
[Compact](PatternAntichains/Compact.lean) passes from convergent subsequences
to one cutoff on the parameter family.

[NearEdges](PatternAntichains/NearEdges.lean) counts incidences in the
disagreement graph. A vertex of degree one charges its edge two, all other
vertices charge each incident edge one. Every differing vertex contributes
at least two, and each edge receives at most three, so 2k ≤ 3e for k
disagreements and e internal edges. [NearSites](PatternAntichains/NearSites.lean)
counts the dk−e new sites, retaining the first assignment's exact stable
mass by the sieve forcing inequality. [NearCount](PatternAntichains/NearCount.lean)
injects each fiber into D^k choices and reduces the actual near sum to a
sum over pairs of disagreement sets.

[NearLayer](PatternAntichains/NearLayer.lean) and
[NearTail](PatternAntichains/NearTail.lean) use a stronger tilt than the
paper. Write v = h′, y = 1/p, r = d/D, Q = D²q. For 1 ≤ k ≤ v take
t³ = v/k. The matching MGF at yt³ gains a factor t^(−2k) by 3e ≥ 2k.
For v < k ≤ h take t = 1. After counting the supports the two bounds on
the kth root of the layer are respectively

    2 exp(1) Q exp(y/4) (αr)^(1/3)
    2 exp(1) Q exp((y−1)d/4) r.

Both tend to zero. If their sum is b < 1, [NearLimit](PatternAntichains/NearLimit.lean)
bounds the whole near sum by M₁ b/(1−b). This includes the fixed sizes.

[AsymptoticMoments](PatternAntichains/AsymptoticMoments.lean) proves
`Trial.uniform_errors` and `Trial.asymptotic_moments`. For c > 0, any fixed K,
compact U ⊆ (0,∞), compact B ⊆ ℝ and ε > 0, one D₀ works whenever D ≥ D₀,
α ∈ U and M ∈ B. Every fixed matching graph satisfies |EₚZ−M| < ε.
The matching average satisfies E_G EₚZ² ≤ M + M² exp(α) + ε. M and α are
the actual parameters of each experiment.

## Finite arrays and reserves

### Anchor geometry

[AnchorFrame](PatternAntichains/AnchorFrame.lean) uses even codes for anchor
blocks and odd codes for gaps. A frame specifies monotone coordinate codes,
the anchor row intervals, a mark at column first(b) + 4i in local row i,
and the permitted zones. These data give a monotone full-height track and
isolation of interior blocks. [BlockedRows](PatternAntichains/BlockedRows.lean)
shows that end fill blocks an adjacent anchor and that every other
non-anchor mark outside the fill blocks the sparse anchor.

[StripBounds](PatternAntichains/StripBounds.lean) bounds an increasing
chain in a family of reversed rectangles by the largest rectangle height.
[CoreCapacity](PatternAntichains/CoreCapacity.lean) projects ordinary sites
onto a chain of graph edges and counts gate rows. With the covers, coordinate
conditions, graph chain bound k and size inequalities of
[ArrayRigidity](PatternAntichains/ArrayRigidity.lean), the five capacities
are 6L, 2D, 2D, kD and twice the gate count. `Array.Pieces.rigid` proves
the height and the description of every maximizing chain.

### Reading and decoding

[BandPlan](PatternAntichains/BandPlan.lean) numbers the gaps and describes
the paired rows, tie intervals, gate chunks and ordinary columns.
[CellGeometry](PatternAntichains/CellGeometry.lean) proves the seven order
conditions from restrictions on individual cells. In
[PhysicalReading](PatternAntichains/PhysicalReading.lean) the table tests
for a mark in each of two tie pieces and for a mark at the specified site.
These tests are equivalent to the reading predicates. [GateCells](PatternAntichains/GateCells.lean)
constructs the gate from binary labels and a single high tie for label one.
Three long ties and two core hits give its coverage.

[TileHits](PatternAntichains/TileHits.lean) specifies the diagonal tiles,
their order, the possible joins and the selected strip and fill hits.
[TileDecode](PatternAntichains/TileDecode.lean) proves the row and column
turns, including adjacent sparse tiles and both end joins. Thus all grid
witnesses and decoding follow from the stated hits.

### Exact padding and selection

[Reserve](PatternAntichains/Reserve.lean) constructs a square of any size
from ⌈D²/2⌉ through D², retaining the outer ⌊D/20⌋ rows and columns on each
side. A good selection hits both ends of every row and column. It decodes
and is connected by increasing pairs. [Terminal](PatternAntichains/Terminal.lean)
and [SkewSum](PatternAntichains/SkewSum.lean) identify this final component
uniquely in a skew sum. [ReserveLength](PatternAntichains/ReserveLength.lean)
constructs padding for every extra length at least ⌈D²/2⌉ when D ≥ 20 and
proves that peeling preserves injectivity. [ReserveSelection](PatternAntichains/ReserveSelection.lean)
extends any main selection and proves exact membership at the original
embedded positions.

[PaddedEncoding](PatternAntichains/PaddedEncoding.lean) gives a source
reading from available ties, using label one at the gates, and compatible
sites in the full array. The first anchor is least in both orders. Its
bottom is connected and has height greater than D, so by
[ReserveOccurrence](PatternAntichains/ReserveOccurrence.lean) a copy must
stay in the main part. Occurrence in a good padded selection is equivalent
to a full chain and a solution of the physical table in the main part.

[PaddedWords](PatternAntichains/PaddedWords.lean) handles arbitrary
embeddings between padded selections. Retain the first mark of a full
chain and all marks strictly above it in both orders. This connected
selection retains the chain and the gate witnesses. Its image stays in
the main part, so every selected gate bit survives. Finally
[`Array.padded_menu`](PatternAntichains/PaddedMenu.lean) combines
qualification, decoding and word monotonicity to bound the width for
strictly separated threshold groups using at most r lengths.

## One marked set

[Blueprint](PatternAntichains/Blueprint.lean) takes the ordinary graph on
numbered vertices, the ordinary pools, the hub, a class for each hub label
with at least one label assigned to the empty word, D ≥ 20 and L ≥ 4. The left indices start with
the gates. [Wiring](PatternAntichains/Wiring.lean) constructs this input
from a matching graph, a vertex enumeration, the two pools and the hub
partition. One grid works for all words. [Circuit.occurrence](PatternAntichains/WiredSolution.lean)
equates occurrence in any clean padded selection with strict positivity
of the §6 canonical count on the selected sites. The entire |G|D² site
space is represented, including unavailable labels.

The construction makes the following choices within the finite interfaces.
They change the exact cell count from the paper.

* Let k be the maximum chain size in the graph, computed over its edge
  subsets. The sparse anchor has height L times
  (1 + ⌊(6L + 4D + kD + 2ℓ)/L⌋). Its tiles have height L. The construction
  works for every graph. A bound on k is needed to control the length of
  the bottom.
* Each gap with a band has R = (4L + 2(⌊D/L⌋+1))L rows and
  W = D(2L + ℓL + 1) columns. Extra rows and columns are dummies. Neither
  exterior gap contains a band. The end width Ω equals the total number
  of band rows. Rows are grouped in blocks of L for both reversed fills.
* Give each diagonal tile of height u at least uL columns and mark the
  two adjacent rectangles at every sparse join. Keep the slope-four guide
  inside the anchor. This guide is only needed for the full top.
  [SelectedTrack](PatternAntichains/SelectedTrack.lean) takes one selected
  mark in each row's private interval of L columns in its tile. The intervals
  increase from row to row. Consequently one strip test suffices for the
  chain as well as the ties, gate chunks, fills and decoding turns.

[GlobalMarks](PatternAntichains/GlobalMarks.lean) defines M by filtering
the coordinate box. [GlobalPieces](PatternAntichains/GlobalPieces.lean)
constructs the covers and capacities. [GridSolution](PatternAntichains/GridSolution.lean)
constructs the source, extends ordinary solutions through the gates and
recovers them in the other direction. Its menu theorem applies the
unchanged padded selector.

[GridTotal](PatternAntichains/GridTotal.lean) proves
|G|D² ≤ |M| ≤ |G|D² + overhead by counting rectangles, strips and guides.
The expression for overhead uses the actual tile counts and column total.
[Blueprint.realize](PatternAntichains/Realize.lean) constructs a top of
length N if 2(|G|D² + overhead) + D² ≤ 2N, proves the bottom occurs,
gives disjoint injections of all switches and sites, and proves clean
decoding, monotonicity and the exact class rule. By [ReserveRisk](PatternAntichains/ReserveRisk.lean),
at most 2N·2^N / 2^min(⌊L/2⌋,⌊D/20⌋) subsets fail the combined tests.
This bound counts actual subsets of the padded top.

## Fair trials and counts

[SharpThreshold](PatternAntichains/SharpThreshold.lean) uses the audited
moments on the shifted coin, the exact likelihood ratio on the site cube
and the corrected mass on the fair coin. [UniformThreshold](PatternAntichains/UniformThreshold.lean)
gives one cutoff and a mass tolerance on compact ranges for α and t.
The upper bound for the average of both tail errors is
2 exp(−√α γ) + ζ. [TunedGraph](PatternAntichains/TunedGraph.lean) chooses
one graph for all words by averaging their sum. This step uses the
deterministic chain bound in [SharedGraph](PatternAntichains/SharedGraph.lean).

[Conditioned](PatternAntichains/Conditioned.lean) counts physical site
outcomes in each word fiber. The switches and sites use distinct positions.
The total-size and site scores have mean squared difference
2(1 − √volume / √N) on the full cube. We charge the full-cube error
to each word, which suffices for fixed ℓ. [LengthTransfer](PatternAntichains/LengthTransfer.lean)
moves both tail bounds to exact lengths by counting incidences between
adjacent levels.

[LocalNormal](PatternAntichains/LocalNormal.lean) sandwiches the logarithm
of the binomial ratio by summing adjacent-level bounds. For score tending
to z, the ratio to the central binomial coefficient tends to exp(−z²/2).
[WordRatio](PatternAntichains/WordRatio.lean) proves the extra factor
2^(−ℓ) for a prescribed word. [PositiveWindow](PatternAntichains/PositiveWindow.lean)
uses this result at both endpoints and unimodality between them to get
a positive mass for every fixed comparison window.

[ProfileBridge](PatternAntichains/ProfileBridge.lean) puts these estimates
together. Its conclusion bounds width from below. The threshold separation,
number of groups, mass tuning, room and noise budgets are explicit inputs.
[LevelCeiling](PatternAntichains/LevelCeiling.lean) also gives a simultaneous
upper bound on every level of the same interval from two sets of comparison
windows.

## The common labels and exact dimensions

[ChooseLabels](PatternAntichains/ChooseLabels.lean) constructs one circuit
for a whole menu from dimensions and scalar inequalities. There are
2h−1 ordinary vertices besides the hub. We tune their product directly to
the sum of the full-word weights exp(α/2 − √α t). The hub then contributes
a factor close to the fraction of labels available for each word. Each
ordinary pool is full or omits just the final label. [LabelStep](PatternAntichains/LabelStep.lean)
proves upper and lower bounds on each step by elementary inequalities.
[Apportion](PatternAntichains/Apportion.lean) partitions all labels, and
[Targets](PatternAntichains/Targets.lean) controls the simultaneous shift.

For a fixed large A, choose κ by A X⁴ ≤ N < 16 A X⁴ with X = 2^κ and set
D = X+1, L = 32κ. Here N is the requested top length. Budget for at most
16 A X² ordinary vertices per side. [ScaleCost](PatternAntichains/ScaleCost.lean)
bounds the marked-cell overhead, rounding and reserve allowance together
by a constant times κ³ X³. [FillBudget](PatternAntichains/FillBudget.lean)
rounds down the remaining space to whole batches of (2κ)² D² sites.
[ActualSize](PatternAntichains/ActualSize.lean) proves that this choice
meets the common labelling, space and probability bounds for all large N.

[PrefixBound](PatternAntichains/PrefixBound.lean) reduces the level upper
bound to finitely many groups. [FixedMenu](PatternAntichains/FixedMenu.lean)
gives both inequalities for a single fixed menu at every sufficiently
large length. Its inputs concern only the limiting scores and group sizes.

## Simultaneous limits

[JointMenu](PatternAntichains/JointMenu.lean) proves a form of the fixed-menu
result that serves a finite family of requests with the same pair σ, π.
Each request can specify its own subset of words, grouping, width target
and number of lengths. A common positive margin exists by continuity and
finiteness. Each request uses the high comparison window for each word
that it selects. [Together](PatternAntichains/Together.lean) checks the
result on a single padding of a single marked array.

[WordOrder](PatternAntichains/WordOrder.lean) indexes the words in reverse
order of cardinality, breaking ties by an enumeration. The quantiles are
1/2^ℓ through 1. For quantile v, take a nonnegative score whose Gaussian
weight is λ / max(λ,v). The level bound follows from the exact count of
quantiles up to any given height.

For r = m+1 with m ≥ 1 set q = λ^(1/m). Group a word at the first height
q^(m−j) that reaches its quantile. The corresponding Gaussian weight is
q^j. [GeometricSum](PatternAntichains/GeometricSum.lean) sums the jumps
and bounds the total rounding loss by 2^(−ℓ). A separate request at score
zero uses just the words up to λ and bounds the largest level from below.
[OptimalRequests](PatternAntichains/OptimalRequests.lean) applies these
requests together to any finite list of budgets from one up to a cutoff.

[Diagonal](PatternAntichains/Diagonal.lean) selects the largest feasible
cutoff s ≤ n with accuracy 1/(s+1). The cutoff tends to infinity. At
lengths with zero cutoff the sequence may use the increasing permutation
as both endpoints. The finite upper bounds and vanishing error squeeze
each restricted width to the stated value. [SharpValues](PatternAntichains/SharpValues.lean)
lets the restricted values tend to λ(1+log(1/λ)), which bounds unrestricted
width from below on the same sequence. [Extrema](PatternAntichains/Extrema.lean)
ranges over every permutation of length n and every bottom it contains.
It uses λ = (1−1/r)^(r−1) and λ = 1/e for the two gain limits.
