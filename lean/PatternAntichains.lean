import PatternAntichains.Limits
import PatternAntichains.Small
import PatternAntichains.Anchors
import PatternAntichains.Localization
import PatternAntichains.GateWords
import PatternAntichains.Decode
import PatternAntichains.Marked
import PatternAntichains.Occurrence
import PatternAntichains.Selector
import PatternAntichains.Pairs
import PatternAntichains.Agreement
import PatternAntichains.Sites
import PatternAntichains.LineBlocks
import PatternAntichains.Bridge
import PatternAntichains.Moment
import PatternAntichains.Far
import PatternAntichains.Matching
import PatternAntichains.FarGraph
import PatternAntichains.FarTail
import PatternAntichains.SharpWeight
import PatternAntichains.Draws
import PatternAntichains.Exceptions
import PatternAntichains.Dependence
import PatternAntichains.Discarded
import PatternAntichains.Contribution
import PatternAntichains.FarSplit
import PatternAntichains.SingleChanges
import PatternAntichains.RoughBound
import PatternAntichains.TypicalLines
import PatternAntichains.DoubleMean
import PatternAntichains.CanonicalSupport
import PatternAntichains.Sieve
import PatternAntichains.SievePoisson
import PatternAntichains.MoveLocal
import PatternAntichains.MovePoisson
import PatternAntichains.FirstPoisson
import PatternAntichains.MoveLoss
import PatternAntichains.PairPoisson
import PatternAntichains.PairCorrection
import PatternAntichains.CorrectedMoment
import PatternAntichains.LocalVariance
import PatternAntichains.MeanVariance
import PatternAntichains.RankBounds
import PatternAntichains.CenterBounds
import PatternAntichains.MomentErrors
import PatternAntichains.SharpMoments
import PatternAntichains.Parameters
import PatternAntichains.Scales
import PatternAntichains.Collisions
import PatternAntichains.GraphLimit
import PatternAntichains.ExpTail
import PatternAntichains.DiscardLimit
import PatternAntichains.CenterLimit
import PatternAntichains.MoveLimit
import PatternAntichains.AsymptoticErrors
import PatternAntichains.Compact
import PatternAntichains.NearEdges
import PatternAntichains.NearSites
import PatternAntichains.NearCount
import PatternAntichains.NearLayer
import PatternAntichains.NearTail
import PatternAntichains.NearLimit
import PatternAntichains.AsymptoticMoments
import PatternAntichains.Terminal
import PatternAntichains.SkewSum
import PatternAntichains.Reserve
import PatternAntichains.ReserveLength
import PatternAntichains.ReserveOccurrence
import PatternAntichains.StripBounds
import PatternAntichains.CoreCapacity
import PatternAntichains.AnchorFrame
import PatternAntichains.BlockedRows
import PatternAntichains.ArrayRigidity
import PatternAntichains.BandPlan
import PatternAntichains.CellGeometry
import PatternAntichains.PhysicalReading
import PatternAntichains.GateCells
import PatternAntichains.PaddedEncoding
import PatternAntichains.TileHits
import PatternAntichains.TileDecode
import PatternAntichains.ReserveSelection
import PatternAntichains.PaddedWords
import PatternAntichains.PaddedMenu
import PatternAntichains.Ruler
import PatternAntichains.Blueprint
import PatternAntichains.GridTiles
import PatternAntichains.GridFill
import PatternAntichains.GridBands
import PatternAntichains.GlobalMarks
import PatternAntichains.GlobalPieces
import PatternAntichains.GridRead
import PatternAntichains.StripTest
import PatternAntichains.SelectedTrack
import PatternAntichains.GridSwitch
import PatternAntichains.PhysicalSites
import PatternAntichains.GridSolution
import PatternAntichains.GridCost
import PatternAntichains.GridTotal
import PatternAntichains.StripCount
import PatternAntichains.ReserveRisk
import PatternAntichains.Realize
import PatternAntichains.Wiring
import PatternAntichains.WiredSolution
import PatternAntichains.Likelihood
import PatternAntichains.Threshold
import PatternAntichains.PoolTilt
import PatternAntichains.TiltScales
import PatternAntichains.RiskLimit
import PatternAntichains.OpenScore
import PatternAntichains.SharpThreshold
import PatternAntichains.UniformThreshold
import PatternAntichains.SharedGraph
import PatternAntichains.TunedGraph
import PatternAntichains.CoinFiber
import PatternAntichains.Conditioned
import PatternAntichains.LayerLaw
import PatternAntichains.WindowLaw
import PatternAntichains.GroupBound
import PatternAntichains.CoinNoise
import PatternAntichains.TotalScore
import PatternAntichains.LengthTransfer
import PatternAntichains.Residual
import PatternAntichains.MenuBridge
import PatternAntichains.LogProfile
import PatternAntichains.ScoreLimits
import PatternAntichains.LocalNormal
import PatternAntichains.WordRatio
import PatternAntichains.WindowFloor
import PatternAntichains.PositiveWindow
import PatternAntichains.MenuWindows
import PatternAntichains.ProfileBridge
import PatternAntichains.LevelCeiling
import PatternAntichains.Apportion
import PatternAntichains.LabelStep
import PatternAntichains.Dial
import PatternAntichains.OrdinaryPools
import PatternAntichains.PoolBoard
import PatternAntichains.Targets
import PatternAntichains.ChooseLabels
import PatternAntichains.CeilingLimits
import PatternAntichains.PrefixBound
import PatternAntichains.BothWindows
import PatternAntichains.Attainment
import PatternAntichains.ScaleCost
import PatternAntichains.FillBudget
import PatternAntichains.RangeControl
import PatternAntichains.ChooseRange
import PatternAntichains.ActualSize
import PatternAntichains.FixedMenu
import PatternAntichains.Requests
import PatternAntichains.Together
import PatternAntichains.JointMenu
import PatternAntichains.WordOrder
import PatternAntichains.PriceMenu
import PatternAntichains.Geometric
import PatternAntichains.GeometricSum
import PatternAntichains.OptimalRequests
import PatternAntichains.Diagonal
import PatternAntichains.SharpValues
import PatternAntichains.Extrema

namespace Patterns
open Finset
open scoped Classical
noncomputable section

/-- Restricting to one length gives the largest level. -/
theorem one_length (σ π : Pattern) : widthAtMost σ π 1 = largest σ π :=
  oneWidth_eq σ π

/-- All patterns of an increasing top form a chain of width one. -/
theorem chain_check (n : ℕ) : width (increasing 0) (increasing n) = 1 :=
  increasing_width n

/-- The top 213 gives two distinct patterns from three position pairs. -/
theorem pair_check : (level (interval (increasing 0) p213) 2).card = 2 :=
  two_pairs

/-- The full interval below 213 has largest level and width both equal to two. -/
theorem width_check : largest (increasing 0) p213 = 2 ∧ width (increasing 0) p213 = 2 :=
  example_213

/-- Uniformly select k positions and delete a uniform entry. The expected positive
decrease of the reciprocal occurrence weight is at most (1 − density) / k. -/
theorem deletion (σ π : Pattern) {k : ℕ} (hk : 0 < k) (hle : k ≤ π.len) :
    dropMean σ π k ≤ (1 - density σ π k) / k :=
  drop_bound σ π hk hle

variable {σ π : Pattern} {r : ℕ}

/-- For any bottom contained in the top, the unrestricted width satisfies
the logarithmic bound with error 2^(n+1) / ((n+1) B). -/
theorem finite_width (hs : σ ≤ π) :
    (width σ π : ℝ) / central π.len ≤
      fraction σ π * (1 + Real.log (1 / fraction σ π)) + error π.len :=
  width_bound hs

/-- With at most r lengths, the power expression replaces the logarithm. -/
theorem finite_restricted (hs : σ ≤ π) (hr : 2 ≤ r) :
    (widthAtMost σ π r : ℝ) / central π.len ≤
      fraction σ π * (1 + ((r : ℝ)-1) * (1 - fraction σ π ^ (1/((r : ℝ)-1)))) +
        error π.len :=
  restricted_bound hs hr

/-- Mixing arbitrary lengths gains at most (1/e + error) times B. -/
theorem finite_gain (hs : σ ≤ π) :
    ((width σ π : ℝ) - largest σ π) / central π.len ≤
      1 / Real.exp 1 + error π.len :=
  deficit_bound hs

/-- Mixing at most r lengths gains at most ((1-1/r)^r + error) times B. -/
theorem finite_restricted_gain (hs : σ ≤ π) (hr : 2 ≤ r) :
    ((widthAtMost σ π r : ℝ) - largest σ π) / central π.len ≤
      (1-1/(r : ℝ))^r + error π.len :=
  restricted_deficit_bound hs hr

open Filter
open scoped Topology

/-- The explicit error tends to zero, with a square-root bound for every n. -/
theorem vanishing_error :
    (∀ n : ℕ, error n ≤ Real.sqrt (32 / ((n : ℝ)+1))) ∧ Tendsto error atTop (𝓝 0) :=
  ⟨error_rate,error_limit⟩

/-- Every sufficiently long top, with any contained bottom, gains at most
(1/e + δ) times B. -/
theorem limit_gain {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ σ π : Pattern, π.len = n → σ ≤ π →
      ((width σ π : ℝ) - largest σ π) / central n ≤ 1 / Real.exp 1 + δ :=
  uniform_gain hδ

/-- The threshold for the restricted gain works simultaneously for all r ≥ 2. -/
theorem limit_restricted_gain {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ σ π : Pattern, π.len = n → σ ≤ π → ∀ r : ℕ, 2 ≤ r →
      ((widthAtMost σ π r : ℝ) - largest σ π) / central n ≤ (1-1/(r : ℝ))^r + δ :=
  uniform_restricted_gain hδ

/- Separate finite construction lemmas. These do not establish attainment. -/

variable {l : ℕ}

/-- A class can be selected exactly when its required bits are retained. -/
theorem gates (I A : Word l) : compatible I A ↔ I ⊆ A := gate_iff I A

/-- Two successive triples in a gate band force its distinguished bit. -/
theorem two_triples {bit : Prop} {G : GateBand π bit} (x y : GateTriple G)
    (h : x.last < y.first) : bit := gate_forced x y h

/-- The effective threshold moves down by at most l log(2) / s. -/
theorem threshold_shift {t : Word l → ℝ} (ht : Antitone t) {s : ℝ} (hs : 0 < s)
    (A : Word l) : t A - l * Real.log 2 / s ≤ shifted t s A ∧ shifted t s A ≤ t A :=
  shift_bound ht hs A

/-- Given good-set injectivity and bit monotonicity, grouping selected sets
by strictly increasing thresholds makes an antichain of the claimed size. -/
theorem menu (S : Finset (Positions π)) (bits : Positions π → Word l)
    (t : Word l → ℝ) (ht : Antitone t)
    (good : ∀ s ∈ S, σ ≤ pattern π s)
    (decode : Set.InjOn (pattern π) ↑S)
    (mono : ∀ s ∈ S, ∀ u ∈ S, pattern π s ≤ pattern π u → bits s ⊆ bits u)
    (groups : ∀ s ∈ S, ∀ u ∈ S, s.card < u.card → t (bits s) < t (bits u))
    (few : (S.image card).card ≤ r) :
    Anti (S.image (pattern π)) ∧ S.card ≤ widthAtMost σ π r :=
  selector S bits t ht good decode mono groups few

/-- Given chain counts and blocked rows, every increasing chain reaching
the anchor height uses one anchor in each anchor row and nothing else. -/
theorem anchors (G : AnchorData π) {C : Positions π}
    (hc : IncreasingOn π C) (hh : height G ≤ C.card) :
    C ⊆ G.anchors ∧ C.image G.row = G.anchors.image G.row ∧ C.card = height G :=
  rigidity G hc hh

/-- With every line occupied and the required neighboring witnesses, two
selected sets inducing the same pattern are equal. -/
theorem unique_decoding {layout : Fin π.len → Cell} (hi : Function.Injective layout) :
    Set.InjOn (pattern π) {S | CoveredGrid layout S} := injective_grid hi

/-- The disagreement graph of two canonical solutions has no isolated
vertex and no component consisting of just one edge. -/
theorem canonical_pairs {L R : Type} [DecidableEq L] [DecidableEq R]
    {P : TableSystem L R} {x u : L → ℕ} {y v : R → ℕ}
    (h : P.Canonical x y) (g : P.Canonical u v) :
    (∀ i, x i ≠ u i → ∃ j, P.edge i j ∧ y j ≠ v j) ∧
    (∀ j, y j ≠ v j → ∃ i, P.edge i j ∧ x i ≠ u i) ∧
    (∀ i j, P.edge i j → x i ≠ u i → y j ≠ v j →
      (∃ b, P.edge i b ∧ b ≠ j ∧ y b ≠ v b) ∨
      (∃ a, P.edge a j ∧ a ≠ i ∧ x a ≠ u a)) :=
  TableSystem.no_small_components h g

/-- The finite menu bound for covered subsets. Decoding follows from the grid
witnesses, and word monotonicity follows from gate coverage and the chain
in the bottom. The construction still has to supply these hypotheses. -/
theorem covered_menu {G : AnchorData π} {B : G.Bands}
    (gates : Fin l → AnchorData.Gate B) (S : Finset (Positions π))
    {layout : Fin π.len → Cell} (hi : Function.Injective layout)
    (t : Word l → ℝ) (ht : Antitone t)
    (chain : increasing (height G) ≤ σ)
    (good : ∀ s ∈ S, σ ≤ pattern π s)
    (grid : ∀ s ∈ S, CoveredGrid layout s)
    (cover : ∀ s ∈ S, ∀ i, (gates i).Covered s)
    (groups : ∀ s ∈ S, ∀ u ∈ S, s.card < u.card →
      t (AnchorData.Gate.bits gates s) < t (AnchorData.Gate.bits gates u))
    (few : (S.image card).card ≤ r) :
    Anti (S.image (pattern π)) ∧ S.card ≤ widthAtMost σ π r := by
  refine selector S (AnchorData.Gate.bits gates) t ht good ?_ ?_ groups few
  · intro s hs u hu he
    exact injective_grid hi (grid s hs) (grid u hu) he
  · intro s hs u _ he
    exact AnchorData.Gate.word_mono gates (cover s hs) (chain.trans (good s hs)) he

/-- Every fixed λ in (0,1) is attained by a single sequence of intervals.
It realizes all restricted constants and the unrestricted constant together. -/
theorem attainment {u : ℝ} (hu : 0 < u) (hu' : u < 1) :
    ∃ σ π : ℕ → Pattern, (∀ n, (π n).len = n ∧ σ n ≤ π n) ∧
      Tendsto (fun n => (largest (σ n) (π n):ℝ)/central n) atTop (𝓝 u) ∧
      (∀ r : ℕ, 2 ≤ r → Tendsto (fun n => (widthAtMost (σ n) (π n) r:ℝ)/central n)
        atTop (𝓝 (u*(1+((r:ℝ)-1)*(1-u^(1/((r:ℝ)-1))))))) ∧
      Tendsto (fun n => (width (σ n) (π n):ℝ)/central n)
        atTop (𝓝 (u*(1+Real.log (1/u)))) :=
  Array.attainment hu hu'

/-- Both limits are of actual maxima over all intervals at each top length.
See Array.max_witness for the finite maximizers. -/
theorem sharp_maxima :
    (∀ r : ℕ, 2 ≤ r →
      Tendsto (Array.maximumGain (fun σ π => widthAtMost σ π r))
        atTop (𝓝 ((1-1/(r:ℝ))^r))) ∧
    Tendsto (Array.maximumGain width) atTop (𝓝 (1/Real.exp 1)) :=
  ⟨fun _ h => Array.restricted_gain h,Array.unrestricted_gain⟩
