import PatternAntichains.Limits
import PatternAntichains.Small
import PatternAntichains.Anchors
import PatternAntichains.Decode
import PatternAntichains.Selector
import PatternAntichains.Pairs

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
