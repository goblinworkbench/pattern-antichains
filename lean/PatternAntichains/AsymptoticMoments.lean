import PatternAntichains.Compact
import PatternAntichains.NearLimit

/-! §6, Lemma (Moments). A single lower bound on the alphabet size
works for every class size, graph in the first moment, availability
pattern and opening probability in the prescribed ranges. -/
namespace Patterns.Trial
open Filter Topology Matching
open Real (exp)
noncomputable section

variable {c K : ℝ} {U B : Set ℝ}

/-- Full uniform error control, with the graph, far and near bounds
available separately for subsequent applications. -/
theorem uniform_errors (hc : 0 < c) (hu : IsCompact U) (hp : U ⊆ Set.Ioi 0)
    (hb : IsCompact B) {ε : ℝ} (he : 0 < ε) :
    ∃ D₀, ∀ w : Paper c K, D₀ ≤ w.D → w.α ∈ U → w.M ∈ B →
      w.Estimates ε ∧ w.A.near w.h < ε := by
  have h := uniform_paper hc hu hp hb (fun w : Paper c K =>
    w.Estimates ε ∧ w.A.near w.h < ε) fun l m =>
      (l.estimates m he).and ((l.near_zero m).eventually_lt_const he)
  obtain ⟨k,hk⟩ := h
  refine ⟨2^k+2,fun w hw => hk w ?_⟩
  rw [w.size] at hw
  by_contra! bad
  have h' := Nat.pow_le_pow_right (by decide : 0 < 2) bad.le
  omega

/-- The first expectation is over sites with the graph fixed. The second
averages over both independent matchings and sites. M and α are the exact
parameters of the same experiment, and may vary with D. -/
theorem asymptotic_moments (hc : 0 < c) (hu : IsCompact U) (hp : U ⊆ Set.Ioi 0)
    (hb : IsCompact B) {ε : ℝ} (he : 0 < ε) :
    ∃ D₀, ∀ w : Paper c K, D₀ ≤ w.D → w.α ∈ U → w.M ∈ B →
      (∀ g : Graph w.C w.V, |w.A.moment (edgeSet g) 1 - w.M| < ε) ∧
      w.A.average 2 ≤ w.M + w.M^2 * exp w.α + ε := by
  obtain ⟨D₀,h⟩ := uniform_errors (K := K) hc hu hp hb (half_pos he)
  refine ⟨D₀,fun w hw ha hm => ?_⟩
  obtain ⟨⟨_,_,_,first,_,_,second⟩,near⟩ := h w hw ha hm
  exact ⟨fun g => (first g).trans (half_lt_self he),by linarith only [second,near]⟩

end
end Patterns.Trial
