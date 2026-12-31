import PatternAntichains.AsymptoticErrors
import Mathlib.Topology.Sequences

/-! Compactness promotes the sequential estimates to one cutoff for all
parameters and pools. The compact bound on M need not exclude zero. -/
namespace Patterns.Trial
open Filter Topology
noncomputable section

variable {c K : ℝ} {U B : Set ℝ}

/-- Counterexamples at arbitrarily large κ would have a subsequence with
convergent α and M, while the graph types and the pools may still vary. -/
theorem uniform_paper (hc : 0 < c) (hu : IsCompact U) (hp : U ⊆ Set.Ioi 0)
    (hb : IsCompact B) (P : Paper c K → Prop)
    (h : ∀ {s : ℕ → Paper c K} {a b : ℝ}, Reg s a →
      Tendsto (fun n => (s n).M) atTop (𝓝 b) → ∀ᶠ n in atTop, P (s n)) :
    ∃ k₀, ∀ w : Paper c K, k₀ ≤ w.k → w.α ∈ U → w.M ∈ B → P w := by
  by_contra! hbad
  choose s hs using hbad
  obtain ⟨a,ha,f,hf,tf⟩ := hu.tendsto_subseq (x := fun n => (s n).α) fun n => (hs n).2.1
  obtain ⟨b,_,g,hg,tg⟩ := hb.tendsto_subseq (x := fun n => (s (f n)).M)
    fun n => (hs (f n)).2.2.1
  have grow : Tendsto (fun n => (s n).k) atTop atTop :=
    tendsto_atTop_mono (fun n => (hs n).1) tendsto_id
  have l : Reg (s ∘ f ∘ g) a := ⟨hc,hp ha,
    (grow.comp hf.tendsto_atTop).comp hg.tendsto_atTop,tf.comp hg.tendsto_atTop⟩
  obtain ⟨n,hn⟩ := (h l tg).exists
  exact (hs (f (g n))).2.2.2 hn

/-- Uniform first and far moments for the paper's full parameter family.
The only term still separated in the second moment is the actual near sum. -/
theorem uniform_first_far (hc : 0 < c) (hu : IsCompact U) (hp : U ⊆ Set.Ioi 0)
    (hb : IsCompact B) {ε : ℝ} (he : 0 < ε) :
    ∃ k₀, ∀ w : Paper c K, k₀ ≤ w.k → w.α ∈ U → w.M ∈ B → w.Estimates ε :=
  uniform_paper hc hu hp hb _ fun l m => l.estimates m he

end
end Patterns.Trial
