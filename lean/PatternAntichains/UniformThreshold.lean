import PatternAntichains.SharpThreshold

namespace Patterns.Trial
open Finset Matching Moment Sites Agreement
open Real (exp log)
open scoped Classical
noncomputable section

open Filter Topology
open Real (sqrt)

/-- A single cutoff and label tolerance suffice on prescribed compact
ranges, even when the target, graph types and label pools all vary. -/
theorem uniform_threshold {c K γ δ : ℝ} {U T : Set ℝ}
    (hc : 0 < c) (hu : IsCompact U) (hp : U ⊆ Set.Ioi 0)
    (ht : IsCompact T) (hd : 0 < δ) :
    ∃ k₀ : ℕ, ∃ η : ℝ, 0 < η ∧ ∀ (w : Paper c K) (t : ℝ),
      k₀ ≤ w.k → w.α ∈ U → t ∈ T → w.shifted →
      |w.fair.M - exp (w.α/2-sqrt w.α*t)| < η →
      w.A.errors t γ < 2*exp (-sqrt w.α*γ) + δ := by
  by_contra! bad
  have z (n : ℕ) := bad n (1/((n:ℝ)+1)) (by positivity)
  choose s v h using z
  obtain ⟨a,ha,f,hf,tf⟩ := hu.tendsto_subseq (x := fun n => (s n).α) fun n => (h n).2.1
  obtain ⟨t,_,g,hg,tg⟩ := ht.tendsto_subseq (x := fun n => v (f n))
    fun n => (h (f n)).2.2.1
  let J := f ∘ g
  let u := s ∘ J
  have j : Tendsto J atTop atTop := hf.tendsto_atTop.comp hg.tendsto_atTop
  have grow : Tendsto (fun n => (s n).k) atTop atTop :=
    tendsto_atTop_mono (fun n => (h n).1) tendsto_id
  have l : Reg u a := ⟨hc,hp ha,grow.comp j,tf.comp hg.tendsto_atTop⟩
  have e (n) : (u n).shifted := (h (J n)).2.2.2.1
  have vt : Tendsto (v ∘ J) atTop (𝓝 t) := tg
  have err := tendsto_one_div_add_atTop_nhds_zero_nat.comp j
  have b : Tendsto (fun n => (u n).fair.M - exp ((u n).α/2-sqrt (u n).α*v (J n)))
      atTop (𝓝 0) := by
    apply squeeze_zero_norm (fun n => ?_) err
    rw [Real.norm_eq_abs]
    exact (h (J n)).2.2.2.2.1.le
  have m := b.add ((l.alpha.div_const 2).sub (l.alpha.sqrt.mul vt)).rexp
  simp only [Function.comp_apply,sub_add_cancel,zero_add] at m
  let R := 2*exp (-sqrt a*γ)+δ/2
  have tails := l.sharp_threshold e m vt (γ := γ) (R := R) (by unfold R; linarith)
  have d := (((l.alpha.sqrt.neg.mul_const γ).rexp.const_mul 2).add_const δ)
  obtain ⟨n,hn,r⟩ := (tails.and (d.eventually_const_lt (show R < _ by
    unfold R; linarith))).exists
  exact (hn.trans r).not_ge (h (J n)).2.2.2.2.2

end
end Patterns.Trial
