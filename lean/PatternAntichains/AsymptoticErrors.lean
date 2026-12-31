import PatternAntichains.MoveLimit
import PatternAntichains.DiscardLimit

/-! The graph-uniform first moment and the complete far contribution.
The remaining near sum is the actual sum of canonical pairs. -/
namespace Patterns.Trial
open Filter Topology Matching
open Real (exp)
noncomputable section

variable {c K a b : ℝ} {s : ℕ → Paper c K} (l : Reg s a)
  (mass : Tendsto (fun n => (s n).M) atTop (𝓝 b))
include l mass

theorem Reg.mass_limit :
    Tendsto (fun n => (s n).A.M₁) atTop (𝓝 (b * exp (3*a/8))) := by
  simp_rw [Paper.scale]
  exact mass.mul l.t_limit.rexp

theorem Reg.first_zero :
    Tendsto (fun n => (s n).A.firstError (s n).t) atTop (𝓝 0) := by
  have h := (l.mass_limit mass).mul ((l.move_zero 1).add l.deviation_zero.sqrt)
  rw [Real.sqrt_zero,add_zero,mul_zero] at h
  exact h

theorem Reg.far_zero :
    Tendsto (fun n => let w := s n
      w.A.farError w.h w.m w.δ w.t) atTop (𝓝 0) := by
  have h₀ : Tendsto (fun n => 0*(s n).T) atTop (𝓝 0) := by
    simp only [zero_mul]
    exact tendsto_const_nhds
  have h := ((l.mass_limit mass).pow 2).mul ((l.prefactor_one.mul l.discard_zero).add
    (((l.moderate_limit (b := fun _ => 0) h₀).mul l.replacement_zero).sqrt))
  simp only [mul_zero,Real.sqrt_zero,add_zero] at h
  exact h

theorem Reg.graph_difference :
    Tendsto (fun n => (s n).M^2 * ((s n).A.graphBound (s n).m - exp (s n).α))
      atTop (𝓝 0) := by
  simpa only [sub_self,mul_zero] using (mass.pow 2).mul (l.graph_limit.sub l.alpha.rexp)

omit l mass in
def Paper.Estimates (w : Paper c K) (ε : ℝ) : Prop :=
  w.A.firstError w.t < ε ∧ w.A.farError w.h w.m w.δ w.t < ε ∧
  |w.A.graphBound w.m - exp w.α| < ε ∧
  (∀ g : Graph w.C w.V, |w.A.moment (edgeSet g) 1 - w.M| < ε) ∧
  |w.A.average 1 - w.M| < ε ∧
  w.A.far w.h ≤ w.M^2 * exp w.α + ε ∧
  w.A.average 2 ≤ w.M + w.A.near w.h + w.M^2 * exp w.α + ε

theorem Reg.estimates {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in atTop, (s n).Estimates ε := by
  have hg := (l.graph_limit.sub l.alpha.rexp).abs
  rw [sub_self,abs_zero] at hg
  have e := (l.graph_difference mass).add (l.far_zero mass)
  have f := (l.first_zero mass).add e
  rw [add_zero] at e
  rw [add_zero,add_zero] at f
  filter_upwards [l.finite_moments, (l.first_zero mass).eventually_lt_const he,
    (l.far_zero mass).eventually_lt_const he,hg.eventually_lt_const he,
    e.eventually_lt_const he,f.eventually_lt_const he] with n hn r u g p q
  obtain ⟨fixed,avg,far,second⟩ := hn
  refine ⟨r,u,g,fun G => (fixed G).trans_lt r,avg.trans_lt r,?_,?_⟩
  · linarith only [far,p]
  · linarith only [second,q,(abs_le.mp avg).2]

end
end Patterns.Trial
