import PatternAntichains.Collisions

/-! The three scalings of the sharp graph estimate and the slope conditions
for truncation, with the exceptional label pool included. -/
namespace Patterns.Trial
open Finset Filter Topology Far Agreement Matching
open Real (exp)
noncomputable section

variable {c K a : ℝ} {s : ℕ → Paper c K} (l : Reg s a)
include l

theorem Reg.collision_limit {f : ℕ → ℝ} (hf : ∀ n,
    (s n).T ≤ f n ∧ f n ≤ (s n).h*(s n).ordinary + (s n).δ) :
    Tendsto (fun n => f n / (s n).T) atTop (𝓝 1) := by
  have ord := (l.tilt_one.inv₀ one_ne_zero).div
    ((l.x_inf.const_div_atTop 1).const_sub 1) (by norm_num)
  have hub := ((tendsto_const_nhds (x := 2+c⁻¹)).div l.tilt_one one_ne_zero).div_atTop l.h_inf
  have b := ord.add hub
  rw [inv_one,sub_zero,div_one,add_zero] at b
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds b
    (fun n => (one_le_div (s n).T_pos).mpr (hf n).1) ?_
  intro n
  let w := s n
  refine (div_le_div_of_nonneg_right (hf n).2 w.T_pos.le).trans_eq ?_
  change (w.h * (w.A.tilt⁻¹ / (w.x-1)) + (2+c⁻¹)/w.A.tilt/w.x) / (w.h/w.x) =
    w.A.tilt⁻¹ / (1 - 1/w.x) + (2+c⁻¹)/w.A.tilt/w.h
  have := w.h_pos
  have := w.x_pos
  have := sub_pos.mpr w.x_gt
  rw [show 1 - 1/w.x = (w.x-1)/w.x by field_simp]
  field_simp

theorem Reg.left_rate : Tendsto (fun n => (s n).L / (s n).T) atTop (𝓝 1) :=
  l.collision_limit (fun n => ((s n).totals l.hc).1)

theorem Reg.right_rate : Tendsto (fun n => (s n).R / (s n).T) atTop (𝓝 1) :=
  l.collision_limit (fun n => ((s n).totals l.hc).2)

theorem Reg.zT : Tendsto (fun n => (s n).z*(s n).T) atTop (𝓝 0) := by
  simp_rw [Paper.zT]
  simpa only [mul_zero] using l.u_one.mul l.r_zero

theorem Reg.sharp_main : Tendsto (fun n => (s n).z*(s n).L*(s n).R) atTop (𝓝 a) := by
  have h := ((l.u_one.mul l.alpha).mul l.left_rate).mul l.right_rate
  rw [one_mul,mul_one,mul_one] at h
  refine h.congr' (Eventually.of_forall fun n => ?_)
  let w := s n
  change w.u*w.α*(w.L/w.T)*(w.R/w.T) = w.z*w.L*w.R
  rw [w.α_eq,← mul_assoc, mul_right_comm w.u,← w.zT]
  have := w.T_pos
  field_simp

theorem Reg.sharp_cut : Tendsto (fun n => (s n).z*(s n).m) atTop (𝓝 0) := by
  simp_rw [Paper.m, mul_left_comm _ (2:ℝ)]
  simpa only [mul_zero] using l.zT.const_mul 2

theorem Reg.sharp_small : Tendsto (fun n => (s n).L*(s n).z) atTop (𝓝 0) := by
  have h := l.left_rate.mul l.zT
  rw [mul_zero] at h
  refine h.congr' (Eventually.of_forall fun n => ?_)
  dsimp only
  have := (s n).T_pos
  field_simp

theorem Reg.graph_limit :
    Tendsto (fun n => (s n).A.graphBound (s n).m) atTop (𝓝 (exp a)) :=
  sharp_limit l.sharp_main l.sharp_cut l.sharp_small

theorem Reg.slope_zero :
    Tendsto (fun n => slope (s n).A.beta (s n).z (rate univ (s n).A.P.collision))
      atTop (𝓝 0) := by
  have h := (l.beta_zero.const_mul 2).add (l.sharp_small.const_mul (2 * exp 3))
  rw [mul_zero,mul_zero,add_zero] at h
  refine h.congr' (Eventually.of_forall fun n => ?_)
  simp only [slope,rate,Paper.L]
  ring

/-- Specialize the finite inequalities with H = h. No extra conditions on
the agreement laws or on the graph are left to supply. -/
theorem Reg.finite_moments :
    ∀ᶠ n in atTop, let w := s n
      (∀ g : Graph w.C w.V, |w.A.moment (edgeSet g) 1 - w.M| ≤ w.A.firstError w.t) ∧
      |w.A.average 1 - w.M| ≤ w.A.firstError w.t ∧
      w.A.far w.h ≤ w.M^2 * w.A.graphBound w.m + w.A.farError w.h w.m w.δ w.t ∧
      w.A.average 2 ≤ w.A.average 1 + w.A.near w.h +
        w.M^2 * w.A.graphBound w.m + w.A.farError w.h w.m w.δ w.t := by
  filter_upwards [l.degree, l.beta_zero.eventually_lt_const (by norm_num : (0:ℝ) < 1/2),
    l.slope_zero.eventually_lt_const (by norm_num : (0:ℝ) < 3)] with n h b t
  have p := (s n).caps l.hc
  exact (s n).A.sharp_moments h (show (s n).h < 2*(s n).h by linarith [(s n).h_pos])
    p.1 p.2.1 p.2.2 (by linarith) t.le (show 0 ≤ 2*(s n).T by linarith [(s n).T_pos])
    (s n).α_pos.le (s n).scale

end
end Patterns.Trial
