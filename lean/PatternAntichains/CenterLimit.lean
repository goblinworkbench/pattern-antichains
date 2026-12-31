import PatternAntichains.GraphLimit

/-! Both bounds on the mean tend to 3α/8. The total missing rank
contribution vanishes even when the hub omits a fixed fraction of labels. -/
namespace Patterns.Trial
open Filter Topology
noncomputable section

variable {c K a : ℝ} {s : ℕ → Paper c K} (l : Reg s a)
include l

theorem Reg.plus_scaled :
    Tendsto (fun n => (s n).x^2 * (s n).A.rPlus) atTop (𝓝 2) := by
  have h := l.q_scaled.div l.p_half (by norm_num)
  rw [show (1:ℝ)/(1/2) = 2 by norm_num] at h
  refine h.congr' (Eventually.of_forall fun n => ?_)
  let w := s n
  have eq : w.A.rPlus * w.A.p = w.A.q := by
    rw [Model.rPlus,← pow_succ,Nat.sub_add_cancel w.A.degree]
    rfl
  change w.x^2*w.A.q/w.A.p = w.x^2*w.A.rPlus
  rw [div_eq_iff w.A.pos.ne',mul_assoc,eq]

theorem Reg.minus_scaled :
    Tendsto (fun n => (s n).x^2 * (s n).A.rMinus) atTop (𝓝 1) := by
  have h := (l.plus_scaled.mul (l.p_half.const_sub 1)).div (l.q_zero.const_sub 1) (by norm_num)
  rw [show (2:ℝ)*(1-1/2)/(1-0) = 1 by norm_num] at h
  refine h.congr' (Eventually.of_forall fun n => ?_)
  simp only [Pi.div_apply,Model.rMinus,Model.rPlus]
  ring

theorem Reg.rank_scaled :
    Tendsto (fun n => (s n).x^4 * (s n).A.rankScale) atTop (𝓝 (3/8)) := by
  have h := ((l.p_half.mul l.minus_scaled).div_const 2).mul
    ((l.minus_scaled.add l.plus_scaled).div_const 2)
  rw [show (1/2:ℝ)*1/2*((1+2)/2) = 3/8 by norm_num] at h
  refine h.congr' (Eventually.of_forall fun n => ?_)
  simp only [Model.rankScale]
  ring

theorem Reg.edge_scaled :
    Tendsto (fun n => (s n).x^2 * (s n).A.edgeBound) atTop (𝓝 4) := by
  have h := (l.p_half.mul l.plus_scaled).mul (l.plus_scaled.add l.plus_scaled)
  rw [show (1/2:ℝ)*2*(2+2) = 4 by norm_num] at h
  refine h.congr' (Eventually.of_forall fun n => ?_)
  simp only [Model.edgeBound, Paper.x]
  ring

theorem Reg.variance_zero :
    Tendsto (fun n => (s n).A.varianceBound) atTop (𝓝 0) := by
  have h := ((l.alpha.const_mul 2).mul (l.r_zero.div_atTop l.x_inf)).mul (l.edge_scaled.pow 2)
  rw [mul_zero,zero_mul] at h
  refine h.congr' (Eventually.of_forall fun n => ?_)
  simp only [Model.varianceBound,Nat.cast_mul,Nat.cast_ofNat]
  let w := s n
  change 2*(w.h*w.d/w.x^2)*(w.d/w.x/w.x)*(w.x^2*w.A.edgeBound)^2 =
    w.d*w.h*(2*w.d*w.A.edgeBound^2)
  have := w.x_pos
  field_simp

theorem Reg.deficit_zero :
    Tendsto (fun n => (s n).A.rankDeficit / ((s n).h*(s n).x)) atTop (𝓝 0) := by
  have h := (l.x_inf.const_div_atTop 4).add (l.h_inf.const_div_atTop 1)
  rw [add_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun n => div_nonneg (s n).deficit.1 (mul_pos (s n).h_pos (s n).x_pos).le) ?_
  intro n
  have := (s n).h_pos
  have := (s n).x_pos
  refine (div_le_div_of_nonneg_right (s n).deficit.2
    (mul_pos (s n).h_pos (s n).x_pos).le).trans_eq ?_
  dsimp only
  field_simp

theorem Reg.center_low :
    Tendsto (fun n => (s n).A.centerLow) atTop (𝓝 (3*a/8)) := by
  have h := (((l.tilt_one.pow 2).mul l.rank_scaled).mul l.alpha).mul (l.deficit_zero.const_sub 1)
  rw [show (1:ℝ)^2*(3/8)*a*(1-0) = 3*a/8 by ring] at h
  refine h.congr' (Eventually.of_forall fun n => ?_)
  simp only [Model.centerLow,Model.capacity,Nat.cast_mul]
  let w := s n
  change w.A.tilt^2*(w.x^4*w.A.rankScale)*(w.h*w.d/w.x^2)*(1-w.A.rankDeficit/(w.h*w.x)) =
    w.A.tilt^2*w.A.rankScale*(w.d*w.h*w.x^2-w.x*(w.d*w.A.rankDeficit))
  have := w.x_pos
  have := w.h_pos
  field_simp

theorem Reg.center_high :
    Tendsto (fun n => (s n).A.centerHigh) atTop (𝓝 (3*a/8)) := by
  have h := (((l.tilt_one.inv₀ one_ne_zero).pow 2).mul l.rank_scaled).mul l.alpha
  rw [show (1:ℝ)⁻¹^2*(3/8)*a = 3*a/8 by ring] at h
  refine h.congr' (Eventually.of_forall fun n => ?_)
  simp only [Model.centerHigh,Model.capacity,Nat.cast_mul]
  let w := s n
  change w.A.tilt⁻¹^2*(w.x^4*w.A.rankScale)*(w.h*w.d/w.x^2) =
    w.A.tilt⁻¹^2*w.A.rankScale*(w.d*w.h*w.x^2)
  have := w.x_pos
  field_simp

theorem Reg.t_limit : Tendsto (fun n => (s n).t) atTop (𝓝 (3*a/8)) :=
  (l.alpha.const_mul 3).div_const 8

theorem Reg.deviation_zero :
    Tendsto (fun n => (s n).A.deviationBound (s n).t) atTop (𝓝 0) := by
  have b := (l.t_limit.sub l.center_low).max (l.center_high.sub l.t_limit)
  simpa only [sub_self,max_self,zero_pow (by decide : 2 ≠ 0),add_zero] using
    l.variance_zero.add (b.pow 2)

end
end Patterns.Trial
