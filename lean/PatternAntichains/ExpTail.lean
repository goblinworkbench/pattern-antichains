import PatternAntichains.GraphLimit

/-! Truncation of the rough graph weight. The exponential rate remains
negative after the label tilt, even above the one-sided cut. -/
namespace Patterns.Trial
open Filter Topology
open Real (exp)
noncomputable section

theorem exp_linear_upper (x : ℝ) : (1-x)*exp x ≤ 1 := by
  have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-x)) (Real.exp_pos x).le
  rw [← Real.exp_add,neg_add_cancel,Real.exp_zero] at h
  linarith

theorem exp_one_lt_three : exp 1 < 3 := by
  have h : exp (1/6) ≤ 6/5 := by linarith [exp_linear_upper (1/6)]
  have b := pow_le_pow_left₀ (Real.exp_pos _).le h 6
  rw [← Real.exp_nat_mul,show (↑(6:ℕ) : ℝ) * (1/6) = 1 by norm_num] at b
  exact b.trans_lt (by norm_num)

theorem exp_three_fifths : exp (3/5) < 2 := by
  have h : exp (1/5) ≤ 5/4 := by linarith [exp_linear_upper (1/5)]
  have b := pow_le_pow_left₀ (Real.exp_pos _).le h 3
  rw [← Real.exp_nat_mul,show (↑(3:ℕ) : ℝ) * (1/5) = 3/5 by norm_num] at b
  exact b.trans_lt (by norm_num)

variable {c K a : ℝ} (w : Paper c K)

theorem Paper.T_eq : w.T = w.v*w.r := by
  rw [Paper.T,w.h_eq,Paper.r]
  ring

theorem Paper.u_pos : 0 < w.u :=
  sub_pos.mpr (one_lt_inv₀ w.A.pos |>.mpr w.A.lt)

theorem Paper.zh : w.z*w.h = w.u*w.d := by
  rw [Paper.z,w.h_eq]
  have := w.v_pos
  field_simp

variable {s : ℕ → Paper c K} (l : Reg s a)
include l

theorem Reg.v_inf : Tendsto (fun n => (s n).v) atTop atTop := by
  refine tendsto_atTop_mono' _ ?_ l.T_inf
  filter_upwards [l.r_zero.eventually_lt_const zero_lt_one] with n h
  rw [Paper.T_eq]
  exact mul_le_of_le_one_right (s n).v_pos.le h.le

/-- The geometric decay here will also handle large disagreement sets. -/
theorem Reg.exp_growth :
    Tendsto (fun n => exp ((s n).u*(s n).d/4) * (s n).r) atTop (𝓝 0) := by
  have h := (tendsto_self_mul_const_pow_of_lt_one (by positivity : 0 ≤ exp (3/5)/2)
    (by linarith [exp_three_fifths])).comp l.grow
  have b := h.const_mul 2
  rw [mul_zero] at b
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds b
    (Eventually.of_forall fun n => mul_nonneg (Real.exp_pos _).le (s n).r_pos.le) ?_
  filter_upwards [l.u_one.eventually_lt_const (by norm_num : (1:ℝ) < 6/5)] with n hn
  let w := s n
  change exp (w.u*w.d/4) * (w.d/w.x) ≤ 2*(w.k * (exp (3/5)/2)^w.k)
  have h₁ : w.u*w.d/4 ≤ w.k * (3/5) := by
    have := mul_le_mul_of_nonneg_right hn.le w.d_pos.le
    change w.u*w.d ≤ 6/5*w.d at this
    rw [w.d_eq] at this ⊢
    linarith
  calc
    _ ≤ exp (w.k*(3/5)) * (w.d/2^w.k) :=
      mul_le_mul (Real.exp_le_exp.mpr h₁) (div_le_div_of_nonneg_left w.d_pos.le
        (by positivity) (by rw [w.x_eq]; linarith)) w.r_pos.le (Real.exp_pos _).le
    _ = _ := by rw [Real.exp_nat_mul,w.d_eq,div_pow]; ring

theorem Reg.large_right :
    Tendsto (fun n => let w := s n
      exp (-(1/w.z) + (exp (w.A.beta + w.z*w.h/4 + 1) - 1) * (w.L + w.R))) atTop (𝓝 0) := by
  have h := (l.u_one.inv₀ one_ne_zero).neg.add
    (((l.beta_zero.add_const 1).rexp.mul l.exp_growth).sub l.r_zero |>.mul
      (l.left_rate.add l.right_rate))
  have b := l.v_inf.atTop_mul_neg (by norm_num) h
  refine (Real.tendsto_exp_atBot.comp b).congr' (Eventually.of_forall fun n => ?_)
  let w := s n
  change exp (w.v*(-w.u⁻¹ + (exp (w.A.beta+1)*(exp (w.u*w.d/4)*w.r)-w.r)*
    (w.L/w.T+w.R/w.T))) = exp (-(1/w.z)+(exp (w.A.beta+w.z*w.h/4+1)-1)*(w.L+w.R))
  rw [w.zh,add_right_comm w.A.beta,Real.exp_add (w.A.beta+1),Paper.z,w.T_eq]
  have := w.v_pos
  have := w.r_pos
  have := w.u_pos
  congr 1
  field_simp

theorem Reg.outside {f : ℕ → ℝ} (hf : Tendsto (fun n => f n / (s n).T) atTop (𝓝 1)) :
    Tendsto (fun n => exp ((exp 1-1)*f n - (s n).m)) atTop (𝓝 0) := by
  have h := l.T_inf.atTop_mul_neg (by linarith [exp_one_lt_three])
    ((hf.const_mul (exp 1-1)).sub_const 2)
  refine (Real.tendsto_exp_atBot.comp h).congr' (Eventually.of_forall fun n => ?_)
  simp only [Function.comp_apply,Paper.m]
  have := (s n).T_pos
  congr 1
  field_simp

end
end Patterns.Trial
