import PatternAntichains.Parameters

/-! The small bias in p persists through a growing power. Normalize each
quantity before taking limits, including the logarithm in the rough cost. -/
namespace Patterns.Trial
open Filter Topology
open Real (exp log)
noncomputable section

theorem powers_one {f : ℕ → ℝ} {d : ℕ → ℕ} (hf : ∀ n, 0 ≤ f n)
    (h : Tendsto (fun n => (d n : ℝ) * (f n - 1)) atTop (𝓝 0)) :
    Tendsto (fun n => f n ^ d n) atTop (𝓝 1) := by
  have h₁ := h.const_add 1
  have h₂ := h.rexp
  rw [add_zero] at h₁
  rw [Real.exp_zero] at h₂
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le h₁ h₂ ?_ ?_
  · intro n
    simpa only [add_sub_cancel, add_sub_cancel_left, add_sub_assoc] using
      one_add_mul_le_pow (show -2 ≤ f n - 1 by linarith [hf n]) (d n)
  intro n
  dsimp only
  rw [Real.exp_nat_mul]
  exact pow_le_pow_left₀ (hf n) (by linarith [Real.add_one_le_exp (f n - 1)]) _

variable {c K a : ℝ} {s : ℕ → Paper c K} (l : Reg s a)
include l

theorem Reg.p_half : Tendsto (fun n => (s n).A.p) atTop (𝓝 (1/2)) := by
  rw [tendsto_iff_dist_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp l.x_inf).const_div_atTop K)
    (fun _ => dist_nonneg) ?_
  intro n
  simp only [Function.comp_apply]
  rw [Real.dist_eq,le_div_iff₀ (pow_pos (s n).x_pos 2),mul_comm]
  exact (s n).window

theorem Reg.u_one : Tendsto (fun n => (s n).u) atTop (𝓝 1) := by
  have h := (l.p_half.inv₀ (by norm_num)).sub_const 1
  norm_num at h
  exact h

theorem Reg.bias : Tendsto (fun n => (2*(s n).A.p)^Fintype.card (s n).C) atTop (𝓝 1) := by
  apply powers_one (fun n => mul_nonneg (by norm_num) (s n).A.pos.le)
  rw [tendsto_zero_iff_abs_tendsto_zero]
  have z := (l.r_zero.div_atTop l.x_inf).mul_const (2*K)
  rw [zero_mul] at z
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    z (fun _ => abs_nonneg _) ?_
  intro n
  let w := s n
  have := w.x_pos
  change |w.d * (2*w.A.p-1)| ≤ w.r / w.x * (2*K)
  rw [abs_mul,abs_of_pos w.d_pos,show 2*w.A.p-1 = 2*(w.A.p-1/2) by ring,
    abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  have b : |w.A.p-1/2| ≤ K / w.x^2 := (le_div_iff₀ (by positivity)).mpr
    (by rw [mul_comm]; exact w.window)
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left b
    (by norm_num : (0:ℝ) ≤ 2)) w.d_pos.le).trans_eq ?_
  unfold Paper.r
  ring

theorem Reg.q_scaled : Tendsto (fun n => (s n).x^2 * (s n).A.q) atTop (𝓝 1) := by
  have b := ((l.x_inf.const_div_atTop (1:ℝ)).const_sub 1).pow 2
  have h := l.bias.div b (by norm_num)
  rw [sub_zero,one_pow,div_one] at h
  refine h.congr' (Eventually.of_forall fun n => ?_)
  let w := s n
  change (2*w.A.p)^Fintype.card w.C / (1 - 1/w.x)^2 = w.x^2 * w.A.q
  rw [mul_pow, show (2:ℝ)^Fintype.card w.C = (w.x-1)^2 by
    rw [w.degree, mul_comm 2 w.k, pow_mul, w.x_eq, add_sub_cancel_right]]
  change _ = w.x^2 * w.A.p^Fintype.card w.C
  have := w.x_pos
  have := sub_pos.mpr w.x_gt
  rw [show 1 - 1/w.x = (w.x-1)/w.x by field_simp]
  field_simp

theorem Reg.q_zero : Tendsto (fun n => (s n).A.q) atTop (𝓝 0) := by
  have h := l.q_scaled.div_atTop ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp l.x_inf)
  exact h.congr' (Eventually.of_forall fun n => mul_div_cancel_left₀ _ (pow_pos (s n).x_pos 2).ne')

theorem Reg.log_scaled :
    Tendsto (fun n => (s n).x^2 * (-log (1-(s n).A.q))) atTop (𝓝 1) := by
  have b := l.q_scaled.div (l.q_zero.const_sub 1) (by norm_num)
  rw [sub_zero,div_one] at b
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le l.q_scaled b ?_ ?_
  · intro n
    have h := Real.log_le_sub_one_of_pos (sub_pos.mpr (s n).A.q_lt)
    exact mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg ((s n).x))
  intro n
  have h := sub_pos.mpr (s n).A.q_lt
  have t := Real.log_le_sub_one_of_pos (inv_pos.mpr h)
  rw [Real.log_inv] at t
  simp only [Pi.div_apply]
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (t.trans_eq (by field_simp; ring)) (sq_nonneg _)


theorem Reg.tilt_one : Tendsto (fun n => (s n).A.tilt) atTop (𝓝 1) := by
  apply powers_one (fun n => (sub_pos.mpr (s n).A.q_lt).le)
  have b := (l.q_scaled.div_atTop l.x_inf).neg
  rw [neg_zero] at b
  refine b.congr' (Eventually.of_forall fun n => ?_)
  let w := s n
  change -(w.x^2 * w.A.q / w.x) = w.x * (1-w.A.q-1)
  have := w.x_pos
  field_simp
  ring

theorem Reg.betaT : Tendsto (fun n => (s n).A.beta * (s n).T) atTop (𝓝 a) := by
  have b := l.alpha.mul l.log_scaled
  rw [mul_one] at b
  refine b.congr' (Eventually.of_forall fun n => ?_)
  let w := s n
  change w.h*w.d/w.x^2 * (w.x^2 * (-log (1-w.A.q))) =
    w.x*w.d*(-log (1-w.A.q)) * (w.h/w.x)
  have := w.x_pos
  field_simp

theorem Reg.beta_zero : Tendsto (fun n => (s n).A.beta) atTop (𝓝 0) :=
  (l.betaT.div_atTop l.T_inf).congr' (Eventually.of_forall fun n =>
    mul_div_cancel_right₀ _ (s n).T_pos.ne')

theorem Reg.prefactor_one : Tendsto (fun n => (s n).A.prefactor) atTop (𝓝 1) := by
  have b := ((l.alpha.mul l.q_scaled).div_atTop l.d_inf).const_mul (-4)
  rw [mul_zero] at b
  have e : Tendsto (fun n => (1 - (s n).A.q)^(4 * Fintype.card ((s n).C × (s n).V)))
      atTop (𝓝 1) := by
    apply powers_one (fun n => (sub_pos.mpr (s n).A.q_lt).le)
    refine b.congr' (Eventually.of_forall fun n => ?_)
    simp only [Nat.cast_mul,Nat.cast_ofNat]
    let w := s n
    change -4 * (w.h*w.d/w.x^2 * (w.x^2 * w.A.q) / w.d) = (4*w.h)*(1-w.A.q-1)
    have := w.x_pos
    have := w.d_pos
    field_simp
    ring
  simpa only [inv_one] using e.inv₀ (by norm_num)

end
end Patterns.Trial
