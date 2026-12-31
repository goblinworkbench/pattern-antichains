import PatternAntichains.CenterLimit

/-! Uniform vanishing of the Poisson, deletion and paired-line errors. -/
namespace Patterns.Trial
open Filter Topology Sites
open Real (exp)
noncomputable section

variable {c K a : ℝ} (w : Paper c K)

/-- Keep the exponent of p exact even for degree one. -/
theorem Paper.move_power (j : ℕ) :
    w.A.p^(j*(Fintype.card w.C-1)+1) = w.A.rPlus^j*w.A.p := by
  rw [pow_succ,mul_comm j,pow_mul,Model.rPlus]

variable {s : ℕ → Paper c K} (l : Reg s a)
include l

theorem Reg.move_zero (j : ℕ) :
    Tendsto (fun n => (s n).A.moveError j) atTop (𝓝 0) := by
  have m := (l.plus_scaled.pow 2).mul l.p_half
  have b := (l.plus_scaled.pow 3).mul l.p_half
  have q := (m.pow 2).div_atTop ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp l.x_inf)
  have e := (m.pow 2).div_atTop ((tendsto_pow_atTop (by decide : 4 ≠ 0)).comp l.x_inf)
  have t := (l.alpha.const_mul (j:ℝ)).mul
    ((((l.r_zero.const_mul 2).const_mul (j:ℝ)).mul (b.add q)).add e)
  rw [mul_zero,mul_zero,zero_mul,add_zero,mul_zero] at t
  refine t.congr' (Eventually.of_forall fun n => ?_)
  simp only [Model.moveError,poissonError,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,
    Function.comp_apply,Paper.move_power]
  let u := s n
  change (j:ℝ)*(u.h*u.d/u.x^2) *
    (j*(2*(u.d/u.x))*(((u.x^2*u.A.rPlus)^3*u.A.p) +
      ((u.x^2*u.A.rPlus)^2*u.A.p)^2/u.x^2) + ((u.x^2*u.A.rPlus)^2*u.A.p)^2/u.x^4) =
    j*(u.d*u.h*u.x^2) * (j*(2*u.d*u.x)*(u.A.rPlus^3*u.A.p+(u.A.rPlus^2*u.A.p)^2)
      + (u.A.rPlus^2*u.A.p)^2)
  have := u.x_pos
  field_simp

theorem Reg.loss_zero :
    Tendsto (fun n => (s n).A.lossBound (2*(s n).m)) atTop (𝓝 0) := by
  have h := (l.alpha.mul ((l.r_zero.const_mul 4).add (l.x_inf.const_div_atTop 2))).mul
    ((l.plus_scaled.pow 2).mul l.p_half)
  rw [mul_zero,add_zero,mul_zero,zero_mul] at h
  refine h.congr' (Eventually.of_forall fun n => ?_)
  simp only [Model.lossBound,Paper.move_power]
  let u := s n
  change (u.h*u.d/u.x^2)*(4*(u.d/u.x)+2/u.x)*((u.x^2*u.A.rPlus)^2*u.A.p) =
    (u.d*(2*(2*(u.h/u.x)))*u.d*u.x^2 + 2*(u.d*u.h)*u.x)*(u.A.rPlus^2*u.A.p)
  have := u.x_pos
  field_simp
  ring

theorem Reg.line_one : Tendsto (fun n => (s n).A.lineFactor) atTop (𝓝 1) := by
  have y := ((l.p_half.inv₀ (by norm_num)).pow 2).sub_const 1
  have f := ((l.q_scaled.pow 2).mul y).div ((l.q_zero.const_sub 1).pow 2) (by norm_num)
  have t := (((l.alpha.div_atTop l.d_inf).div_atTop l.x_inf).const_mul 2).mul f
  have h := l.prefactor_one.mul t.rexp
  rw [mul_zero,zero_mul,Real.exp_zero,mul_one] at h
  refine h.congr' (Eventually.of_forall fun n => ?_)
  simp only [Model.lineFactor,Nat.cast_mul,Nat.cast_ofNat,Pi.div_apply,correction]
  let u := s n
  change u.A.prefactor*exp (2*(u.h*u.d/u.x^2/u.d/u.x) *
    ((u.x^2*u.A.q)^2*(u.A.p⁻¹^2-1)/(1-u.A.q)^2)) =
    u.A.prefactor*exp (2*u.h*u.x*(u.A.q^2*(u.A.p⁻¹^2-1)/(1-u.A.q)^2))
  have := u.x_pos
  have := u.d_pos
  congr 2
  field_simp

theorem Reg.replacement_zero :
    Tendsto (fun n => (s n).A.replacementBound (s n).m (s n).t) atTop (𝓝 0) := by
  have r := (l.loss_zero.const_mul 2).add (l.move_zero 2)
  have v := ((l.line_one.sub_const 1).abs.add (l.line_one.mul r)).pow 2
  have h := (v.const_mul 2).add (l.deviation_zero.const_mul 8)
  simp only [mul_zero,add_zero,sub_self,abs_zero,zero_pow (by decide : 2 ≠ 0)] at h
  exact h

end
end Patterns.Trial
