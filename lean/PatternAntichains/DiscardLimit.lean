import PatternAntichains.ExpTail

/-! Limits of all three terms in the finite exceptional-set estimate.
Both the exponential tilt of the graph and the hub cap are retained. -/
namespace Patterns.Trial
open Finset Filter Topology Far Agreement
open Real (exp)
noncomputable section

variable {c K a : ℝ} {s : ℕ → Paper c K} (l : Reg s a)
include l

theorem Reg.three_zero :
    Tendsto (fun n => threeBound (s n).C (s n).V (s n).δ) atTop (𝓝 0) := by
  have z := ((l.alpha.const_mul 2).mul (l.dx 2)).mul
    (((tendsto_const_nhds (x := 2+c⁻¹)).div l.tilt_one one_ne_zero).pow 3)
  rw [mul_zero,zero_mul] at z
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds z ?_ ?_
  · intro n
    have := ((s n).caps l.hc).1
    dsimp only [threeBound]
    positivity
  intro n
  let w := s n
  have h : ((Fintype.card w.C).choose 3 : ℝ) ≤ w.d^3 := by
    unfold Paper.d
    exact_mod_cast Nat.choose_le_pow (Fintype.card w.C) 3
  change 2*w.h*((Fintype.card w.C).choose 3*w.δ^3) ≤
    2*w.α*(w.d^2/w.x)*((2+c⁻¹)/w.A.tilt)^3
  have := w.h_pos
  have := (w.caps l.hc).1
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h (pow_nonneg this 3))
    (by positivity : 0 ≤ 2*w.h)).trans_eq ?_
  unfold Paper.α Paper.δ
  ring

theorem Reg.rough_limit :
    Tendsto (fun n => let w := s n
      bound w.A.beta w.z (rate univ w.A.P.collision) (rate univ w.A.Q.collision))
    atTop (𝓝 (exp (2*exp 3*a + 2*exp 3*a + 2*exp 3^2*a))) := by
  have f := (l.betaT.mul l.left_rate).const_mul (2*exp 3)
  have g := (l.betaT.mul l.right_rate).const_mul (2*exp 3)
  have h := ((f.add g).add (l.sharp_main.const_mul (2*exp 3^2))).rexp
  rw [mul_one] at h
  refine h.congr' (Eventually.of_forall fun n => ?_)
  let w := s n
  change exp (2*exp 3*(w.A.beta*w.T*(w.L/w.T)) + 2*exp 3*(w.A.beta*w.T*(w.R/w.T)) +
    2*exp 3^2*(w.z*w.L*w.R)) = bound w.A.beta w.z (exp 3*w.L) (exp 3*w.R)
  unfold bound slope
  have := w.T_pos
  congr 1
  field_simp
  ring

theorem Reg.moderate_limit {b : ℕ → ℝ} {B : ℝ}
    (hb : Tendsto (fun n => b n * (s n).T) atTop (𝓝 B)) :
    Tendsto (fun n => moderateBound (b n) (s n).A.p⁻¹ (s n).v (s n).m)
      atTop (𝓝 (exp (8*B + 12*a))) := by
  have y := ((l.p_half.inv₀ (by norm_num)).pow 2).sub_const 1
  have h := ((hb.const_mul 8).add ((y.const_mul 4).mul l.alpha)).rexp
  rw [show 4*((1/2:ℝ)⁻¹^2-1) = 12 by norm_num] at h
  refine h.congr' (Eventually.of_forall fun n => ?_)
  let w := s n
  change exp (8*(b n*w.T)+4*(w.A.p⁻¹^2-1)*w.α) =
    moderateBound (b n) w.A.p⁻¹ w.v w.m
  rw [moderateBound,Paper.m,Paper.α_eq,w.T_eq]
  have := w.v_pos
  congr 1
  field_simp
  ring

theorem Reg.discard_zero :
    Tendsto (fun n => let w := s n
      discardBound w.A.P.collision w.A.Q.collision w.A.beta w.A.p⁻¹ w.h w.m w.δ)
      atTop (𝓝 0) := by
  have mid := (((l.outside l.right_rate).add (l.outside l.left_rate)).mul l.rough_limit).sqrt
  have last := (l.three_zero.mul (l.moderate_limit l.betaT)).sqrt
  have h := (l.large_right.add mid).add last
  simp only [add_zero,zero_mul,Real.sqrt_zero] at h
  exact h

end
end Patterns.Trial
