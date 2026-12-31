import PatternAntichains.PoolTilt

namespace Patterns.Trial
open Finset Matching Moment Sites Agreement
open Real (exp log)
open scoped Classical
noncomputable section

open Filter Topology

def decay (x : ℝ) := x * (-log (1-1/x))

theorem decay_one {f : ℕ → ℝ} (g : Tendsto f atTop atTop) (h : ∀ n, 1 < f n) :
    Tendsto (fun n => decay (f n)) atTop (𝓝 1) := by
  have j := tendsto_const_nhds (x := (1:ℝ)) (f := atTop (α := ℕ))
  have y := j.div_atTop g
  have z := j.div (j.sub y) (by norm_num)
  rw [sub_zero,div_one] at z
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le j z ?_ ?_
  · intro n
    have p := h n
    have a : 0 < f n := by linarith
    have u := Real.log_le_sub_one_of_pos (sub_pos.mpr ((div_lt_one a).mpr p))
    unfold decay
    calc
      (1:ℝ) = f n * (1/f n) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) a.le
  intro n
  have p := h n
  have a : 0 < f n := by linarith
  have j' : 0 < 1-1/f n := sub_pos.mpr ((div_lt_one a).mpr p)
  have u := Real.log_le_sub_one_of_pos (inv_pos.mpr j')
  rw [Real.log_inv] at u
  refine (mul_le_mul_of_nonneg_left u a.le).trans_eq ?_
  change _ = (1:ℝ) / (1 - 1/f n)
  have := sub_pos.mpr p
  field_simp
  ring

variable {c K a b : ℝ} (w : Paper c K)

theorem Paper.step_eq : (w.steps:ℝ) = w.α*w.x^2 := by
  simp only [steps,Nat.cast_mul,Paper.α,d,h]
  have := w.x_pos
  field_simp

theorem Paper.vol_eq : (volume w.C w.V w.D : ℝ) = w.α*w.x^4 := by
  change ((w.steps*w.D^2:ℕ):ℝ) = _
  rw [Nat.cast_mul,w.step_eq,Nat.cast_pow]
  change w.α*w.x^2*w.x^2 = _
  ring

theorem Paper.factors (e : w.shifted) : 4*w.A.p*(1-w.A.p) = 1-1/w.x^4 := by
  calc
    _ = (2*w.A.p)*(2-2*w.A.p) := by ring
    _ = _ := by rw [e]; ring

theorem Paper.drift_eq (e : w.shifted) :
    drift w.A.p = -log (1-1/w.x^4)/2 := by
  have p := w.A.pos
  have h := sub_pos.mpr w.A.lt
  rw [drift,← Real.log_mul (by positivity) (by positivity),← w.factors e,
    show 1/2/w.A.p*(1/2/(1-w.A.p)) = (4*w.A.p*(1-w.A.p))⁻¹ by field_simp; norm_num,
    Real.log_inv]

theorem Paper.odds_eq (e : w.shifted) :
    logOdds w.A.p = -log (1-1/w.x^2) - drift w.A.p := by
  have p := w.A.pos
  rw [← e,logOdds,drift,show 1/2/w.A.p = (2*w.A.p)⁻¹ by field_simp,Real.log_inv]
  ring

theorem Paper.inflation_eq (e : w.shifted) :
    inflation w.A.p (volume w.C w.V w.D) = exp (w.α*decay (w.x^4)) := by
  have p := w.A.pos
  have h := sub_pos.mpr w.A.lt
  rw [decay,← mul_assoc,← w.vol_eq,← w.factors e,← Real.log_inv,Real.exp_nat_mul,
    Real.exp_log (by positivity),inflation,one_div]

theorem Paper.shift_eq (e : w.shifted) :
    (2*w.A.p)^w.steps = exp (-(w.α*decay (w.x^2))) := by
  have p := w.A.pos
  rw [decay,← mul_assoc,← w.step_eq,← e,mul_neg,neg_neg,Real.exp_nat_mul,
    Real.exp_log (by positivity)]

variable {s : ℕ → Paper c K} (l : Reg s a)
include l

theorem Reg.fair : Reg (fun n => (s n).fair) a := ⟨l.hc,l.ha,l.grow,l.alpha⟩

theorem Reg.decays {d : ℕ} (h : d ≠ 0) :
    Tendsto (fun n => decay ((s n).x^d)) atTop (𝓝 1) :=
  decay_one ((tendsto_pow_atTop h).comp l.x_inf) (fun n => one_lt_pow₀ (s n).x_gt h)

theorem Reg.extra_zero : Tendsto (fun n => (s n).extra) atTop (𝓝 0) := by
  have h := (l.fair.q_scaled.div_atTop l.fair.x_inf).div
    (l.fair.q_zero.const_sub 1) (by norm_num)
  have z := (l.alpha.const_mul 2).mul h
  rw [zero_div,mul_zero] at z
  refine z.congr' (Eventually.of_forall fun n => ?_)
  have eq : (s n).fair.x = (s n).x := rfl
  change 2*(s n).α * ((s n).fair.x^2 * _ / (s n).fair.x / _) = _
  simp only [eq,Paper.extra]
  have := (s n).x_pos
  field_simp

variable (e : ∀ n, (s n).shifted)
include e

theorem Reg.inflation :
    Tendsto (fun n => Trial.inflation (s n).A.p (volume (s n).C (s n).V (s n).D))
      atTop (𝓝 (exp a)) := by
  have h := (l.alpha.mul (l.decays (by decide : 4 ≠ 0))).rexp
  rw [mul_one] at h
  exact h.congr' (Eventually.of_forall fun n => ((s n).inflation_eq (e n)).symm)

theorem Reg.mass_shift (f : Tendsto (fun n => (s n).fair.M) atTop (𝓝 b)) :
    Tendsto (fun n => (s n).M) atTop (𝓝 (b*exp (-a))) := by
  have u := (l.alpha.mul (l.decays (by decide : 2 ≠ 0))).neg.rexp
  rw [mul_one] at u
  have v : Tendsto (fun n => (s n).fair.M * (2*(s n).A.p)^(s n).steps) atTop
      (𝓝 (b*exp (-a))) := f.mul (u.congr' (Eventually.of_forall fun n =>
        ((s n).shift_eq (e n)).symm))
  have z := v.mul l.extra_zero.rexp
  rw [Real.exp_zero,mul_one] at z
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le v z
    (fun n => ((s n).compare (e n)).1) (fun n => ((s n).compare (e n)).2)

end
end Patterns.Trial
