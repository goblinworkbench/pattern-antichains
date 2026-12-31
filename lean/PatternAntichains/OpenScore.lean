import PatternAntichains.RiskLimit

namespace Patterns.Trial
open Finset Matching Moment Sites Agreement
open Real (exp log)
open scoped Classical
noncomputable section

open Filter Topology
open Real (sqrt)

def score (N k : ℕ) := (2*(k:ℝ)-N)/sqrt N

variable {c K a b : ℝ} (w : Paper c K)
def Paper.offset := w.α*decay (w.x^4)/2
def Paper.gradient := sqrt w.α * (decay (w.x^2) - decay (w.x^4)/w.x^2/2)
def Paper.signal (v : ℝ) := w.M * exp (v*w.gradient + w.offset)

theorem Paper.signal_mono (p : 0 ≤ w.gradient) : Monotone w.signal := by
  intro x y h
  exact mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (add_le_add_right (mul_le_mul_of_nonneg_right h p) _)) w.mass_pos.le

theorem Paper.root_eq : sqrt (volume w.C w.V w.D) = sqrt w.α*w.x^2 := by
  rw [w.vol_eq,Real.sqrt_mul w.α_pos.le,show w.x^4 = (w.x^2)^2 by ring,
    Real.sqrt_sq (sq_nonneg _)]

theorem Paper.slope_eq (e : w.shifted) :
    sqrt (volume w.C w.V w.D) * logOdds w.A.p = w.gradient := by
  rw [w.root_eq,w.odds_eq e,w.drift_eq e,gradient,decay,decay]
  have := w.x_pos
  field_simp

theorem Paper.signal_eq (e : w.shifted) {k} (hk : k ≤ volume w.C w.V w.D) :
    w.signal (score (volume w.C w.V w.D) k) =
      w.M * phi w.A.p (volume w.C w.V w.D) k := by
  have p : 0 < sqrt (volume w.C w.V w.D) := by
    rw [w.root_eq]
    exact mul_pos (Real.sqrt_pos.mpr w.α_pos) (pow_pos w.x_pos _)
  rw [signal,phi_eq w.A.pos w.A.lt hk,score,← w.slope_eq e,
    ← mul_assoc,div_mul_cancel₀ _ p.ne',w.drift_eq e,offset,decay]
  congr 3
  rw [w.vol_eq]
  ring

variable {s : ℕ → Paper c K} (l : Reg s a)
include l

theorem Reg.gradient :
    Tendsto (fun n => (s n).gradient) atTop (𝓝 (sqrt a)) := by
  have h := (l.decays (by decide : 4 ≠ 0)).div_atTop
    ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp l.x_inf)
  have t := l.alpha.sqrt.mul ((l.decays (by decide : 2 ≠ 0)).sub (h.div_const 2))
  rw [zero_div,sub_zero,mul_one] at t
  exact t

theorem Reg.offset : Tendsto (fun n => (s n).offset) atTop (𝓝 (a/2)) := by
  have t := (l.alpha.mul (l.decays (by decide : 4 ≠ 0))).div_const 2
  rw [mul_one] at t
  exact t

theorem Reg.signal_limit {t : ℝ} {v : ℕ → ℝ} {u : ℝ}
    (e : ∀ n, (s n).shifted)
    (f : Tendsto (fun n => (s n).fair.M) atTop (𝓝 (exp (a/2-sqrt a*t))))
    (g : Tendsto v atTop (𝓝 u)) :
    Tendsto (fun n => (s n).signal (v n)) atTop (𝓝 (exp (sqrt a*(u-t)))) := by
  have h := (l.mass_shift e f).mul ((g.mul l.gradient).add l.offset).rexp
  rw [← Real.exp_add,← Real.exp_add,show a/2-sqrt a*t + -a + (u*sqrt a+a/2) =
    sqrt a*(u-t) by ring] at h
  exact h

end
end Patterns.Trial
