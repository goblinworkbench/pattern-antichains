import PatternAntichains.TiltScales

namespace Patterns.Trial
open Finset Matching Moment Sites Agreement
open Real (exp log)
open scoped Classical
noncomputable section

open Filter Topology
variable {c K a b : ℝ} {s : ℕ → Paper c K} (l : Reg s a)
variable (e : ∀ n, (s n).shifted)

def Paper.spill (w : Paper c K) :=
  max 0 (w.A.average 2 - (w.M+w.A.near w.h+w.M^2*exp w.α))

def Paper.payment (w : Paper c K) :=
  w.M + w.A.near w.h + w.M^2*exp w.α + w.spill - 2*w.M*w.fair.A.average 1 +
    w.M^2*inflation w.A.p (volume w.C w.V w.D) + w.A.average 1

theorem Paper.risk_bound (w : Paper c K) {r} (hr : 0 ≤ r) :
    w.M*w.A.meanRisk w.M r ≤ r*w.payment := by
  apply (w.A.transfer w.mass_pos hr).trans
  apply mul_le_mul_of_nonneg_left _ hr
  have k : w.A.average 2 - (w.M+w.A.near w.h+w.M^2*exp w.α) ≤ w.spill := le_max_right _ _
  have f : w.fair.A = w.A.fair := rfl
  rw [Paper.payment,f]
  linarith

include l

theorem Reg.average_limit (f : Tendsto (fun n => (s n).M) atTop (𝓝 b)) :
    Tendsto (fun n => (s n).A.average 1) atTop (𝓝 b) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  filter_upwards [l.estimates f (half_pos he),
    Metric.tendsto_nhds.mp f _ (half_pos he)] with n h k
  rw [Real.dist_eq] at k ⊢
  exact lt_of_le_of_lt (abs_sub_le _ (s n).M _) (by linarith only [k,h.2.2.2.2.1])

theorem Reg.spill_zero (f : Tendsto (fun n => (s n).M) atTop (𝓝 b)) :
    Tendsto (fun n => (s n).spill) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  filter_upwards [l.estimates f (half_pos he)] with n h
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (show 0 ≤ (s n).spill from le_max_left _ _)]
  exact max_lt he (by linarith only [he,h.2.2.2.2.2.2])

include e

theorem Reg.payment_limit (f : Tendsto (fun n => (s n).fair.M) atTop (𝓝 b)) :
    Tendsto (fun n => (s n).payment) atTop (𝓝 (2*(b*exp (-a)))) := by
  have g := l.mass_shift e f
  have h := (((((g.add (l.near_zero g)).add ((g.pow 2).mul l.alpha.rexp)).add
    (l.spill_zero g)).sub ((g.const_mul 2).mul (l.fair.average_limit f))).add
    ((g.pow 2).mul (l.inflation e))).add (l.average_limit g)
  have t : b*exp (-a)*exp a = b := by rw [mul_assoc,← Real.exp_add,neg_add_cancel,
    Real.exp_zero,mul_one]
  convert h using 2
  have u := congrArg (fun x => b*exp (-a)*x) t
  dsimp at u
  linarith only [u]

theorem Reg.risk_small {r R : ℝ} (hr : 0 ≤ r) (hR : 2*r < R) (hb : 0 < b)
    (f : Tendsto (fun n => (s n).fair.M) atTop (𝓝 b)) :
    ∀ᶠ n in atTop, (s n).A.meanRisk (s n).M r < R := by
  have h := (l.payment_limit e f).const_mul r
  have k := (l.mass_shift e f).mul_const R
  have d : r*(2*(b*exp (-a))) < b*exp (-a)*R := by
    rw [← mul_assoc,mul_comm r,mul_comm _ R]
    exact mul_lt_mul_of_pos_right hR (mul_pos hb (Real.exp_pos _))
  filter_upwards [h.eventually_lt k d] with n hn
  exact lt_of_mul_lt_mul_left ((s n).risk_bound hr |>.trans_lt hn) (s n).mass_pos.le

end
end Patterns.Trial
