import PatternAntichains.ScoreLimits

namespace Patterns.Array
open Finset Marked Encoding
open scoped Classical
noncomputable section

open Filter Topology Trial
open Real (log exp sqrt)
variable {n k m l : ℕ}

variable {ι : Type*} {u : Filter ι} {N K : ι → ℕ} {v : ℝ}

theorem log_profile (h : Tendsto N u atTop)
    (s : Tendsto (fun i => (K i:ℝ)/sqrt (N i)) u (𝓝 v)) :
    Tendsto (fun i => log (bin (N i) (N i/2+K i))-log (central (N i))) u (𝓝 (-(v^2)/(1/2))) := by
  have z := root_vanish h s
  have lo := (root_square s).neg.div ((half_ratio h).sub z) (by norm_num)
  have hi := ((root_square s).sub z).neg.div ((half_ratio h).add z) (by norm_num)
  rw [sub_zero] at lo
  rw [sub_zero,add_zero] at hi
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' lo hi ?_ ?_
  · filter_upwards [small_offset h s] with i e
    have b : (N i:ℝ) ≠ 0 := by exact_mod_cast (by omega : N i ≠ 0)
    rw [Pi.div_apply,← sub_div,← neg_div,div_div_div_cancel_right₀ b]
    exact (log_bin_bounds e le_rfl).1
  filter_upwards [small_offset h s] with i e
  have b : (N i:ℝ) ≠ 0 := by exact_mod_cast (by omega : N i ≠ 0)
  rw [Pi.div_apply,← add_div,← sub_div,← neg_div,div_div_div_cancel_right₀ b]
  exact (log_bin_bounds e le_rfl).2

/-- Local Gaussian profile relative to the central level, with either parity. -/
theorem normal_ratio (h : Tendsto N u atTop) (b : ∀ᶠ i in u, K i ≤ N i)
    (s : Tendsto (fun i => score (N i) (K i)) u (𝓝 v)) :
    Tendsto (fun i => bin (N i) (K i)/central (N i)) u (𝓝 (exp (-(v^2)/2))) := by
  have t := (log_profile (K := fun i => radius (N i) (K i)) h (radius_ratio h b s)).rexp
  rw [div_pow,sq_abs,show -(v^2/2^2)/(1/2) = -(v^2)/2 by ring] at t
  apply t.congr'
  filter_upwards [b] with i e
  rw [← bin_radius e,Real.exp_sub,Real.exp_log (bin_pos e),Real.exp_log (central_pos _)]

theorem fraction_from_score (h : Tendsto N u atTop)
    (s : Tendsto (fun i => score (N i) (K i)) u (𝓝 v)) :
    Tendsto (fun i => (K i:ℝ)/N i) u (𝓝 (1/2)) := by
  have t := ((s.div_atTop (roots_grow h)).add_const 1).div_const 2
  rw [zero_add] at t
  apply t.congr'
  filter_upwards [h.eventually (eventually_gt_atTop 0)] with i e
  have b : (N i:ℝ) ≠ 0 := by positivity
  rw [score,div_div,← sq,Real.sq_sqrt (by positivity)]
  field_simp
  ring

theorem interior (h : Tendsto N u atTop)
    (s : Tendsto (fun i => score (N i) (K i)) u (𝓝 v)) (l : ℕ) :
    ∀ᶠ i in u, l ≤ K i ∧ K i+l ≤ N i := by
  have t : Tendsto (fun i => (N i:ℝ)) u atTop := tendsto_natCast_atTop_atTop.comp h
  have a := fraction_from_score h s
  have b := t.const_div_atTop (l:ℝ)
  filter_upwards [b.eventually_lt a (by norm_num),
    (a.add b).eventually_lt_const (by norm_num : (1:ℝ)/2+0<1),
    t.eventually (eventually_gt_atTop 0)] with i d e f
  rw [div_lt_div_iff_of_pos_right f] at d
  rw [← add_div,div_lt_one f] at e
  exact ⟨by exact_mod_cast d.le,by exact_mod_cast e.le⟩

end
end Patterns.Array
