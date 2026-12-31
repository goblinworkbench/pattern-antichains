import PatternAntichains.LogProfile

namespace Patterns.Array
open Finset Marked Encoding
open scoped Classical
noncomputable section

open Filter Topology Trial
open Real (log exp sqrt)
variable {n k m l : ℕ}

variable {ι : Type*} {u : Filter ι} {N K : ι → ℕ} {v : ℝ}

theorem roots_grow (h : Tendsto N u atTop) :
    Tendsto (fun i => sqrt (N i)) u atTop := by
  have t : Tendsto (fun i => (N i:ℝ)) u atTop := tendsto_natCast_atTop_atTop.comp h
  exact tendsto_atTop.2 fun b => (t.eventually (eventually_ge_atTop (b^2))).mono
    (fun _ x => Real.le_sqrt_of_sq_le x)

theorem half_ratio (h : Tendsto N u atTop) :
    Tendsto (fun i => ((N i/2:ℕ):ℝ)/N i) u (𝓝 (1/2)) := by
  have t : Tendsto (fun i => (N i:ℝ)) u atTop := tendsto_natCast_atTop_atTop.comp h
  have lo := (tendsto_const_nhds (x := (1/2:ℝ))).sub (t.const_div_atTop (1/2))
  rw [sub_zero] at lo
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' lo tendsto_const_nhds ?_ ?_
  · filter_upwards [t.eventually (eventually_gt_atTop 0)] with i e
    field_simp
    have : (N i:ℝ) ≤ 2*((N i/2:ℕ):ℝ)+1 := by exact_mod_cast (by omega : N i ≤ 2*(N i/2)+1)
    linarith
  filter_upwards [t.eventually (eventually_gt_atTop 0)] with i e
  field_simp
  have : 2*((N i/2:ℕ):ℝ) ≤ N i := by exact_mod_cast (by omega : 2*(N i/2) ≤ N i)
  linarith

theorem radius_ratio (h : Tendsto N u atTop) (b : ∀ᶠ i in u, K i ≤ N i)
    (s : Tendsto (fun i => score (N i) (K i)) u (𝓝 v)) :
    Tendsto (fun i => (radius (N i) (K i):ℝ)/sqrt (N i)) u (𝓝 (|v|/2)) := by
  have lo := s.abs.div_const 2
  have hi := lo.add ((roots_grow h).const_div_atTop (1/2))
  rw [add_zero] at hi
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' lo hi ?_ ?_
  · filter_upwards [b,(roots_grow h).eventually (eventually_gt_atTop 0)] with i a e
    dsimp [score]
    rw [abs_div,abs_of_pos e]
    field_simp
    linarith [(radius_abs a).1]
  filter_upwards [b,(roots_grow h).eventually (eventually_gt_atTop 0)] with i a e
  dsimp [score]
  rw [abs_div,abs_of_pos e]
  field_simp
  linarith [(radius_abs a).2]

theorem root_vanish (h : Tendsto N u atTop)
    (s : Tendsto (fun i => (K i:ℝ)/sqrt (N i)) u (𝓝 v)) :
    Tendsto (fun i => (K i:ℝ)/N i) u (𝓝 0) := by
  apply (s.div_atTop (roots_grow h)).congr'
  filter_upwards with i
  rw [div_div,← sq,Real.sq_sqrt (by positivity)]


theorem root_square (s : Tendsto (fun i => (K i:ℝ)/sqrt (N i)) u (𝓝 v)) :
    Tendsto (fun i => (K i:ℝ)^2/N i) u (𝓝 (v^2)) := by
  apply (s.pow 2).congr'
  filter_upwards with i
  rw [div_pow,Real.sq_sqrt (by positivity)]

theorem small_offset (h : Tendsto N u atTop)
    (s : Tendsto (fun i => (K i:ℝ)/sqrt (N i)) u (𝓝 v)) :
    ∀ᶠ i in u, K i < N i/2 := by
  filter_upwards [(root_vanish h s).eventually_lt (half_ratio h) (by norm_num)]
    with i a
  by_contra! u
  exact a.not_ge (div_le_div_of_nonneg_right (Nat.cast_le.mpr u) (by positivity))

end
end Patterns.Array
