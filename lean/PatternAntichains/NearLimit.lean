import PatternAntichains.NearTail
import PatternAntichains.AsymptoticErrors

/-! Sum the geometric majorant before passing to the limit. This controls
the whole near sum, including every fixed disagreement size. -/
namespace Patterns.Trial
open Finset Filter Topology Matching Agreement
open Real (exp)
open scoped Classical
noncomputable section

theorem positive_geometric {x : ℝ} (hx : 0 ≤ x) (hu : x < 1) (n : ℕ) :
    ∑ k ∈ Icc 1 n, x^k ≤ x/(1-x) := by
  have h : insert 0 (Icc 1 n) = range (n+1) := by
    ext k
    simp only [mem_insert,mem_Icc,mem_range]
    omega
  have eq := geom_sum_mul x (n+1)
  rw [← h,Finset.sum_insert (by simp),pow_zero] at eq
  rw [le_div_iff₀ (sub_pos.mpr hu)]
  linarith only [eq,pow_nonneg hx (n+1)]

variable {c K a b : ℝ} (w : Paper c K)

theorem Paper.near_nonneg : 0 ≤ w.A.near w.h :=
  sum_nonneg fun g _ => mul_nonneg (prob_nonneg g) (sum_nonneg fun _ _ =>
    sum_nonneg fun _ _ => sum_nonneg fun _ ht =>
      mass_nonneg (fun _ _ => ⟨w.A.pos.le,w.A.lt.le⟩) (mem_filter.mp ht).1)

theorem Paper.near_le (hb : w.nearBase < 1) :
    w.A.near w.h ≤ w.A.M₁ * (w.nearBase/(1-w.nearBase)) := by
  apply w.A.near_reduction.trans
  apply mul_le_mul_of_nonneg_left _ w.A.M₁_pos.le
  have cover : ∀ U ∈ nearSets (w.C × w.V),
      distance U ∈ Icc 1 (Fintype.card (w.C × w.V)) :=
    fun _ m => mem_Icc.mpr (mem_filter.mp m).2
  rw [← sum_fiberwise_of_maps_to cover]
  exact (sum_le_sum w.layer).trans
    (positive_geometric (add_pos w.short_pos w.long_pos).le hb _)

variable {s : ℕ → Paper c K} (l : Reg s a)
include l

theorem Reg.root_zero : Tendsto (fun n => thirdRoot ((s n).α*(s n).r)) atTop (𝓝 0) := by
  have h := l.alpha.mul l.r_zero
  rw [mul_zero] at h
  have p (n) := mul_pos (s n).α_pos (s n).r_pos
  apply tendsto_order.mpr
  constructor
  · exact fun _ hb => Eventually.of_forall fun n => hb.trans (thirdRoot_pos (p n))
  intro b hb
  filter_upwards [h.eventually_lt_const (pow_pos hb 3)] with n hn
  apply lt_of_not_ge
  intro ge
  have j := pow_le_pow_left₀ hb.le ge 3
  rw [thirdRoot_cube (p n).le] at j
  exact hn.not_ge j

theorem Reg.near_base_zero : Tendsto (fun n => (s n).nearBase) atTop (𝓝 0) := by
  have f := l.q_scaled.const_mul (exp 1*2)
  have g := ((l.p_half.inv₀ (by norm_num)).div_const 4).rexp
  have h := ((f.mul g).mul l.root_zero).add (f.mul l.exp_growth)
  simp only [mul_zero,add_zero] at h
  exact h

theorem Reg.near_zero (mass : Tendsto (fun n => (s n).M) atTop (𝓝 b)) :
    Tendsto (fun n => (s n).A.near (s n).h) atTop (𝓝 0) := by
  have h := (l.mass_limit mass).mul
    (l.near_base_zero.div (l.near_base_zero.const_sub 1) (by norm_num))
  rw [zero_div,mul_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    (Eventually.of_forall fun n => (s n).near_nonneg) ?_
  filter_upwards [l.near_base_zero.eventually_lt_const zero_lt_one] with n hn
  exact (s n).near_le hn

end
end Patterns.Trial
