import PatternAntichains.Diagonal

namespace Patterns.Array
open Finset Marked Encoding
open scoped Classical
noncomputable section

open Filter Topology Trial
open Real (log exp sqrt)
variable {n k m l : ℕ}

variable {u : ℝ}

theorem powered_limit (h : 0 < u) :
    Tendsto (fun m : ℕ => u^(1/(m:ℝ))) atTop (𝓝 1) := by
  have t := ((tendsto_natCast_atTop_atTop (R := ℝ)).const_div_atTop 1).const_mul (log u)
  rw [mul_zero] at t
  simpa only [Real.rpow_def_of_pos h,Real.exp_zero] using t.rexp

theorem slope_bounds (h : 0 < u) (p : 0 < m) :
    let q := u^(1/(m:ℝ))
    q * (-log u) ≤ m*(1-q) ∧ m*(1-q) ≤ -log u := by
  let q := u^(1/(m:ℝ))
  have r : 0 < q := Real.rpow_pos_of_pos h _
  have t : (m:ℝ)*log q = log u := by
    rw [Real.log_rpow h]
    field_simp
  have a := Real.log_le_sub_one_of_pos r
  have b := Real.log_le_sub_one_of_pos (inv_pos.mpr r)
  rw [Real.log_inv] at b
  have c := mul_le_mul_of_nonneg_left b r.le
  rw [mul_sub,mul_inv_cancel₀ r.ne',mul_one] at c
  change q*(-log u) ≤ m*(1-q) ∧ m*(1-q) ≤ -log u
  have j : 0 ≤ (m:ℝ) := by positivity
  constructor
  · linarith [mul_le_mul_of_nonneg_left c j,congrArg (q * ·) t]
  linarith [mul_le_mul_of_nonneg_left a j]

theorem restricted_to_full (h : 0 < u) :
    Tendsto (restrictedValue u) atTop (𝓝 (fullValue u)) := by
  have t := (powered_limit h).mul_const (-log u)
  rw [one_mul] at t
  have b : Tendsto (fun m : ℕ => (m:ℝ)*(1-u^(1/(m:ℝ)))) atTop (𝓝 (-log u)) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' t tendsto_const_nhds
      ((eventually_gt_atTop 0).mono (fun _ p => (slope_bounds h p).1))
      ((eventually_gt_atTop 0).mono (fun _ p => (slope_bounds h p).2))
  rw [fullValue,one_div,Real.log_inv]
  exact (b.const_add 1).const_mul u

theorem restricted_le_width (σ π : Pattern) (r : ℕ) :
    widthAtMost σ π r ≤ width σ π := by
  apply Finset.sup_le
  intro A h
  obtain ⟨a,b,_⟩ := mem_filter.mp h
  exact le_sup (f := card) (mem_filter.mpr ⟨a,b⟩)

theorem Witness.full (W : Witness u) (a : 0 < u) (b : u ≤ 1) :
    Tendsto (fun n => (width (W.σ n) (W.π n):ℝ)/central n) atTop (𝓝 (fullValue u)) := by
  have f := W.fraction_limit a b
  have v := ((tendsto_const_nhds (x := (1:ℝ))).div f a.ne').log (by positivity)
  have t := (f.mul (v.const_add 1)).add error_limit
  rw [add_zero] at t
  apply tendsto_order.mpr
  constructor
  · intro c hc
    obtain ⟨m,hm⟩ := ((restricted_to_full a).eventually_const_lt hc).exists
    filter_upwards [(W.restricted a b m).eventually_const_lt hm] with n e
    exact e.trans_le (div_le_div_of_nonneg_right (Nat.cast_le.mpr
      (restricted_le_width _ _ _)) (central_pos _).le)
  intro c hc
  filter_upwards [t.eventually_lt_const hc] with n e
  have g := width_bound (W.interval n).2
  rw [(W.interval n).1] at g
  exact g.trans_lt e

/-- One sequence, at every length, for all the asserted constants. -/
theorem attainment (a : 0 < u) (b : u < 1) :
    ∃ σ π : ℕ → Pattern, (∀ n, (π n).len = n ∧ σ n ≤ π n) ∧
      Tendsto (fun n => (largest (σ n) (π n):ℝ)/central n) atTop (𝓝 u) ∧
      (∀ r : ℕ, 2 ≤ r → Tendsto (fun n => (widthAtMost (σ n) (π n) r:ℝ)/central n)
        atTop (𝓝 (u*(1+((r:ℝ)-1)*(1-u^(1/((r:ℝ)-1))))))) ∧
      Tendsto (fun n => (width (σ n) (π n):ℝ)/central n)
        atTop (𝓝 (u*(1+log (1/u)))) := by
  obtain ⟨σ,π,h,g⟩ := diagonal u
  let W : Witness u := ⟨σ,π,h,g⟩
  refine ⟨W.σ,W.π,W.interval,?_,?_,W.full a b.le⟩
  · apply (W.fraction_limit a b.le).congr'
    filter_upwards with n
    rw [fraction,(W.interval n).1]
  intro r hr
  have e := W.restricted a b.le (r-1)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ r),restrictedValue,Nat.cast_sub (by omega : 1 ≤ r),
    Nat.cast_one] at e
  exact e

end
end Patterns.Array
