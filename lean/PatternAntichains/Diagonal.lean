import PatternAntichains.OptimalRequests

namespace Patterns.Array
open Finset Marked Encoding
open scoped Classical
noncomputable section

open Filter Topology Trial
open Real (log exp sqrt)
variable {n k m l : ℕ}

def accuracy (m : ℕ) := 1/((m:ℝ)+1)
def feasible (u : ℝ) (n s : ℕ) := ∃ σ π, CloseTo n u (accuracy s) s σ π
def stage (u : ℝ) (n : ℕ) := Nat.findGreatest (feasible u n) n

variable {u : ℝ}

theorem stages_grow (a : 0 < u) (b : u ≤ 1) : Tendsto (stage u) atTop atTop := by
  apply tendsto_atTop.2
  intro k
  filter_upwards [eventually_ge_atTop k,approach a b
    (by unfold accuracy; positivity : 0 < accuracy k) k] with n h j
  by_contra! d
  exact Nat.findGreatest_is_greatest (P := feasible u n) d h j

theorem accuracy_limit (a : 0 < u) (b : u ≤ 1) :
    Tendsto (fun n => accuracy (stage u n)) atTop (𝓝 0) := by
  have t : Tendsto (fun n => (stage u n:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (stages_grow a b)
  exact (tendsto_atTop_add_const_right _ (1:ℝ) t).const_div_atTop 1

theorem diagonal (u : ℝ) :
    ∃ σ π : ℕ → Pattern, (∀ n, (π n).len = n ∧ σ n ≤ π n) ∧
      ∀ n, stage u n ≠ 0 → CloseTo n u (accuracy (stage u n)) (stage u n) (σ n) (π n) := by
  have e (n : ℕ) : ∃ σ π : Pattern, (π.len = n ∧ σ ≤ π) ∧
      (stage u n ≠ 0 → CloseTo n u (accuracy (stage u n)) (stage u n) σ π) := by
    by_cases h : stage u n = 0
    · exact ⟨increasing n,increasing n,⟨rfl,le_rfl⟩,fun k => (k h).elim⟩
    obtain ⟨σ,π,b⟩ := (show feasible u n (stage u n) from Nat.findGreatest_of_ne_zero rfl h)
    exact ⟨σ,π,⟨b.1,b.2.1⟩,fun _ => b⟩
  choose σ π h g using e
  exact ⟨σ,π,h,g⟩

structure Witness (u : ℝ) where
  σ : ℕ → Pattern
  π : ℕ → Pattern
  interval : ∀ n, (π n).len = n ∧ σ n ≤ π n
  good : ∀ n, stage u n ≠ 0 → CloseTo n u (accuracy (stage u n)) (stage u n) (σ n) (π n)

variable (W : Witness u) (a : 0 < u) (b : u ≤ 1)

include a b in
theorem Witness.lower (m : ℕ) :
    ∀ᶠ n in atTop, restrictedValue u m - accuracy (stage u n) <
      (widthAtMost (W.σ n) (W.π n) (m+1):ℝ)/central n := by
  filter_upwards [(stages_grow a b).eventually (eventually_gt_atTop m)] with n h
  exact (W.good n (by omega)).2.2.2 m h.le

include a b in
theorem Witness.fraction_limit :
    Tendsto (fun n => fraction (W.σ n) (W.π n)) atTop (𝓝 u) := by
  have e := accuracy_limit a b
  have s := (tendsto_const_nhds (x := u)).sub e
  have t := (tendsto_const_nhds (x := u)).add e
  rw [sub_zero] at s
  rw [add_zero] at t
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' s t
  · filter_upwards [W.lower a b 0] with n h
    rw [zero_value,zero_add,oneWidth_eq] at h
    rw [fraction,(W.interval n).1]
    exact h.le
  filter_upwards [(stages_grow a b).eventually (eventually_gt_atTop 0)] with n h
  exact (W.good n h.ne').2.2.1.le


include a b in
theorem Witness.restricted (m : ℕ) :
    Tendsto (fun n => (widthAtMost (W.σ n) (W.π n) (m+1):ℝ)/central n)
      atTop (𝓝 (restrictedValue u m)) := by
  have f := W.fraction_limit a b
  by_cases e : m = 0
  · subst m
    rw [zero_value]
    apply f.congr'
    filter_upwards with n
    rw [zero_add,oneWidth_eq,fraction,(W.interval n).1]
  have r : Tendsto (fun n => fraction (W.σ n) (W.π n) ^ (1/(m:ℝ))) atTop (𝓝 (u^(1/(m:ℝ)))) := by
    rw [Real.rpow_def_of_pos a]
    apply ((f.log a.ne').mul_const _).rexp.congr'
    filter_upwards with n
    rw [Real.rpow_def_of_pos (fraction_pos (W.interval n).2)]
  have h := (f.mul (((r.const_sub 1).const_mul (m:ℝ)).const_add 1)).add error_limit
  rw [add_zero] at h
  have d := (accuracy_limit a b).const_sub (restrictedValue u m)
  rw [sub_zero] at d
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' d h ((W.lower a b m).mono fun _ g => g.le)
  filter_upwards with n
  have t := restricted_bound (W.interval n).2 (show 2 ≤ m+1 by omega)
  rw [(W.interval n).1,Nat.cast_add,Nat.cast_one,add_sub_cancel_right] at t
  exact t

end
end Patterns.Array
