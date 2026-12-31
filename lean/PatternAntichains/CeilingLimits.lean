import PatternAntichains.LevelCeiling

namespace Patterns.Array
open Finset Marked Encoding
open scoped Classical
noncomputable section

open Filter Topology Trial
open Real (log exp sqrt)
variable {n k m l : ℕ}

theorem bin_decrease (h : m ≤ k) (b : n ≤ 2*m) : bin n k ≤ bin n m := by
  by_cases e : k ≤ n
  · unfold bin
    rw [← Nat.choose_symm e,← Nat.choose_symm (h.trans e)]
    exact bin_increase (by omega : n-k ≤ n-m) (by omega)
  unfold bin
  rw [Nat.choose_eq_zero_of_lt (by omega : n < k),Nat.cast_zero]
  positivity

theorem half_score (l : ℕ) :
    Tendsto (fun n : ℕ => score n ((n-l)/2)) atTop (𝓝 0) := by
  have h := (roots_grow (N := fun i => i) tendsto_id).const_div_atTop (-(l:ℝ)-1)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le h tendsto_const_nhds ?_ ?_
  · intro n
    apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
    have r : (n:ℝ) ≤ 2*(((n-l)/2:ℕ):ℝ)+l+1 := by
      exact_mod_cast (by omega : n ≤ 2*((n-l)/2)+l+1)
    linarith
  intro n
  apply div_nonpos_of_nonpos_of_nonneg _ (Real.sqrt_nonneg _)
  rw [sub_nonpos]
  exact_mod_cast (by omega : 2*((n-l)/2) ≤ n)

theorem central_shift (l : ℕ) :
    Tendsto (fun n => central (n-l)/central n) atTop (𝓝 ((1/2:ℝ)^l)) := by
  have q := word_ratio (N := fun i => i) (K := fun i => (i-l)/2) tendsto_id
    (half_score l) (Nat.zero_le l)
  simpa [central] using q

theorem cut_right {x : ℝ} (p : 0 < x) (l : ℕ) :
    ∀ᶠ n in atTop, n+2*l ≤ 2*cut n x := by
  have t := roots_grow (N := fun i => i) tendsto_id
  filter_upwards [t.eventually (eventually_ge_atTop (-x)),
    t.eventually (eventually_ge_atTop ((2*l+2)/x))] with n h b
  have k := (div_le_iff₀ p).mp b
  have e : (n:ℝ)+2*l ≤ 2*(cut n x:ℝ) := by linarith [(cut_bounds x h).2]
  exact_mod_cast e

def levelCap (l : ℕ) (a : Word l) (x : ℝ) (n : ℕ) :=
  if 0 < x then bin (n-l) (cut n x-a.card) else central (n-l)

theorem cap_limit (a : Word l) (x : ℝ) :
    Tendsto (fun n => levelCap l a x n/central n)
      atTop (𝓝 (pointWeight l (max 0 x))) := by
  by_cases h : 0 < x
  · simp only [levelCap,if_pos h,max_eq_right h.le]
    exact cut_weight a x
  simp only [levelCap,if_neg h,max_eq_left (le_of_not_gt h)]
  simpa [pointWeight] using central_shift l

theorem cap_uniform (a : Word l) (x : ℝ) :
    ∀ᶠ n in atTop, ∀ k, cut n x ≤ k → bin (n-l) (k-a.card) ≤ levelCap l a x n := by
  by_cases h : 0 < x
  · filter_upwards [cut_right h a.card] with n g k b
    rw [levelCap,if_pos h]
    exact bin_decrease (by omega) (by omega)
  filter_upwards with n k _
  rw [levelCap,if_neg h]
  exact Nat.cast_le.mpr (Nat.choose_le_middle _ _)

end
end Patterns.Array
