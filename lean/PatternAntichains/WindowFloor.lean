import PatternAntichains.WordRatio
import PatternAntichains.Limits

namespace Patterns.Array
open Finset Marked Encoding
open scoped Classical
noncomputable section

open Filter Topology Trial
open Real (log exp sqrt)
variable {n k m l : ℕ}

theorem central_lower (h : 0 < n) : (2:ℝ)^n ≤ 4 * sqrt n * central n := by
  have p : 0 < (n:ℝ) := by exact_mod_cast h
  have q : (1:ℝ) ≤ n := by exact_mod_cast h
  have r := central_pos n
  have e := error_rate n
  rw [error,pow_succ,div_le_iff₀ (by positivity)] at e
  have b : sqrt (32/((n:ℝ)+1)) * ((n:ℝ)+1) ≤ 8*sqrt n := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
    field_simp
    nlinarith
  rw [← mul_assoc] at e
  linarith [mul_le_mul_of_nonneg_right b r.le]

theorem bin_increase (h : k ≤ m) (b : m ≤ n/2) : bin n k ≤ bin n m := by
  induction h with
  | refl => exact le_rfl
  | @step i _ ih =>
    exact (ih (by omega)).trans (Nat.cast_le.mpr (Nat.choose_le_succ_of_lt_half_left b))

theorem bin_middle {i : ℕ} (a : k ≤ i) (b : i ≤ m) (c : m ≤ n) :
    min (bin n k) (bin n m) ≤ bin n i := by
  by_cases e : i ≤ n/2
  · exact (min_le_left _ _).trans (bin_increase a e)
  apply (min_le_right _ _).trans
  have s := bin_increase (n := n) (by omega : n-m ≤ n-i) (by omega)
  unfold bin at *
  rwa [Nat.choose_symm c,Nat.choose_symm (b.trans c)] at s

theorem window_floor (A : Word l) (a : A.card ≤ k) (b : k ≤ m) (c : m-A.card ≤ n-l)
    {x : ℝ} (u : x ≤ bin (n-l) (k-A.card)) (v : x ≤ bin (n-l) (m-A.card)) :
    ((m:ℝ)-k+1)*x ≤ binMass n A (Icc k m) := by
  have e : ((m:ℝ)-k+1) = ((Icc k m).card:ℝ) := by
    rw [Nat.card_Icc,Nat.cast_sub (by omega)]
    push_cast
    ring
  rw [e,← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro i hi
  rw [mem_Icc] at hi
  exact (le_min u v).trans (bin_middle (by omega : k-A.card ≤ i-A.card) (by omega) c)

def cut (n : ℕ) (z : ℝ) := ⌊((n:ℝ)+z*sqrt n)/2⌋₊

theorem cut_bounds (z : ℝ) (h : -z ≤ sqrt n) :
    2*(cut n z:ℝ) ≤ (n:ℝ)+z*sqrt n ∧
    (n:ℝ)+z*sqrt n ≤ 2*(cut n z:ℝ)+2 := by
  have a : 0 ≤ ((n:ℝ)+z*sqrt n)/2 := by
    nlinarith [Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) n),Real.sqrt_nonneg (n:ℝ)]
  unfold cut
  constructor
  · linarith [Nat.floor_le a]
  linarith [Nat.lt_floor_add_one (((n:ℝ)+z*sqrt n)/2)]


theorem cut_score (z : ℝ) : Tendsto (fun n => score n (cut n z)) atTop (𝓝 z) := by
  have t := roots_grow (N := fun i => i) tendsto_id
  have lo := (tendsto_const_nhds (x := z)).sub (t.const_div_atTop 2)
  rw [sub_zero] at lo
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' lo tendsto_const_nhds ?_ ?_
  · filter_upwards [t.eventually (eventually_gt_atTop 0),t.eventually (eventually_ge_atTop (-z))]
      with n p b
    change 0 < sqrt (n:ℝ) at p
    change z - 2 / sqrt (n:ℝ) ≤ _
    rw [score]
    field_simp
    linarith [(cut_bounds z b).2]
  filter_upwards [t.eventually (eventually_gt_atTop 0),t.eventually (eventually_ge_atTop (-z))]
    with n p b
  change 0 < sqrt (n:ℝ) at p
  rw [score,div_le_iff₀ p]
  linarith [(cut_bounds z b).1]

theorem cut_mono (n : ℕ) : Monotone (cut n) := by
  intro x y h
  exact Nat.floor_mono (div_le_div_of_nonneg_right
    (add_le_add_left (mul_le_mul_of_nonneg_right h (Real.sqrt_nonneg _)) _) (by norm_num))

theorem score_mono (n : ℕ) : Monotone (score n) := by
  intro i j h
  exact div_le_div_of_nonneg_right (sub_le_sub (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr h) (by norm_num)) le_rfl) (Real.sqrt_nonneg _)

theorem cut_gap {x y : ℝ} (a : -x ≤ sqrt n) (b : -y ≤ sqrt n) :
    (y-x)*sqrt n ≤ 2*((cut n y:ℝ)-cut n x+1) := by
  linarith [(cut_bounds x a).1,(cut_bounds y b).2]

end
end Patterns.Array
