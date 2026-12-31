import PatternAntichains.LocalNormal

namespace Patterns.Array
open Finset Marked Encoding
open scoped Classical
noncomputable section

open Filter Topology Trial
open Real (log exp sqrt)
variable {n k m l : ℕ}

theorem remove_yes (h : 0 < n) (b : 0 < k) :
    bin (n-1) (k-1) = (k:ℝ)/n * bin n k := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero h.ne'
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero b.ne'
  rw [Nat.succ_sub_one,Nat.succ_sub_one,div_mul_eq_mul_div,
    eq_div_iff (by positivity),mul_comm, mul_comm (i.succ:ℝ)]
  unfold bin
  exact_mod_cast Nat.succ_mul_choose_eq j i

theorem remove_no (h : 0 < n) (b : k ≤ n) :
    bin (n-1) k = (1-(k:ℝ)/n) * bin n k := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero h.ne'
  rw [Nat.succ_sub_one,show 1-(k:ℝ)/j.succ = ((j.succ:ℝ)-k)/j.succ by rw [sub_div,div_self (by positivity)],
    div_mul_eq_mul_div,eq_div_iff (by positivity),← Nat.cast_sub b,mul_comm _ (bin j.succ k)]
  unfold bin
  exact_mod_cast Nat.choose_mul_succ_eq j k

variable {ι : Type*} {u : Filter ι} {N K : ι → ℕ} {v : ℝ}

theorem shift_fraction (h : Tendsto N u atTop)
    (s : Tendsto (fun i => score (N i) (K i)) u (𝓝 v)) (l a : ℕ) :
    Tendsto (fun i => ((K i-a:ℕ):ℝ)/(N i-l:ℕ)) u (𝓝 (1/2)) := by
  have t : Tendsto (fun i => (N i:ℝ)) u atTop := tendsto_natCast_atTop_atTop.comp h
  have b := ((fraction_from_score h s).sub (t.const_div_atTop a)).div
    ((tendsto_const_nhds (x := (1:ℝ))).sub (t.const_div_atTop l)) (by norm_num)
  rw [sub_zero,sub_zero,div_one] at b
  apply b.congr'
  filter_upwards [interior h s a,h.eventually (eventually_gt_atTop l)] with i e d
  have p : (N i:ℝ) ≠ 0 := by exact_mod_cast (by omega : N i ≠ 0)
  rw [Pi.div_apply,Nat.cast_sub e.1,Nat.cast_sub d.le,← sub_div,
    ← div_div_div_cancel_right₀ p ((K i:ℝ)-a) ((N i:ℝ)-l),sub_div (N i:ℝ),div_self p]



/-- Conditioning on an exact word costs a factor of two for each fixed bit. -/
theorem word_ratio (h : Tendsto N u atTop)
    (s : Tendsto (fun i => score (N i) (K i)) u (𝓝 v)) {a : ℕ} (b : a ≤ l) :
    Tendsto (fun i => bin (N i-l) (K i-a)/central (N i))
      u (𝓝 ((1/2:ℝ)^l*exp (-(v^2)/2))) := by
  induction l generalizing a with
  | zero =>
    have : a = 0 := by omega
    simpa [this] using normal_ratio h ((interior h s 0).mono (fun i hi => by simpa using hi.2)) s
  | succ l ih =>
    rw [pow_succ',mul_assoc]
    cases a with
    | zero =>
      have t := (tendsto_const_nhds (x := (1:ℝ))).sub (shift_fraction h s l 0)
      rw [show (1:ℝ)-1/2=1/2 by norm_num] at t
      apply (t.mul (ih (Nat.zero_le l))).congr'
      filter_upwards [interior h s (l+1)] with i hi
      rw [← Nat.sub_sub,remove_no (by omega : 0 < N i-l)
        (by omega : K i-0 ≤ N i-l),mul_div_assoc]
    | succ a =>
      apply ((shift_fraction h s l a).mul (ih (by omega : a ≤ l))).congr'
      filter_upwards [interior h s (l+1)] with i hi
      rw [← Nat.sub_sub,← Nat.sub_sub (K i) a,remove_yes (by omega : 0 < N i-l)
        (by omega : 0 < K i-a),mul_div_assoc]

def profile (F : Finset (Word l)) (z : Word l → ℝ) :=
  ∑ a ∈ F, (1/2:ℝ)^l * exp (-(z a)^2/2)

theorem menu_ratio (h : Tendsto N u atTop) (F : Finset (Word l))
    (k : ι → Word l → ℕ) (z : Word l → ℝ)
    (s : ∀ a ∈ F, Tendsto (fun i => score (N i) (k i a)) u (𝓝 (z a))) :
    Tendsto (fun i => menuTotal (N i) F (k i) / central (N i)) u (𝓝 (profile F z)) := by
  simp only [menuTotal,profile,div_eq_mul_inv,Finset.sum_mul]
  apply tendsto_finset_sum
  intro a ha
  exact word_ratio h (s a ha) ((card_le_univ a).trans_eq (Fintype.card_fin l))

end
end Patterns.Array
