import PatternAntichains.NearCount

/-! Bound one layer of disagreement sets. Tilting by t³ gains t^(2k)
from the component exclusion. The counting estimate uses a product over
all subsets on each side and so requires no enumeration of spanning trees. -/
namespace Patterns.Trial
open Finset Filter Topology Matching
open Real (exp)
open scoped Classical
noncomputable section

variable {I : Type} [Fintype I]

theorem parts_product (I : Type) [Fintype I] (r : ℝ) (hr : 0 ≤ r) :
    (∑ U : Parts I, r^distance U) ≤ exp (2 * Fintype.card I * r) := by
  have h : (∑ S : Finset I, r^S.card) = (1+r)^Fintype.card I := by
    simpa only [prod_const,card_univ,powerset_univ] using
      (prod_one_add (f := fun _ : I => r) univ).symm
  rw [Fintype.sum_prod_type]
  simp only [distance,pow_add,← mul_sum,← sum_mul,h]
  rw [← sq,← pow_mul,mul_comm (Fintype.card I) 2,
    show 2 * (Fintype.card I : ℝ) = ↑(2 * Fintype.card I : ℕ) by simp,Real.exp_nat_mul]
  exact pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp r]) _

theorem layer_le (S : Finset (Parts I)) (k : ℕ) (hk : 0 < (k:ℝ)) (hi : 0 < (Fintype.card I : ℝ))
    (f : Parts I → ℝ) {b : ℝ} (hb : 0 ≤ b) (hf : ∀ U, distance U = k → f U ≤ b^k) :
    (∑ U ∈ S with distance U = k, f U) ≤
      (exp 1 * (2 * Fintype.card I / k) * b)^k := by
  let r := (k:ℝ)/(2*Fintype.card I)
  have hr : 0 < r := by unfold r; positivity
  have h : 0 < r^k := pow_pos hr k
  apply le_of_mul_le_mul_right _ h
  rw [sum_mul]
  calc
    _ ≤ ∑ U ∈ S with distance U = k, b^k * r^distance U := by
      apply sum_le_sum
      intro U hu
      rw [(mem_filter.mp hu).2]
      exact mul_le_mul_of_nonneg_right (hf U (mem_filter.mp hu).2) h.le
    _ ≤ ∑ U : Parts I, b^k * r^distance U :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => by positivity)
    _ ≤ b^k * exp (2 * Fintype.card I * r) := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (parts_product I r hr.le) (by positivity)
    _ = _ := by
      rw [show 2*Fintype.card I*r = (k:ℝ)*1 by unfold r; field_simp,
        Real.exp_nat_mul, ← mul_pow, ← mul_pow]
      unfold r
      field_simp

variable {C V : Type} [Fintype C] [Fintype V] [DecidableEq C] [DecidableEq V] [Nonempty V]

theorem tilted_kernel (U : Parts (C × V)) {p t : ℝ} (hp : 0 < p) (hu : p < 1) (ht : 1 ≤ t) :
    nearKernel C V p U * (t^2)^distance U ≤
      exp ((p⁻¹*t^3-1) / Fintype.card V * U.1.card * U.2.card) := by
  have hy := (one_lt_inv₀ hp).mpr hu
  have hm : 1 ≤ p⁻¹*t^3 := one_le_mul_of_one_le_of_one_le hy.le (one_le_pow₀ ht)
  rw [nearKernel,sum_mul]
  refine le_trans ?_ (graph_mgf U.1 U.2 hm)
  apply sum_le_sum
  intro g _
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (prob_nonneg g)
  rw [mul_pow,masked]
  split
  · rw [← pow_mul,← pow_mul]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ht ‹_›) (by positivity)
  · rw [zero_mul]
    exact mul_nonneg (by positivity) (pow_nonneg (pow_nonneg (zero_le_one.trans ht) _) _)

theorem kernel_power (U : Parts (C × V)) {p t b : ℝ}
    (hp : 0 < p) (hu : p < 1) (ht : 1 ≤ t)
    (h : (p⁻¹*t^3-1) * distance U / 4 ≤ b * Fintype.card V) :
    nearKernel C V p U ≤ (exp b / t^2)^distance U := by
  have hv : 0 < (Fintype.card V : ℝ) := by positivity
  have ht' : 0 < t := zero_lt_one.trans_le ht
  have hx : 0 ≤ p⁻¹*t^3-1 := sub_nonneg.mpr (one_le_mul_of_one_le_of_one_le
    ((one_lt_inv₀ hp).mpr hu).le (one_le_pow₀ ht))
  rw [div_pow,le_div_iff₀ (by positivity),← Real.exp_nat_mul]
  refine (tilted_kernel U hp hu ht).trans (Real.exp_le_exp.mpr ?_)
  have area : (U.1.card:ℝ) * U.2.card ≤ (distance U:ℝ)^2/4 := by
    rw [distance,Nat.cast_add]
    nlinarith [sq_nonneg ((U.1.card:ℝ)-U.2.card)]
  rw [mul_assoc]
  refine (mul_le_mul_of_nonneg_left area (div_nonneg hx hv.le)).trans ?_
  have z := mul_le_mul_of_nonneg_right h (Nat.cast_nonneg (α := ℝ) (distance U))
  field_simp at z ⊢
  linarith only [z]

end
end Patterns.Trial
