import PatternAntichains.FarGraph

/-! A shorter Step 2. Tilt the count by exp(k) and use the exact Bernoulli
MGF. The assumption k ≤ h matters for this estimate. -/
namespace Patterns
open Finset Agreement Matching
open Real (exp)
noncomputable section

namespace Agreement
variable {V : Type*} [DecidableEq V] {s : Finset V} {p : V → ℝ}

/-- A bound valid at arbitrary tilts, including those growing with d. -/
theorem mgf_any (hp : ∀ i ∈ s, 0 ≤ p i ∧ p i ≤ 1) (x : ℝ) :
    (∑ t ∈ s.powerset, mass s p t * exp (t.card * x)) ≤
      exp ((exp x - 1) * ∑ i ∈ s, p i) := by
  rw [mgf_eq, mul_sum, Real.exp_sum]
  apply prod_le_prod
  · intro i hi
    exact add_nonneg (mul_nonneg (hp i hi).1 (Real.exp_pos _).le) (sub_nonneg.mpr (hp i hi).2)
  intro i _
  apply le_trans _ (Real.add_one_le_exp _)
  exact le_of_eq (by ring)

end Agreement

namespace Far
variable {C V : Type*} [Fintype C] [DecidableEq C] [Fintype V] [DecidableEq V]
variable {p q : C × V → ℝ} {β y m H z : ℝ}

theorem both_mgf (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) (hq : ∀ i, 0 ≤ q i ∧ q i ≤ 1)
    (x : ℝ) :
    (∑ e : Pair C V, law univ univ p q e * exp ((e.2.card + (e.1.card : ℝ))*x)) ≤
      exp ((exp x - 1) * ((∑ i, p i) + ∑ j, q j)) := by
  have one (w : C × V → ℝ) (hw : ∀ i, 0 ≤ w i ∧ w i ≤ 1) :
      (∑ t, mass univ w t * exp (t.card * x)) ≤ exp ((exp x-1) * ∑ i, w i) := by
    simpa only [powerset_univ] using mgf_any (s := univ) (p := w) (fun i _ => hw i) x
  rw [Fintype.sum_prod_type, add_comm (∑ i, p i), mul_add, Real.exp_add]
  apply le_trans _ (mul_le_mul (one q hq) (one p hp)
    (sum_nonneg fun t _ => mul_nonneg
      (mass_nonneg (fun i _ => hp i) (mem_powerset.mpr (subset_univ _))) (Real.exp_pos _).le)
    (Real.exp_pos _).le)
  rw [sum_mul_sum]
  apply le_of_eq
  refine sum_congr rfl fun t _ => sum_congr rfl fun s _ => ?_
  rw [law, add_mul, Real.exp_add]
  ring

/-- The bilinear term costs at most zH/4 per agreement. The extra unit
in the tilt pays for the lower cutoff m. -/
theorem tilt {a b : ℕ} (hz : 0 ≤ z)
    (hk : m ≤ a + (b : ℝ)) (hH : a + (b : ℝ) ≤ H) (β : ℝ) :
    majorant β z a b ≤ exp (-m) * exp ((a + (b : ℝ)) * (β + z*H/4 + 1)) := by
  rw [majorant, ← Real.exp_add, Real.exp_le_exp]
  have hab : 4 * (a : ℝ) * b ≤ H * (a + (b : ℝ)) := by
    have h := mul_le_mul_of_nonneg_right hH (by positivity : 0 ≤ a + (b : ℝ))
    nlinarith [sq_nonneg ((a : ℝ) - b)]
  have := mul_le_mul_of_nonneg_left hab hz
  linarith

variable [Nonempty V]

/-- Step 2 on any event of agreement sets with m ≤ k ≤ H. Use H = h,
m = h/(ζd) for the large-right tail. No second moment is needed here. -/
theorem large_tail (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) (hq : ∀ i, 0 ≤ q i ∧ q i ≤ 1)
    (β : ℝ) (hy : 1 ≤ y) (E : Finset (Pair C V))
    (hE : ∀ e ∈ E, m ≤ e.2.card + (e.1.card : ℝ) ∧ e.2.card + (e.1.card : ℝ) ≤ H) :
    (∑ x ∈ E ×ˢ (univ : Finset (Graph C V)), joint p q x * rough β y x) ≤
      exp (-m + (exp (β + ((y-1)/Fintype.card V)*H/4 + 1) - 1) *
        ((∑ i, p i) + ∑ j, q j)) := by
  let t := β + ((y-1)/Fintype.card V)*H/4 + 1
  have hz : 0 ≤ (y-1)/Fintype.card V := div_nonneg (sub_nonneg.mpr hy) (by positivity)
  rw [sum_product, Real.exp_add]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (both_mgf hp hq t) (Real.exp_pos _).le)
  rw [mul_sum]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ E)
    (fun e _ _ => mul_nonneg (Real.exp_pos _).le
      (mul_nonneg (law_nonneg hp hq e) (Real.exp_pos _).le)))
  apply sum_le_sum
  intro e he
  simp only [joint, mul_assoc, ← mul_sum]
  rw [mul_left_comm (exp _)]
  exact mul_le_mul_of_nonneg_left
    ((average β hy e).trans (tilt hz (hE e he).1 (hE e he).2 β)) (law_nonneg hp hq e)

end Far
end
end Patterns
