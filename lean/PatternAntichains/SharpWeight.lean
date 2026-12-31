import PatternAntichains.FarTail

/-! §6.5, Step 8. Preserve the leading coefficient by using the exact
Bernoulli MGF twice instead of a fixed linear constant for small tilts. -/
namespace Patterns.Far
open Finset Agreement Matching
open Real (exp)
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- A variable linear bound, with coefficient tending to one at zero. -/
theorem local_mgf {p : I → ℝ} (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1)
    {x u : ℝ} (hx : 0 ≤ x) (hu : x ≤ u) :
    (∑ t, mass univ p t * exp (t.card * x)) ≤ exp ((∑ i, p i) * exp u * x) := by
  have h := mgf_any (s := univ) (p := p) (fun i _ => hp i) x
  rw [powerset_univ] at h
  apply h.trans
  apply Real.exp_le_exp.mpr
  have k := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-x)) (Real.exp_pos x).le
  rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at k
  have hinc : exp x - 1 ≤ exp u * x := by
    have := mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hu) hx
    linarith
  rw [mul_assoc, mul_comm (exp x - 1)]
  exact mul_le_mul_of_nonneg_left hinc (sum_nonneg fun i _ => (hp i).1)

/-- z = (y−1)d/h, A and B are the two mean agreement counts. -/
def sharpBound (z m A B : ℝ) :=
  exp (z*A*B * exp (z*m + A*z*exp (z*m)))

variable {C V : Type*} [Fintype C] [DecidableEq C] [Fintype V] [DecidableEq V]
variable {p q : C × V → ℝ} {z y m : ℝ}

/-- Only the right count needs truncation for this upper bound. -/
theorem sharp_labels (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) (hq : ∀ i, 0 ≤ q i ∧ q i ≤ 1)
    (hz : 0 ≤ z) (m : ℝ) :
    (∑ t : Finset (C × V) with (t.card : ℝ) ≤ m,
      ∑ s : Finset (C × V), law univ univ p q (t,s) * majorant 0 z s.card t.card) ≤
      sharpBound z m (∑ i, p i) (∑ j, q j) := by
  let A := ∑ i, p i
  let x := A*z*exp (z*m)
  have hA : 0 ≤ A := sum_nonneg fun i _ => (hp i).1
  have hx : 0 ≤ x := by unfold x; positivity
  calc
    _ ≤ ∑ t : Finset (C × V) with (t.card : ℝ) ≤ m, mass univ q t * exp (t.card*x) := by
      apply sum_le_sum
      intro t ht
      have cut := (mem_filter.mp ht).2
      have k := local_mgf hp (by positivity : 0 ≤ z*t.card) (mul_le_mul_of_nonneg_left cut hz)
      have h (s : Finset (C × V)) :
          majorant 0 z s.card t.card = exp (s.card*(z*t.card)) := by
        unfold majorant
        ring_nf
      have e : (t.card : ℝ)*x = A*exp (z*m)*(z*t.card) := by unfold x; ring
      simp only [law, h, mul_assoc, ← mul_sum]
      rw [e]
      exact mul_le_mul_of_nonneg_left k
        (mass_nonneg (fun i _ => hq i) (mem_powerset.mpr (subset_univ _)))
    _ ≤ ∑ t, mass univ q t * exp (t.card*x) :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun t _ _ =>
        mul_nonneg (mass_nonneg (fun i _ => hq i) (mem_powerset.mpr (subset_univ _)))
          (Real.exp_pos _).le
    _ ≤ exp ((∑ i, q i)*exp x*x) := local_mgf hq hx le_rfl
    _ = _ := by
      change _ = sharpBound z m A _
      rw [sharpBound, Real.exp_add]
      unfold x
      ring_nf

variable [Nonempty V]

/-- The leading constant in the moderate graph average. No concentration
or uniform integrability assumption on graph weights is needed. -/
theorem sharp_graph (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) (hq : ∀ i, 0 ≤ q i ∧ q i ≤ 1)
    (hy : 1 ≤ y) (m : ℝ) :
    (∑ x ∈ moderate C V m ×ˢ (univ : Finset (Graph C V)), joint p q x * rough 0 y x) ≤
      sharpBound ((y-1)/Fintype.card V) m (∑ i, p i) (∑ j, q j) := by
  let z := (y-1)/Fintype.card V
  have hz : 0 ≤ z := div_nonneg (sub_nonneg.mpr hy) (by positivity)
  let F (e : Pair C V) := law univ univ p q e * majorant 0 z e.2.card e.1.card
  let T := (univ.filter fun t : Finset (C × V) => (t.card : ℝ) ≤ m) ×ˢ
    (univ : Finset (Finset (C × V)))
  rw [sum_product]
  calc
    _ ≤ ∑ e ∈ moderate C V m, F e := by
      apply sum_le_sum
      intro e _
      simp only [joint, mul_assoc, ← mul_sum]
      exact mul_le_mul_of_nonneg_left (average 0 hy e) (law_nonneg hp hq e)
    _ ≤ ∑ e ∈ T, F e := by
      apply sum_le_sum_of_subset_of_nonneg
      · intro e he
        exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _, (mem_filter.mp he).2.1⟩, mem_univ _⟩
      · exact fun e _ _ => mul_nonneg (law_nonneg hp hq e) (Real.exp_pos _).le
    _ ≤ _ := by
      unfold T
      rw [sum_product]
      exact sharp_labels hp hq hz m

open Filter Topology

/-- The correction in the exponent tends to one. This is a scalar limit,
conditional on the three indicated scalings of the parameters. -/
theorem sharp_limit {z m A B : ℕ → ℝ} {α : ℝ}
    (main : Tendsto (fun n => z n * A n * B n) atTop (𝓝 α))
    (cut : Tendsto (fun n => z n * m n) atTop (𝓝 0))
    (small : Tendsto (fun n => A n * z n) atTop (𝓝 0)) :
    Tendsto (fun n => sharpBound (z n) (m n) (A n) (B n)) atTop (𝓝 (exp α)) := by
  have cont {f : ℕ → ℝ} {a : ℝ} (h : Tendsto f atTop (𝓝 a)) :
      Tendsto (fun n => exp (f n)) atTop (𝓝 (exp a)) :=
    (Real.continuous_exp.tendsto _).comp h
  simpa only [sharpBound, Real.exp_zero, zero_mul, zero_add, mul_one] using
    cont (main.mul (cont (cut.add (small.mul (cont cut)))))

end
end Patterns.Far
