import PatternAntichains.MomentErrors

/-! Finite first moment and sharp far contribution for actual canonical
solution counts. The near sum and the scalar estimates remain explicit. -/
namespace Patterns.Trial
open Finset Matching Moment Sites Far Agreement
open Real (exp sqrt)
open scoped Classical
noncomputable section

variable {C V : Type} [Fintype C] [Fintype V] [DecidableEq C] [DecidableEq V] {D : ℕ}
variable (A : Experiment C V D)

theorem Model.average_first {t : ℝ} (ht : 0 ≤ t) :
    |A.average 1 - A.correctedMass t| ≤ A.firstError t := by
  have hn : ∑ g : Graph C V, prob g = 1 := prob_sum
  have eq (r : ℝ) : ∑ g : Graph C V, prob g * r = r := by rw [← sum_mul,hn,one_mul]
  rw [Model.average,← eq (A.correctedMass t),← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_ (eq (A.firstError t)).le)
  apply sum_le_sum
  intro g _
  rw [← mul_sub,abs_mul,abs_of_nonneg (prob_nonneg g)]
  exact mul_le_mul_of_nonneg_left (A.first_concentrated g ht) (prob_nonneg g)

def Model.graphBound (m : ℝ) := sharpBound ((A.p⁻¹-1)/Fintype.card V) m
  (∑ i, A.P.collision i) (∑ i, A.Q.collision i)

def Model.farError (H m δ t : ℝ) :=
  A.M₁^2 * (A.prefactor * discardBound A.P.collision A.Q.collision A.beta A.p⁻¹ H m δ +
    sqrt (moderateBound 0 A.p⁻¹ (Fintype.card V) m * A.replacementBound m t))

variable [Nonempty V]

theorem Model.second_scalar {δ H m t : ℝ} (degree : 3 ≤ Fintype.card C)
    (cut : H < 2 * (Fintype.card (C × V) : ℝ))
    (hd : 0 ≤ δ) (hP : ∀ i, A.P.collision i ≤ δ) (hQ : ∀ i, A.Q.collision i ≤ δ)
    (hb : 2*A.beta ≤ 1)
    (hs : slope A.beta ((A.p⁻¹-1)/Fintype.card V) (rate univ A.P.collision) ≤ 3)
    (hm : 0 ≤ m) (ht : 0 ≤ t) :
    A.average 2 ≤ A.average 1 + A.near H +
      A.correctedMass t ^ 2 * A.graphBound m + A.farError H m δ t := by
  refine (A.second_corrected degree cut hd hP hQ hb hs hm t).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) (sq_nonneg _)))
  exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left
    (A.replacement_le hm ht) (Real.exp_pos _).le)

/-- The finite far-pair result under the paper's normalization.
All remaining error terms outside the near sum are scalar, with no
site or concentration hypothesis and no graph or label expectation. -/
theorem Model.sharp_moments {δ H m α M : ℝ} (degree : 3 ≤ Fintype.card C)
    (cut : H < 2 * (Fintype.card (C × V) : ℝ))
    (hd : 0 ≤ δ) (hP : ∀ i, A.P.collision i ≤ δ) (hQ : ∀ i, A.Q.collision i ≤ δ)
    (hb : 2*A.beta ≤ 1)
    (hs : slope A.beta ((A.p⁻¹-1)/Fintype.card V) (rate univ A.P.collision) ≤ 3)
    (hm : 0 ≤ m) (ha : 0 ≤ α) (scale : A.M₁ = M * exp (3*α/8)) :
    (∀ g : Graph C V, |A.moment (edgeSet g) 1 - M| ≤ A.firstError (3*α/8)) ∧
    |A.average 1 - M| ≤ A.firstError (3*α/8) ∧
    A.far H ≤ M^2 * A.graphBound m + A.farError H m δ (3*α/8) ∧
    A.average 2 ≤ A.average 1 + A.near H +
      M^2 * A.graphBound m + A.farError H m δ (3*α/8) := by
  have ht : 0 ≤ 3*α/8 := by positivity
  have eq := A.correctedMass_eq scale
  have second := A.second_scalar degree cut hd hP hQ hb hs hm ht
  rw [eq] at second
  refine ⟨fun g => by rw [← eq]; exact A.first_concentrated g ht,
    by rw [← eq]; exact A.average_first ht,?_,second⟩
  rw [A.split_second cut,add_assoc (A.average 1 + A.near H)] at second
  exact le_of_add_le_add_left second

end
end Patterns.Trial
