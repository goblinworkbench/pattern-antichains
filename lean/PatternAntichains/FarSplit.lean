import PatternAntichains.CanonicalDraws

/-! Disjoint diagonal / near / far partition and the finite second-moment
bound for the actual number of canonical solutions. -/
namespace Patterns.Trial
open Finset Matching Moment Sites Far Agreement
open scoped Classical
open Real (exp sqrt)
noncomputable section
variable {C V : Type} [Fintype C] [Fintype V] [DecidableEq C] [DecidableEq V] {D : ℕ}
variable (A : Experiment C V D)

def Model.average (n : ℕ) := ∑ g : Graph C V, prob g * A.moment (edgeSet g) n

def Model.near (H : ℝ) :=
  ∑ g : Graph C V, prob g *
    ∑ x : Draw (C × V) D, ∑ u ∈ univ.erase x with H < agreements x u,
      A.jointCanon (edgeSet g) x u

omit [DecidableEq C] [DecidableEq V] in
theorem agreements_self (x : Draw (C × V) D) :
    agreements x x = 2 * (Fintype.card (C × V) : ℝ) := by
  simp [agreements,two_mul]

/-- Allocate the equality case to far. There is no overlap at the cut. -/
theorem Model.split_second {H : ℝ} (cut : H < 2 * (Fintype.card (C × V) : ℝ)) :
    A.average 2 = A.average 1 + A.near H + A.far H := by
  unfold Model.average Model.near Model.far
  rw [← sum_add_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro g _
  rw [A.fixed_second _ (card_edgeSet g), ← mul_add, ← mul_add,add_assoc]
  congr 2
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro x _
  have eq : univ.filter (fun u => agreements x u ≤ H) =
      (univ.erase x).filter (fun u => agreements x u ≤ H) := by
    ext u
    by_cases h : u = x
    · simpa [h,agreements_self] using cut
    · simp [h]
  rw [eq]
  simp_rw [← A.pair_eq _ (card_edgeSet g)]
  simpa only [not_lt] using (sum_filter_add_sum_filter_not (univ.erase x)
    (fun u => H < agreements x u) (A.jointCanon (edgeSet g) x)).symm

variable [Nonempty V]

/-- The input to the far bound is now the actual site conditional divided
by the two single-change baselines. The hypotheses on it are explicit. -/
theorem Model.second_le {δ β a b H : ℝ} (cut : H < 2 * (Fintype.card (C × V) : ℝ))
    (hd : 0 ≤ δ) (hP : ∀ i, A.P.collision i ≤ δ) (hQ : ∀ i, A.Q.collision i ≤ δ)
    (hb : 0 ≤ β) (hb' : 2*β ≤ 1)
    (hs : slope β ((A.p⁻¹-1)/Fintype.card V) (rate univ A.P.collision) ≤ 3)
    (m : ℝ) (ha : 0 ≤ a) (hb0 : 0 ≤ b) (f : Outcome C V (Fin D) → ℝ)
    (hf : ∀ x, 0 ≤ f x)
    (coarse : ∀ x, totalAgreements x ≤ H → A.multiplier x ≤ b * exp (β * totalAgreements x))
    (sharp : ∀ x, totalAgreements x ≤ H → (project x).1 ∈ moderate C V m →
      ¬badThree (project x) → A.multiplier x ≤ f x) :
    A.average 2 ≤ A.average 1 + A.near H + A.M₁^2 *
      (b * discardBound A.P.collision A.Q.collision β A.p⁻¹ H m δ +
       (a * sharpBound ((A.p⁻¹-1)/Fintype.card V) m (∑ i, A.P.collision i) (∑ i, A.Q.collision i) +
        sqrt (moderateBound 0 A.p⁻¹ (Fintype.card V) m *
          ∑ x, fullWeight A.P A.Q x * (f x - a)^2))) := by
  rw [A.split_second cut, A.far_eq]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (contribution A.P A.Q hd hP hQ hb hb' ((one_lt_inv₀ A.pos).mpr A.lt)
      hs H m ha hb0 A.multiplier f hf coarse sharp) (sq_nonneg _))

end
end Patterns.Trial
