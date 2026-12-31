import PatternAntichains.Retained

/-! The rough canonicality hypothesis of the far-pair estimate, proved for
the actual table, including all graph and label outcomes. -/
namespace Patterns.Trial
open Finset Matching Moment Sites Far Agreement
open Real (exp log sqrt)
open scoped Classical
noncomputable section

theorem power_loss {q t : ℝ} (hq : 0 < q) (hq' : q ≤ 1)
    {m n r l : ℕ} (bound : t ≤ q^r) (size : m + n ≤ r + l) :
    t / (q^m * q^n) ≤ (q^l)⁻¹ := by
  rw [← pow_add,div_le_iff₀ (pow_pos hq _),inv_mul_eq_div, le_div_iff₀ (pow_pos hq _)]
  apply (mul_le_mul_of_nonneg_right bound (pow_pos hq l).le).trans
  rw [← pow_add]
  exact pow_le_pow_of_le_one hq.le hq' size

variable {C V : Type} [Fintype C] [Fintype V] [DecidableEq C] [DecidableEq V] {D : ℕ}
variable (A : Experiment C V D) (g : Graph C V) (x u : Draw (C × V) D)

def Model.prefactor := ((1 - A.q) ^ (4 * Fintype.card (C × V)))⁻¹

def Model.beta := (D : ℝ) * Fintype.card C * (-log (1-A.q))

omit [Fintype V] [DecidableEq C] [DecidableEq V] in
theorem Model.beta_nonneg : 0 ≤ A.beta := by
  have := neg_nonneg.mpr (Real.log_nonpos (sub_pos.mpr A.q_lt).le (sub_le_self _ A.q_pos.le))
  exact mul_nonneg (by positivity) this

omit [DecidableEq C] [DecidableEq V] in
theorem Model.prefactor_pos : 0 < A.prefactor :=
  inv_pos.mpr (pow_pos (sub_pos.mpr A.q_lt) _)

/-- No cut, typicality, or support restriction is used here. -/
theorem Model.rough_ratio :
    A.ratio (edgeSet g) x u ≤ A.prefactor * exp (A.beta * agreements x u) := by
  have hp := sub_pos.mpr A.q_lt
  have hq := sub_le_self (1 : ℝ) A.q_pos.le
  apply (power_loss hp hq (A.disjoint_bound g x u) (A.tests_card g x u)).trans
  rw [pow_add,mul_inv]
  refine mul_le_mul_of_nonneg_left ?_ A.prefactor_pos.le
  rw [← Real.exp_log (inv_pos.mpr (pow_pos hp _)), Real.log_inv, Real.log_pow, Real.exp_le_exp]
  have hl := neg_nonneg.mpr (Real.log_nonpos hp.le hq)
  have hd := mul_le_mul_of_nonneg_left (danger_card g x u)
    (mul_nonneg (Nat.cast_nonneg (α := ℝ) D) hl)
  rw [Nat.cast_mul, Model.beta]
  linarith only [hd]

theorem Model.rough_multiplier (w : Outcome C V (Fin D)) :
    A.multiplier w ≤ A.prefactor * exp (A.beta * totalAgreements w) :=
  A.rough_ratio w.2 (regroup w).2.1 (regroup w).2.2

variable [Nonempty V]

/-- The only remaining site hypothesis here is the typical upper estimate.
The full label law, graph and both moments are those of the actual experiment. -/
theorem Model.second_of_typical {δ a H : ℝ} (cut : H < 2 * (Fintype.card (C × V) : ℝ))
    (hd : 0 ≤ δ) (hP : ∀ i, A.P.collision i ≤ δ) (hQ : ∀ i, A.Q.collision i ≤ δ)
    (hb : 2*A.beta ≤ 1)
    (hs : slope A.beta ((A.p⁻¹-1)/Fintype.card V) (rate univ A.P.collision) ≤ 3)
    (m : ℝ) (ha : 0 ≤ a) (f : Outcome C V (Fin D) → ℝ)
    (hf : ∀ x, 0 ≤ f x)
    (sharp : ∀ x, totalAgreements x ≤ H → (project x).1 ∈ moderate C V m →
      ¬badThree (project x) → A.multiplier x ≤ f x) :
    A.average 2 ≤ A.average 1 + A.near H + A.M₁^2 *
      (A.prefactor * discardBound A.P.collision A.Q.collision A.beta A.p⁻¹ H m δ +
       (a * sharpBound ((A.p⁻¹-1)/Fintype.card V) m (∑ i, A.P.collision i) (∑ i, A.Q.collision i) +
        sqrt (moderateBound 0 A.p⁻¹ (Fintype.card V) m *
          ∑ x, fullWeight A.P A.Q x * (f x - a)^2))) :=
  A.second_le cut hd hP hQ A.beta_nonneg hb hs m ha A.prefactor_pos.le f hf
    (fun w _ => A.rough_multiplier w) sharp

end
end Patterns.Trial
