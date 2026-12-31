import PatternAntichains.PairCorrection

/-! Use the corrected typical bound in the actual second moment.
The error still displays the full mean square to be controlled by
concentration. The main term has the square of the corrected mass. -/
namespace Patterns.Trial
open Finset Matching Moment Sites Far Agreement
open Real (exp sqrt)
open scoped Classical
noncomputable section

variable {C V : Type} [Fintype C] [Fintype V] [DecidableEq C] [DecidableEq V] {D : ℕ}
variable (A : Experiment C V D)

def Model.correctedMass (t : ℝ) := A.M₁ * exp (-t)

omit [DecidableEq C] [DecidableEq V] in
theorem Model.correctedMass_eq {α M : ℝ} (scale : A.M₁ = M * exp (3*α/8)) :
    A.correctedMass (3*α/8) = M := by
  rw [Model.correctedMass,scale,mul_assoc,← Real.exp_add,add_neg_cancel,Real.exp_zero,mul_one]

def Model.replacementError (m t : ℝ) :=
  ∑ w, fullWeight A.P A.Q w * (A.corrected m w - exp (-(t+t)))^2

variable [Nonempty V]

/-- The scalar parameter t is the proposed center of μ. Taking
t = 3α/8 gives the M² coefficient and the exp(−3α/4) replacement.
No estimates on site events enter as hypotheses. -/
theorem Model.second_corrected {δ H m : ℝ} (degree : 3 ≤ Fintype.card C)
    (cut : H < 2 * (Fintype.card (C × V) : ℝ))
    (hd : 0 ≤ δ) (hP : ∀ i, A.P.collision i ≤ δ) (hQ : ∀ i, A.Q.collision i ≤ δ)
    (hb : 2*A.beta ≤ 1)
    (hs : slope A.beta ((A.p⁻¹-1)/Fintype.card V) (rate univ A.P.collision) ≤ 3)
    (hm : 0 ≤ m) (t : ℝ) :
    A.average 2 ≤ A.average 1 + A.near H +
      A.correctedMass t ^ 2 * sharpBound ((A.p⁻¹-1)/Fintype.card V) m
        (∑ i, A.P.collision i) (∑ i, A.Q.collision i) +
      A.M₁^2 * (A.prefactor * discardBound A.P.collision A.Q.collision A.beta A.p⁻¹ H m δ +
        sqrt (moderateBound 0 A.p⁻¹ (Fintype.card V) m * A.replacementError m t)) := by
  have bound := A.second_of_typical cut hd hP hQ hb hs m (Real.exp_pos (-(t+t))).le
    (A.corrected m) (A.corrected_nonneg hm)
    (fun w _ hm h => A.typical_corrected degree w hm h)
  refine bound.trans_eq ?_
  have eq : exp (-(t+t)) = exp (-t) ^ 2 := by rw [neg_add,Real.exp_add,sq]
  unfold Model.correctedMass Model.replacementError
  rw [eq]
  ring

end
end Patterns.Trial
