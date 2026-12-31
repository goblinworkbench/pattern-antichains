import PatternAntichains.ProfileBridge

namespace Patterns.Array
open Finset Marked Encoding
open scoped Classical
noncomputable section

open Filter Topology Trial
open Real (log exp sqrt)
variable {n k m l : ℕ}

def priceTag (α : ℝ) (t : Word l → ℝ) (A : Word l) := exp (α/2-sqrt α*t A)
def bundle (α : ℝ) (t : Word l → ℝ) (A : Word l) :=
  ∑ a ∈ A.powerset, priceTag α t a
def target (α : ℝ) (t : Word l → ℝ) (A : Word l) :=
  (α/2-log (bundle α t A))/sqrt α
variable {α : ℝ} {t : Word l → ℝ}

theorem bundle_lower (A : Word l) : priceTag α t A ≤ bundle α t A :=
  single_le_sum (f := priceTag α t) (fun _ _ => (Real.exp_pos _).le)
    (mem_powerset.mpr (Subset.refl _))

theorem bundle_pos (A : Word l) : 0 < bundle α t A :=
  (Real.exp_pos _).trans_le (bundle_lower A)

theorem bundle_sum : bundle α t univ = ∑ a, priceTag α t a := by
  rw [bundle,show (univ : Word l).powerset = univ by ext; simp]

theorem bundle_top (A : Word l) : bundle α t A ≤ bundle α t univ := by
  rw [bundle_sum]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => (Real.exp_pos _).le)

theorem target_eq (p : 0 < α) (A : Word l) :
    exp (α/2-sqrt α*target α t A) = bundle α t A := by
  rw [target,mul_div_cancel₀ _ (Real.sqrt_pos.mpr p).ne',sub_sub_cancel,
    Real.exp_log (bundle_pos _)]

theorem powerset_card (A : Word l) : (A.powerset.card:ℝ) ≤ (2:ℝ)^l := by
  simpa [Fintype.card_finset] using (Nat.cast_le (α := ℝ)).mpr (card_le_univ A.powerset)

theorem target_bounds (p : 0 < α) (h : Antitone t) (A : Word l) :
    t A - l*log 2/sqrt α ≤ target α t A ∧ target α t A ≤ t A := by
  have r := Real.sqrt_pos.mpr p
  have a : bundle α t A ≤ (2:ℝ)^l * priceTag α t A := by
    apply le_trans _ (mul_le_mul_of_nonneg_right (powerset_card A) (Real.exp_pos _).le)
    rw [← nsmul_eq_mul,← sum_const]
    apply sum_le_sum
    intro i hi
    apply Real.exp_le_exp.mpr
    exact sub_le_sub le_rfl (mul_le_mul_of_nonneg_left (h (mem_powerset.mp hi)) r.le)
  have b := Real.log_le_log (bundle_pos _) a
  rw [priceTag,Real.log_mul (by positivity) (Real.exp_pos _).ne',Real.log_pow,
    Real.log_exp] at b
  have c := Real.log_le_log (Real.exp_pos _) (bundle_lower (α := α) (t := t) A)
  rw [Real.log_exp] at c
  rw [target,le_div_iff₀ r,div_le_iff₀ r,sub_mul,div_mul_cancel₀ _ r.ne']
  constructor <;> linarith

end
end Patterns.Array
