import PatternAntichains.CoinFiber
import PatternAntichains.OpenScore

namespace Patterns.Array
open Finset Marked Encoding
open scoped Classical
noncomputable section

variable {m n l : ℕ} (B : Blueprint m n l)

open Trial
open Real (sqrt)

variable {N : ℕ}
def spin (i : Fin N) (U : Finset (Fin N)) : ℝ := if i ∈ U then 1 else -1
def centered (X U : Finset (Fin N)) := ∑ i ∈ X, spin i U
def changeBit (i : Fin N) (U : Finset (Fin N)) := if i ∈ U then U.erase i else insert i U

theorem bit_twice (i : Fin N) : Function.Involutive (changeBit i) := by
  intro U
  by_cases h : i ∈ U <;> simp [changeBit,h,insert_erase]

theorem spin_cov (i j : Fin N) :
    ∑ U, spin i U * spin j U = if i = j then (2:ℝ)^N else 0 := by
  by_cases eq : i = j
  · subst j
    have e (U) : spin i U * spin i U = 1 := by unfold spin; split <;> norm_num
    simp [e,Fintype.card_finset]
  rw [if_neg eq]
  let f := fun U => spin i U * spin j U
  have neg (U) : f (changeBit i U) = - f U := by
    by_cases h : i ∈ U <;> by_cases k : j ∈ U <;> simp [changeBit,h,f,spin,k,Ne.symm eq]
  have h := Equiv.sum_comp (bit_twice i).toPerm f
  change ∑ U, f (changeBit i U) = ∑ U, f U at h
  simp_rw [neg,sum_neg_distrib] at h
  change ∑ U, f U = 0
  linarith

theorem centered_eq (X U : Finset (Fin N)) :
    centered X U = 2*((X ∩ U).card:ℝ) - X.card := by
  have e (i) : spin i U = 2*(if i ∈ U then 1 else (0:ℝ))-1 := by
    unfold spin
    split <;> norm_num
  simp only [centered,e,sum_sub_distrib,← Finset.mul_sum,← sum_filter,filter_mem_eq_inter,
    sum_const,nsmul_eq_mul,mul_one]

theorem covariance {X Y : Finset (Fin N)} (h : X ⊆ Y) :
    ∑ U, centered X U * centered Y U = (2:ℝ)^N*X.card := by
  simp only [centered,Finset.sum_mul]
  simp only [Finset.mul_sum]
  rw [sum_comm]
  calc
    _ = ∑ _i ∈ X, (2:ℝ)^N := by
      apply sum_congr rfl
      intro i hi
      rw [sum_comm]
      simp_rw [spin_cov]
      simp [h hi]
    _ = _ := by rw [sum_const,nsmul_eq_mul,mul_comm]

def deviation (X U : Finset (Fin N)) :=
  score N U.card - score X.card (X ∩ U).card

def variance (N k : ℕ) := 2*(1 - sqrt k / sqrt N)

theorem deviation_eq (X U : Finset (Fin N)) :
    deviation X U = centered univ U / sqrt N - centered X U / sqrt X.card := by
  simp [centered_eq,deviation,score]

theorem noise_square {X : Finset (Fin N)} (pos : 0 < X.card) :
    ∑ U, deviation X U ^ 2 = (2:ℝ)^N*variance N X.card := by
  have c : X.card ≤ N := (card_le_univ _).trans_eq (Fintype.card_fin _)
  have a : 0 < (X.card:ℝ) := by exact_mod_cast pos
  have b : 0 < (N:ℝ) := by exact_mod_cast pos.trans_le c
  have h := covariance (subset_univ X)
  have t := covariance (Subset.refl (univ : Finset (Fin N)))
  rw [card_univ,Fintype.card_fin] at t
  have f (U) : deviation X U ^ 2 =
      centered univ U * centered univ U / (N:ℝ) +
      centered X U * centered X U / (X.card:ℝ) -
      2 * (centered X U * centered univ U) / (sqrt X.card*sqrt N) := by
    rw [deviation_eq,sub_sq,div_pow,div_pow,Real.sq_sqrt a.le,Real.sq_sqrt b.le]
    ring
  have div (f : Finset (Fin N) → ℝ) (x : ℝ) : (∑ U, f U / x) = (∑ U, f U) / x := by
    simp only [div_eq_mul_inv,Finset.sum_mul]
  simp only [f,sum_sub_distrib,sum_add_distrib,div,← Finset.mul_sum,h,t,covariance (Subset.refl X)]
  have sa := Real.sqrt_pos.mpr a
  have sb := Real.sqrt_pos.mpr b
  rw [variance,mul_div_cancel_right₀ _ b.ne',mul_div_cancel_right₀ _ a.ne']
  have q := Real.sq_sqrt a.le
  field_simp
  linarith only [q]

def noisy (X : Finset (Fin N)) (γ : ℝ) := univ.filter fun U => γ < |deviation X U|

theorem noise_bound {X : Finset (Fin N)} (pos : 0 < X.card) {γ : ℝ} (hg : 0 < γ) :
    ((noisy X γ).card : ℝ) ≤ (2:ℝ)^N * variance N X.card / γ^2 := by
  rw [le_div_iff₀ (by positivity),← noise_square pos]
  calc
    _ = ∑ _U ∈ noisy X γ, γ^2 := by rw [sum_const,nsmul_eq_mul]
    _ ≤ ∑ U ∈ noisy X γ, deviation X U ^ 2 := by
      apply sum_le_sum
      intro U h
      rw [← sq_abs (deviation X U)]
      exact pow_le_pow_left₀ hg.le (mem_filter.mp h).2.le _
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _

end
end Patterns.Array
