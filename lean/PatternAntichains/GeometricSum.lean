import PatternAntichains.Geometric

namespace Patterns.Array
open Finset Marked Encoding
open scoped Classical
noncomputable section

open Filter Topology Trial
open Real (log exp sqrt)
variable {n k m l : ℕ}

variable (S : Steps)

theorem Steps.jump_sum (n : ℕ) : ∑ j ∈ range n, S.jump j = 1-S.q^n := by
  simpa [Steps.jump] using sum_range_sub' (fun i => S.q^i) n

theorem Steps.expand (a : Word l) : bell (S.z (S.bucket a)) =
    S.u + ∑ j ∈ range S.m, if quantile a ≤ S.h j then S.jump j else 0 := by
  have e : ((range S.m).filter fun j => quantile a ≤ S.h j) = Ico (S.bucket a) S.m := by
    ext j
    simp only [mem_filter,mem_range,mem_Ico,S.first,and_comm]
  rw [Steps.z,bell_inverse (pow_pos S.pos _) (pow_le_one₀ S.pos.le S.small),
    ← sum_filter,e,sum_Ico_eq_sub _ (S.last a),S.jump_sum,S.jump_sum,Steps.u]
  ring

def Steps.total (l : ℕ) := profile univ (fun a : Word l => S.z (S.bucket a))

theorem Steps.expand_total (l : ℕ) :
    S.total l = S.u + ∑ j ∈ range S.m,
      (bottomPart l (S.h j)).card * (1/2:ℝ)^l * S.jump j := by
  change (∑ a : Word l, (1/2:ℝ)^l * bell (S.z (S.bucket a))) = _
  simp_rw [S.expand,mul_add,Finset.mul_sum]
  rw [sum_add_distrib,sum_comm,sum_const,nsmul_eq_mul,← mul_assoc,card_univ,
    Fintype.card_finset,Fintype.card_fin,Nat.cast_pow,Nat.cast_ofNat,← mul_pow]
  norm_num
  apply sum_congr rfl
  intro j _
  simp only [← sum_filter,sum_const,nsmul_eq_mul,bottomPart,mul_assoc]

theorem Steps.step_weight {j : ℕ} (h : j < S.m) :
    S.h j * S.jump j = S.u*(1-S.q) := by
  rw [Steps.jump,pow_succ,← mul_one_sub,← mul_assoc,Steps.h,← pow_add,Nat.sub_add_cancel h.le]
  rfl

def Steps.value := S.u * (1 + S.m*(1-S.q))

theorem Steps.rounding (l : ℕ) :
    S.value - (1/2:ℝ)^l ≤ S.total l := by
  have e : (∑ j ∈ range S.m, (S.h j - (1/2:ℝ)^l) * S.jump j) =
      S.m*(S.u*(1-S.q)) - (1/2:ℝ)^l * (1-S.u) := by
    simp only [sub_mul,sum_sub_distrib,← Finset.mul_sum,S.jump_sum]
    rw [sum_congr rfl (fun j hj => S.step_weight (mem_range.mp hj)),sum_const,
      nsmul_eq_mul,card_range,Steps.u]
  rw [S.expand_total]
  apply le_trans (b := S.u + ∑ j ∈ range S.m, (S.h j - (1/2:ℝ)^l)*S.jump j)
  · rw [e,Steps.value]
    linarith [mul_nonneg (by positivity : 0 ≤ (1/2:ℝ)^l) S.upos.le]
  apply add_le_add le_rfl (sum_le_sum ?_)
  intro j _
  exact mul_le_mul_of_nonneg_right (bottom_weights l (S.hpos j).le (S.hle j)).1
    (sub_nonneg.mpr (pow_le_pow_of_le_one S.pos.le S.small (by omega)))

end
end Patterns.Array
