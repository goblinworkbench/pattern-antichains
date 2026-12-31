import PatternAntichains.LabelWeights

/-! A finite variance bound by expansion over pairs of summands.
Only a bound on the number of possible nonzero covariances is needed. -/
namespace Patterns.Trial
open Finset
open scoped Classical
noncomputable section

variable {Ω I : Type} [Fintype Ω]

def avg (w : Ω → ℝ) (f : Ω → ℝ) := ∑ x, w x * f x

theorem avg_sum (w : Ω → ℝ) (s : Finset I) (f : I → Ω → ℝ) :
    avg w (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, avg w (f i) := by
  simp only [avg,mul_sum]
  rw [sum_comm]

theorem avg_bounds {w : Ω → ℝ} (hw : ∀ x, 0 ≤ w x) (hn : ∑ x, w x = 1)
    {f : Ω → ℝ} {b : ℝ} (hf : ∀ x, 0 ≤ f x ∧ f x ≤ b) :
    0 ≤ avg w f ∧ avg w f ≤ b := by
  refine ⟨sum_nonneg (fun x _ => mul_nonneg (hw x) (hf x).1),?_⟩
  refine (sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hf x).2 (hw x)).trans_eq ?_
  rw [← sum_mul,hn,one_mul]

theorem avg_centered {w : Ω → ℝ} (hn : ∑ x, w x = 1) (f : Ω → ℝ) (t : ℝ) :
    avg w (fun x => (f x - t)^2) =
      (avg w (fun x => (f x)^2) - (avg w f)^2) + (avg w f - t)^2 := by
  have scale (x) : w x * (2 * f x * t) = 2 * (w x * f x) * t := by ring
  simp only [avg,sub_sq,mul_add,mul_sub,scale,sum_add_distrib,sum_sub_distrib,
    ← sum_mul,← mul_sum,hn]
  ring

theorem local_variance {w : Ω → ℝ} (hw : ∀ x, 0 ≤ w x) (hn : ∑ x, w x = 1)
    (s : Finset I) (f : I → Ω → ℝ) (rel : I → I → Prop) [DecidableRel rel] {n : ℕ} {b : ℝ}
    (bounded : ∀ i ∈ s, ∀ x, 0 ≤ f i x ∧ f i x ≤ b)
    (degree : ∀ i ∈ s, (s.filter (rel i)).card ≤ n)
    (ind : ∀ i ∈ s, ∀ j ∈ s, ¬rel i j →
      avg w (fun x => f i x * f j x) = avg w (f i) * avg w (f j)) (t : ℝ) :
    avg w (fun x => ((∑ i ∈ s, f i x) - t)^2) ≤
      s.card * (n * b^2) + ((∑ i ∈ s, avg w (f i)) - t)^2 := by
  rw [avg_centered hn (fun x => ∑ i ∈ s, f i x),avg_sum w s f]
  refine add_le_add ?_ le_rfl
  have prod (x) : (∑ i ∈ s, f i x)^2 = ∑ i ∈ s, ∑ j ∈ s, f i x * f j x := by
    rw [sq,sum_mul]
    simp only [mul_sum]
  simp_rw [prod,avg_sum w s (fun i x => ∑ j ∈ s, f i x * f j x),
    avg_sum w s (fun j x => f _ x * f j x)]
  rw [sq,sum_mul,← sum_sub_distrib,← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro i hi
  have pos := (avg_bounds hw hn (bounded i hi)).1
  rw [mul_sum,← sum_sub_distrib]
  refine le_trans (b := ∑ j ∈ s, if rel i j then b^2 else 0) (sum_le_sum ?_) ?_
  · intro j hj
    split
    · have hj' := (avg_bounds hw hn (bounded j hj)).1
      apply (sub_le_self _ (mul_nonneg pos hj')).trans
      apply (avg_bounds hw hn _).2
      intro x
      have a := bounded i hi x
      have c := bounded j hj x
      exact ⟨mul_nonneg a.1 c.1,by rw [sq]; exact mul_le_mul a.2 c.2 c.1 (a.1.trans a.2)⟩
    · next h => rw [ind i hi j hj h,sub_self]
  · rw [← sum_filter,sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (degree i hi)) (sq_nonneg _)

variable [Fintype I] [DecidableEq I] {D : ℕ} (P : Far.LabelLaw I (Fin D))

/-- Product weight of a vector of independent labels. -/
def vectorWeight (x : I → Fin D) := ∏ i, P.w i (x i)

theorem vector_product (f : I → Fin D → ℝ) :
    avg (vectorWeight P) (fun x => ∏ i, f i (x i)) =
      ∏ i, avg (P.w i) (f i) := by
  simp only [avg,vectorWeight,← prod_mul_distrib]
  exact (Fintype.prod_sum (fun i a => P.w i a * f i a)).symm

theorem vector_one (i : I) (f : Fin D → ℝ) :
    avg (vectorWeight P) (fun x => f (x i)) = avg (P.w i) f := by
  have m (k : I) : avg (P.w k) (fun a => if k = i then f a else 1) =
      if k = i then avg (P.w i) f else 1 := by
    by_cases e : k = i
    · subst k; simp
    · simp [e,avg,P.total]
  simpa only [m,prod_ite_eq',mem_univ,if_true] using
    vector_product P (fun k a => if k = i then f a else 1)

theorem vector_two {i j : I} (ne : i ≠ j) (f h : Fin D → ℝ) :
    avg (vectorWeight P) (fun x => f (x i) * h (x j)) = avg (P.w i) f * avg (P.w j) h := by
  have m (k : I) : avg (P.w k) (fun a =>
      (if k = i then f a else 1) * (if k = j then h a else 1)) =
      (if k = i then avg (P.w i) f else 1) * (if k = j then avg (P.w j) h else 1) := by
    by_cases e : k = i
    · subst k; simp [ne]
    by_cases d : k = j
    · subst k; simp [ne.symm]
    simp [e,d,avg,P.total]
  simpa only [m,prod_mul_distrib,prod_ite_eq',mem_univ,if_true] using
    vector_product P (fun k a => (if k = i then f a else 1) * (if k = j then h a else 1))

end
end Patterns.Trial
