import PatternAntichains.PairPoisson

/-! The actual two-canonical-solution event implies avoidance of all
retained line and move tests. Charge deletions on the intensity scale
and bound the typical multiplier by the corrected exponential. -/
namespace Patterns.Trial
open Finset Matching Moment Sites Far
open Real (exp)
open scoped Classical
noncomputable section

theorem exp_loss {a b r : ℝ} (ha : 0 ≤ a) (hr : 0 ≤ r) (h : b - a ≤ r) :
    exp (-a) ≤ exp (-b) + r := by
  have low := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (a-b)) (Real.exp_pos (-a)).le
  rw [← Real.exp_add,show a-b + -a = -b by ring] at low
  have up := (mul_le_mul_of_nonneg_right h (Real.exp_pos (-a)).le).trans
    (mul_le_of_le_one_right hr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ha)))
  linarith only [low,up]

variable {C V : Type} [Fintype C] [Fintype V] [DecidableEq C] [DecidableEq V] {D : ℕ}
variable (A : Experiment C V D) (g : Graph C V) (x u : Draw (C × V) D)

omit [DecidableEq C] [DecidableEq V] in
theorem agreements_comm : agreements u x = agreements x u := by
  simp only [agreements,eq_comm (a := u.1 _) (b := x.1 _),eq_comm (a := u.2 _) (b := x.2 _)]

theorem Model.pairSieve_upper :
    conditional A.tables (edgeSet g) (space (edgeSet g) D) A.p (assignment x) (assignment u) ≤
      A.pairSieve g x u / A.p^(forced g x u).card := by
  refine (A.conditional_le g x u (fun t => ∀ b ∈ A.pairTests g x u ∪
    (A.pairMoves g x u).image (pairExtra g x u), ¬ b ⊆ t) ?_).trans_eq ?_
  · intro t hx hu s hs
    rcases mem_union.mp hs with hl|hc
    · rcases mem_union.mp hl with hl|hl
      · obtain ⟨k,hk,rfl⟩ := mem_image.mp hl
        exact ((A.stable_iff g x t).mp (A.stable_of_canon g t hx)).2.2 k (mem_filter.mp hk).1
      · obtain ⟨k,hk,rfl⟩ := mem_image.mp hl
        exact ((A.stable_iff g u t).mp (A.stable_of_canon g t hu)).2.2 k (mem_filter.mp hk).1
    · obtain ⟨c,hcm,rfl⟩ := mem_image.mp hc
      rcases c with c|c
      · exact ((A.canon_iff g x t).mp hx).2 c (mem_filter.mp (inl_mem_disjSum.mp hcm)).1
      · exact ((A.canon_iff g u t).mp hu).2 c (mem_filter.mp (inr_mem_disjSum.mp hcm)).1
  apply congrArg (fun r : ℝ => r / A.p^(forced g x u).card)
  unfold Model.pairSieve sieve
  apply sum_congr _ (fun _ _ => rfl)
  ext t
  simp only [mem_filter]

def Model.pairError (k : ℝ) := 2 * A.lossBound k + A.moveError 2

omit [DecidableEq C] [DecidableEq V] in
theorem Model.pairError_nonneg {k} (hk : 0 ≤ k) : 0 ≤ A.pairError k :=
  add_nonneg (mul_nonneg (by norm_num) (A.lossBound_nonneg hk)) (A.moveError_nonneg _)

theorem Model.pairSieve_le {k} (hk : agreements x u ≤ k) :
    A.pairSieve g x u ≤ A.paired g x u *
      (exp (-(A.mu g x + A.mu g u)) + A.pairError k) := by
  have kp : 0 ≤ k := le_trans (by unfold agreements; positivity) hk
  have loss := exp_loss (b := A.mu g x + A.mu g u)
    (add_nonneg (A.survivingMean_nonneg g x u) (A.survivingMean_nonneg g u x))
    (mul_nonneg (show (0 : ℝ) ≤ 2 by norm_num) (A.lossBound_nonneg kp)) (by
      rw [add_sub_add_comm,two_mul]
      exact add_le_add (A.mean_loss g x u hk)
        (A.mean_loss g u x ((agreements_comm x u).le.trans hk)))
  have pos : 0 ≤ A.paired g x u := by
    rw [A.paired_sieve]
    exact sieve_nonneg A.pos.le A.lt.le _ _ _
  have upper := sub_le_iff_le_add'.mp (abs_le.mp (A.pair_poisson g x u)).2
  apply upper.trans
  rw [← mul_add,Model.pairError,← add_assoc]
  exact mul_le_mul_of_nonneg_left (add_le_add loss le_rfl) pos

/-- Pointwise Step 7. The two intensities in the conclusion are for
the full original move families. -/
theorem Model.corrected_ratio (hd : 3 ≤ Fintype.card C) (h : few g x u)
    {k} (hk : agreements x u ≤ k) :
    A.ratio (edgeSet g) x u ≤ A.lineFactor *
      (exp (-(A.mu g x + A.mu g u)) + A.pairError k) := by
  have kp : 0 ≤ k := le_trans (by unfold agreements; positivity) hk
  have pos := mul_pos (A.base_pos (assignment x)) (A.base_pos (assignment u))
  have up := (A.pairSieve_upper g x u).trans
    (div_le_div_of_nonneg_right (A.pairSieve_le g x u hk) (pow_pos A.pos _).le)
  refine (div_le_div_of_nonneg_right up pos.le).trans ?_
  rw [mul_div_right_comm,mul_div_right_comm]
  exact mul_le_mul_of_nonneg_right (A.paired_ratio g x u hd h)
    (add_nonneg (Real.exp_pos _).le (A.pairError_nonneg kp))

def Model.corrected (m : ℝ) (w : Outcome C V (Fin D)) :=
  A.lineFactor * (exp (-(A.mu w.2 (regroup w).2.1 + A.mu w.2 (regroup w).2.2)) +
    A.pairError (2*m))

theorem Model.corrected_nonneg {m} (hm : 0 ≤ m) (w : Outcome C V (Fin D)) :
    0 ≤ A.corrected m w :=
  mul_nonneg A.lineFactor_pos.le (add_nonneg (Real.exp_pos _).le
    (A.pairError_nonneg (mul_nonneg (by norm_num) hm)))

theorem Model.typical_corrected (hd : 3 ≤ Fintype.card C) (w : Outcome C V (Fin D))
    {m} (hm : (project w).1 ∈ moderate C V m) (h : ¬ badThree (project w)) :
    A.multiplier w ≤ A.corrected m w := by
  apply A.corrected_ratio w.2 (regroup w).2.1 (regroup w).2.2 hd h
  rw [two_mul]
  exact add_le_add (mem_filter.mp hm).2.2 (mem_filter.mp hm).2.1

end
end Patterns.Trial
