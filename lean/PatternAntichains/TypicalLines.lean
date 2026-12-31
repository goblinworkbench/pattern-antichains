import PatternAntichains.PairedLines

/-! The finite multiplicative error in §6.5, Step 6. This bounds the
contribution before accounting for the prohibitions on double changes. -/
namespace Patterns.Trial
open Finset Matching Moment Sites Far Agreement
open Real (exp sqrt)
open scoped Classical
noncomputable section

variable {C V : Type} [Fintype C] [Fintype V] [DecidableEq C] [DecidableEq V] {D : ℕ}
variable (A : Experiment C V D) (g : Graph C V) (x u : Draw (C × V) D)

theorem Model.paired_base (hd : 3 ≤ Fintype.card C) (h : few g x u) :
    (∏ k ∈ A.keys x u, baseline A.q (A.pickLine g x u k) (A.pickLine g u x k)) =
      (1 - A.q)^((A.keep x u).card + (A.keep u x).card) := by
  have term (k) (hk : k ∈ A.keys x u) :
      baseline A.q (A.pickLine g x u k) (A.pickLine g u x k) =
        (if k ∈ A.keep x u then 1 - A.q else 1) *
        (if k ∈ A.keep u x then 1 - A.q else 1) := by
    by_cases l : k ∈ A.keep x u
    · by_cases r : k ∈ A.keep u x
      · have ne : line g x k ≠ line g u k := by
          intro e
          have m := overlap_two g x u h k
          rw [e,inter_self,line_size] at m
          omega
        simp [baseline,Model.pickLine,l,r,ne,sq]
      · simp [baseline,Model.pickLine,l,r]
    · have r := (mem_union.mp hk).resolve_left l
      simp [baseline,Model.pickLine,l,r]
  rw [prod_congr rfl term,prod_mul_distrib,← prod_filter,← prod_filter,
    filter_mem_eq_inter,filter_mem_eq_inter,
    inter_eq_right.mpr (show A.keep x u ⊆ A.keys x u from subset_union_left),
    inter_eq_right.mpr (show A.keep u x ⊆ A.keys x u from subset_union_right),
    prod_const,prod_const,pow_add]

theorem Model.paired_bounds (hd : 3 ≤ Fintype.card C) (h : few g x u) :
    let b := (1 - A.q)^((A.keep x u).card + (A.keep u x).card)
    b ≤ A.paired g x u / A.p^(forced g x u).card ∧
      A.paired g x u / A.p^(forced g x u).card ≤
        b * exp ((A.keys x u).card * correction A.p A.q) := by
  have t := retained_lines A.pos A.lt A.degree (A.pickLine g x u) (A.pickLine g u x)
    (A.keys x u) (forced_sub g x u) (fun _ hk => A.block_sub g x u hk)
    (fun _ hk => A.block_off g x u hk) (fun _ hk _ hl => A.block_sep g x u hk hl)
    (fun k _ => ⟨A.pick_size g x u k,A.pick_size g u x k⟩)
    (fun _ hk => A.pick_overlap g x u h hk)
  dsimp only
  rw [← A.paired_base g x u hd h]
  exact t

def Model.lineFactor :=
  A.prefactor * exp ((2 * Fintype.card (C × V) * (D : ℕ) : ℕ) * correction A.p A.q)

omit [DecidableEq C] [DecidableEq V] in
theorem Model.lineFactor_pos : 0 < A.lineFactor := mul_pos A.prefactor_pos (Real.exp_pos _)

omit [DecidableEq C] [DecidableEq V] [Fintype V] in
theorem Model.correction_nonneg : 0 ≤ correction A.p A.q :=
  div_nonneg (mul_nonneg (sq_nonneg _)
    (sub_nonneg.mpr (one_le_pow₀ ((one_le_inv₀ A.pos).mpr A.lt.le)))) (sq_nonneg _)

/-- The conditional line product relative to the original baselines.
Only one alternative per draw and vertex was removed. -/
theorem Model.paired_ratio (hd : 3 ≤ Fintype.card C) (h : few g x u) :
    A.paired g x u / A.p^(forced g x u).card /
      (A.base (assignment x) * A.base (assignment u)) ≤ A.lineFactor := by
  have card : (A.keys x u).card ≤ 2 * Fintype.card (C × V) * D := by
    apply (card_le_univ _).trans
    rw [Fintype.card_prod,Fintype.card_sum,Fintype.card_fin,two_mul]
  have count : A.singles (assignment x) + A.singles (assignment u) ≤
      (A.keep x u).card + (A.keep u x).card + 4 * Fintype.card (C × V) := by
    have := A.keep_card x u
    have := A.keep_card u x
    omega
  have loss := power_loss (sub_pos.mpr A.q_lt) (sub_le_self _ A.q_pos.le) le_rfl count
  have corr := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
    (Nat.cast_le (α := ℝ) |>.mpr card) A.correction_nonneg)
  have pos := mul_pos (A.base_pos (assignment x)) (A.base_pos (assignment u))
  apply (div_le_div_of_nonneg_right (A.paired_bounds g x u hd h).2 pos.le).trans
  rw [mul_div_right_comm]
  exact mul_le_mul loss corr (Real.exp_pos _).le A.prefactor_pos.le

theorem Model.typical_lines (hd : 3 ≤ Fintype.card C) (w : Outcome C V (Fin D))
    (h : ¬ badThree (project w)) : A.multiplier w ≤ A.lineFactor := by
  let v := (regroup w).2.1
  let z := (regroup w).2.2
  have pos := mul_pos (A.base_pos (assignment v)) (A.base_pos (assignment z))
  exact (div_le_div_of_nonneg_right (A.paired_upper w.2 v z) pos.le).trans
    (A.paired_ratio w.2 v z hd h)

variable [Nonempty V]

/-- A finite second moment upper bound with no canonicality hypotheses.
The leading factor is M₁². The moments lemma still needs the correction to M². -/
theorem Model.second_lines {δ H : ℝ} (degree : 3 ≤ Fintype.card C)
    (cut : H < 2 * (Fintype.card (C × V) : ℝ))
    (hd : 0 ≤ δ) (hP : ∀ i, A.P.collision i ≤ δ) (hQ : ∀ i, A.Q.collision i ≤ δ)
    (hb : 2*A.beta ≤ 1)
    (hs : slope A.beta ((A.p⁻¹-1)/Fintype.card V) (rate univ A.P.collision) ≤ 3) (m : ℝ) :
    A.average 2 ≤ A.average 1 + A.near H + A.M₁^2 *
      (A.prefactor * discardBound A.P.collision A.Q.collision A.beta A.p⁻¹ H m δ +
       A.lineFactor * sharpBound ((A.p⁻¹-1)/Fintype.card V) m
        (∑ i, A.P.collision i) (∑ i, A.Q.collision i)) := by
  have t := A.second_of_typical cut hd hP hQ hb hs m A.lineFactor_pos.le
    (fun _ => A.lineFactor) (fun _ => A.lineFactor_pos.le)
    (fun w _ _ h => A.typical_lines degree w h)
  simpa only [sub_self,zero_pow (by decide : 2 ≠ 0),mul_zero,sum_const_zero,
    Real.sqrt_zero, add_zero] using t

end
end Patterns.Trial
