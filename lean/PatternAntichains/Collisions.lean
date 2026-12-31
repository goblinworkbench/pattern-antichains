import PatternAntichains.Scales

/-! Sharp agreement rates on the actual geometric label laws. Only the
one right hub pays the larger collision cap in the sum. -/
namespace Patterns.Trial
open Finset Filter Topology Far
noncomputable section

variable {I : Type} {D : ℕ}

theorem collision_lower (P : LabelLaw I (Fin D)) (i : I) :
    1 ≤ (D : ℝ) * P.collision i := by
  simpa [LabelLaw.collision,P.total] using
    sum_mul_sq_le_sq_mul_sq univ (fun _ : Fin D => (1 : ℝ)) (P.w i)

theorem Pool.collision_upper (P : Pool I D) {q : ℝ} (hq : 0 ≤ q) (hu : q < 1)
    (i : I) {b : ℝ} (hb : 0 < b) (h : b ≤ (P.labels i).card) :
    (P.law q hu).collision i ≤ ((1-q)^D)⁻¹ / b := by
  let W := P.law q hu
  have tot : ∑ a ∈ P.labels i, W.w i a = 1 := by
    rw [← W.total i]
    exact sum_subset (subset_univ _) fun a _ ha => by simp [W,Pool.law,ha]
  have p : 0 < ((P.labels i).card : ℝ) := hb.trans_le h
  have t := (P.tilt_bounds hq hu i (W.w i) (W.pos i) ((P.labels i).card : ℝ)⁻¹
    (by positivity) (tot.trans (mul_inv_cancel₀ p.ne').symm)).2
  simp only [LabelLaw.collision,sq]
  rw [div_eq_mul_inv]
  refine t.trans (mul_le_mul_of_nonneg_left ?_ (by have := sub_pos.mpr hu; positivity))
  simpa only [one_div] using one_div_le_one_div_of_le hb h

theorem sum_hub_le [Fintype I] [DecidableEq I] (f : I → ℝ) (i : I)
    {b t : ℝ} (hb : 0 ≤ b) (hh : f i ≤ t) (ho : ∀ j, j ≠ i → f j ≤ b) :
    ∑ j, f j ≤ Fintype.card I * b + t := by
  have step : ∑ j, f j ≤ ∑ j, (b + if j = i then t else 0) := by
    apply sum_le_sum
    intro j _
    split
    · subst j
      exact hh.trans (le_add_of_nonneg_left hb)
    · simpa using ho j ‹_›
  simpa [sum_add_distrib] using step

variable {c K a : ℝ} (w : Paper c K)

def Paper.ordinary := w.A.tilt⁻¹ / (w.x-1)

theorem Paper.ordinary_pos : 0 < w.ordinary :=
  div_pos (inv_pos.mpr w.A.tilt_pos) (sub_pos.mpr w.x_gt)

theorem Paper.ordinary_le (hc : 0 < c) : w.ordinary ≤ w.δ := by
  have h : 2 ≤ w.x := by
    rw [w.x_eq]
    linarith [one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := w.k)]
  have := w.A.tilt_pos
  have := w.x_pos
  have := sub_pos.mpr w.x_gt
  unfold Paper.ordinary Paper.δ
  calc
    _ ≤ 2 / w.A.tilt / w.x := by field_simp; linarith
    _ ≤ _ := by gcongr; exact le_add_of_nonneg_right (inv_nonneg.mpr hc.le)

theorem Paper.left_le (i) : w.A.P.collision i ≤ w.ordinary := by
  apply w.A.left.collision_upper w.A.q_pos.le w.A.q_lt i (sub_pos.mpr w.x_gt)
  rw [sub_le_iff_le_add]
  unfold Paper.x; exact_mod_cast w.left i

theorem Paper.right_le (i) (hi : i ≠ w.hub) : w.A.Q.collision i ≤ w.ordinary := by
  apply w.A.right.collision_upper w.A.q_pos.le w.A.q_lt i (sub_pos.mpr w.x_gt)
  rw [sub_le_iff_le_add]
  unfold Paper.x; exact_mod_cast w.right i hi

theorem Paper.caps (hc : 0 < c) :
    0 ≤ w.δ ∧ (∀ i, w.A.P.collision i ≤ w.δ) ∧ (∀ i, w.A.Q.collision i ≤ w.δ) := by
  have b := w.ordinary_le hc
  refine ⟨w.ordinary_pos.le.trans b,fun i => (w.left_le i).trans b,fun i => ?_⟩
  by_cases h : i = w.hub
  · subst i
    refine (w.A.right.collision_upper w.A.q_pos.le w.A.q_lt _
      (mul_pos hc w.x_pos) w.special).trans ?_
    change w.A.tilt⁻¹ / (c*w.x) ≤ (2+c⁻¹)/w.A.tilt/w.x
    have := w.A.tilt_pos
    have := w.x_pos
    field_simp
    linarith
  exact (w.right_le i h).trans b

theorem Paper.totals (hc : 0 < c) :
    (w.T ≤ w.L ∧ w.L ≤ w.h*w.ordinary + w.δ) ∧
    (w.T ≤ w.R ∧ w.R ≤ w.h*w.ordinary + w.δ) := by
  have lo (P : LabelLaw (w.C × w.V) (Fin w.D)) : w.T ≤ ∑ i, P.collision i := by
    rw [Paper.T, div_le_iff₀ w.x_pos,mul_comm,mul_sum]
    simpa [Paper.h,Paper.x] using sum_le_sum (s := univ) (fun i _ => collision_lower P i)
  exact ⟨⟨lo _,sum_hub_le _ w.hub w.ordinary_pos.le ((w.caps hc).2.1 _) (fun i _ => w.left_le i)⟩,
    lo _,sum_hub_le _ w.hub w.ordinary_pos.le ((w.caps hc).2.2 _) w.right_le⟩

theorem Paper.deficit : 0 ≤ w.A.rankDeficit ∧ w.A.rankDeficit ≤ 4*w.h + w.x := by
  have hl (i) : w.x - w.A.left.span i ≤ 2 := by
    have h : w.x ≤ ((w.A.left.labels i).card : ℝ) + 1 := by unfold Paper.x; exact_mod_cast w.left i
    unfold Pool.span
    linarith
  have hr (i) (hi : i ≠ w.hub) : w.x - w.A.right.span i ≤ 2 := by
    have h : w.x ≤ ((w.A.right.labels i).card : ℝ) + 1 := by unfold Paper.x; exact_mod_cast w.right i hi
    unfold Pool.span
    linarith
  have bound := sum_hub_le (fun i => w.x - w.A.right.span i) w.hub (by norm_num : (0:ℝ) ≤ 2)
    (sub_le_self w.x (w.A.right.span_bounds _).1) hr
  unfold Model.rankDeficit
  constructor
  · exact add_nonneg (sum_nonneg fun i _ => sub_nonneg.mpr (w.A.left.span_bounds i).2)
      (sum_nonneg fun i _ => sub_nonneg.mpr (w.A.right.span_bounds i).2)
  refine (add_le_add (sum_le_sum (s := univ) (fun i _ => hl i)) bound).trans_eq ?_
  rw [sum_const,card_univ,nsmul_eq_mul,Paper.h]
  ring

end
end Patterns.Trial
