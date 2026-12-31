import PatternAntichains.MeanVariance

/-! Compare the geometric tilt with uniform ranks on each actual label
set. Only the cardinality matters, including at an exceptional vertex. -/
namespace Patterns.Trial
open Finset
open scoped Classical
noncomputable section

variable {D : ℕ}

/-- Every unordered pair supplies one lower rank and one upper rank. -/
theorem rank_sums (s : Finset (Fin D)) :
    (∑ a ∈ s, ((below s a.val).card : ℝ)) = s.card * ((s.card : ℝ) - 1) / 2 ∧
    (∑ a ∈ s, ((above s a.val).card : ℝ)) = s.card * ((s.card : ℝ) - 1) / 2 := by
  have swap : (∑ a ∈ s, (below s a.val).card) = ∑ a ∈ s, (above s a.val).card := by
    simp only [below,above,card_filter]
    rw [sum_comm]
  have eq : (∑ a ∈ s, ((below s a.val).card : ℝ)) = ∑ a ∈ s, ((above s a.val).card : ℝ) := by
    exact_mod_cast swap
  have term (a) (ha : a ∈ s) :
      ((below s a.val).card : ℝ) + (above s a.val).card = (s.card : ℝ) - 1 := by
    have dis : Disjoint (below s a.val) (above s a.val) := by
      exact disjoint_left.mpr fun _ h k => (mem_filter.mp h).2.not_gt (mem_filter.mp k).2
    have u : below s a.val ∪ above s a.val = s.erase a := by
      ext b
      simp only [mem_union,below,above,mem_filter,mem_erase]
      rcases lt_trichotomy b a with h|h|h
      · simp [h,h.ne,h.not_gt]
      · simp [h]
      · simp [h,h.ne',h.not_gt]
    rw [← Nat.cast_add,← card_union_of_disjoint dis,u,eq_sub_iff_add_eq,
      ← Nat.cast_add_one,card_erase_add_one ha]
  have total := sum_congr rfl term
  rw [sum_add_distrib,sum_const,nsmul_eq_mul] at total
  constructor <;> linarith only [total,eq]

variable {I : Type} (P : Pool I D) {q : ℝ}

/-- Multiplicative bounds, also for singleton availability sets. -/
theorem Pool.tilt_bounds (hq : 0 ≤ q) (hq' : q < 1) (i : I)
    (f : Fin D → ℝ) (hf : ∀ a, 0 ≤ f a) (b : ℝ) (hb : 0 ≤ b)
    (mean : (∑ a ∈ P.labels i, f a) = (P.labels i).card * b) :
    (1-q)^D * b ≤ avg ((P.law q hq').w i) f ∧
    avg ((P.law q hq').w i) f ≤ ((1-q)^D)⁻¹ * b := by
  let s := P.labels i
  let w := fun a : Fin D => (1-q)^(below s a.val).card
  let r := (1-q)^D
  have hr : 0 < r := pow_pos (sub_pos.mpr hq') _
  have low (a : Fin D) : r ≤ w a :=
    pow_le_pow_of_le_one (sub_nonneg.mpr hq'.le) (sub_le_self 1 hq)
      ((card_le_univ _).trans_eq (Fintype.card_fin D))
  have high (a : Fin D) : w a ≤ 1 :=
    pow_le_one₀ (sub_nonneg.mpr hq'.le) (sub_le_self 1 hq)
  have eq : avg ((P.law q hq').w i) f = (∑ a ∈ s, w a * f a) / P.total q i := by
    rw [avg,div_eq_mul_inv,sum_mul]
    conv_rhs => rw [show s = univ.filter (· ∈ P.labels i) by simp [s],sum_filter]
    apply sum_congr rfl
    intro a _
    by_cases h : a ∈ P.labels i
    · simp only [Pool.law,h,if_true,w,s,div_eq_mul_inv]
      ring
    · simp [Pool.law,h]
  have rlo : (s.card : ℝ) * r ≤ P.total q i := by
    simpa only [sum_const,nsmul_eq_mul] using sum_le_sum (s := s) (fun a _ => low a)
  have rhi : P.total q i ≤ (s.card : ℝ) := by
    simpa only [sum_const,nsmul_eq_mul,mul_one] using sum_le_sum (s := s) (fun a _ => high a)
  rw [eq,le_div_iff₀ (P.total_pos q hq' i),div_le_iff₀ (P.total_pos q hq' i)]
  constructor
  · refine (mul_le_mul_of_nonneg_left rhi (mul_nonneg hr.le hb)).trans ?_
    calc
      r * b * (s.card : ℝ) = ∑ a ∈ s, r * f a := by rw [← mul_sum,mean]; unfold s; ring
      _ ≤ _ := sum_le_sum fun a _ => mul_le_mul_of_nonneg_right (low a) (hf a)
  · apply le_trans _ (mul_le_mul_of_nonneg_left rlo (mul_nonneg (inv_nonneg.mpr hr.le) hb))
    calc
      _ ≤ ∑ a ∈ s, f a := sum_le_sum fun a _ => mul_le_of_le_one_left (hf a) (high a)
      _ = r⁻¹ * b * ((s.card : ℝ) * r) := by
        rw [mean]
        change (s.card : ℝ) * b = _
        field_simp

def Pool.span (i : I) := ((P.labels i).card : ℝ) - 1

theorem Pool.span_bounds (i : I) : 0 ≤ P.span i ∧ P.span i ≤ D := by
  unfold Pool.span
  exact ⟨sub_nonneg.mpr (by exact_mod_cast card_pos.mpr (P.exists_label i)),
    (sub_le_self _ zero_le_one).trans
      (Nat.cast_le.mpr ((card_le_univ _).trans_eq (Fintype.card_fin D)))⟩

variable {C V : Type} [Fintype C] (A : Experiment C V D)

def Model.rankScale := (A.p * A.rMinus / 2) * ((A.rMinus + A.rPlus) / 2)

def Model.tilt := (1 - A.q)^D

theorem Model.rankScale_nonneg : 0 ≤ A.rankScale := by
  have hp := A.pos
  have hr := A.residual_bounds.1
  have ht := hr.trans A.residual_bounds.2
  unfold Model.rankScale
  positivity

theorem Model.tilt_pos : 0 < A.tilt := pow_pos (sub_pos.mpr A.q_lt) _

theorem Model.edgeAverage_bounds (e : (C × V) × (C × V)) :
    A.tilt^2 * A.rankScale * (A.left.span e.1 * A.right.span e.2) ≤ A.edgeAverage e ∧
    A.edgeAverage e ≤ (A.tilt⁻¹)^2 * A.rankScale * (D : ℝ)^2 := by
  have hp := A.pos
  have hr := A.residual_bounds.1
  have ht := hr.trans A.residual_bounds.2
  have hu := A.tilt_pos
  have hl := (A.left.span_bounds e.1).1
  have hv := (A.right.span_bounds e.2).1
  let L := A.p * A.rMinus / 2 * A.left.span e.1
  let R := (A.rMinus + A.rPlus) / 2 * A.right.span e.2
  have l : A.tilt * L ≤ avg (A.P.w e.1) (A.leftTerm e.1) ∧
      avg (A.P.w e.1) (A.leftTerm e.1) ≤ A.tilt⁻¹ * L := by
    refine A.left.tilt_bounds A.q_pos.le A.q_lt e.1 (A.leftTerm e.1)
      (fun a => by unfold Model.leftTerm; positivity) L (by unfold L; positivity) ?_
    simp only [Model.leftTerm,← mul_sum,← sum_mul,(rank_sums _).1,L,Pool.span]
    ring
  have r : A.tilt * R ≤ avg (A.Q.w e.2) (A.rightTerm e.2) ∧
      avg (A.Q.w e.2) (A.rightTerm e.2) ≤ A.tilt⁻¹ * R := by
    refine A.right.tilt_bounds A.q_pos.le A.q_lt e.2 (A.rightTerm e.2)
      (fun a => by unfold Model.rightTerm; positivity) R (by unfold R; positivity) ?_
    simp only [Model.rightTerm,sum_add_distrib,← sum_mul,(rank_sums _).1,
      (rank_sums _).2,R,Pool.span]
    ring
  have lower := mul_le_mul l.1 r.1 (by unfold R; positivity)
    ((show 0 ≤ A.tilt * L by unfold L; positivity).trans l.1)
  have upper := mul_le_mul l.2 r.2 ((show 0 ≤ A.tilt * R by unfold R; positivity).trans r.1)
    (by unfold L; positivity)
  constructor
  · refine le_trans (le_of_eq ?_) lower
    unfold Model.rankScale L R
    ring
  · have m : A.tilt⁻¹ * L * (A.tilt⁻¹ * R) =
        (A.tilt⁻¹)^2 * A.rankScale * (A.left.span e.1 * A.right.span e.2) := by
      unfold Model.rankScale L R
      ring
    apply (upper.trans_eq m).trans
    rw [sq (D : ℝ)]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul (A.left.span_bounds _).2 (A.right.span_bounds _).2 hv (Nat.cast_nonneg _))
      (mul_nonneg (sq_nonneg _) A.rankScale_nonneg)

end
end Patterns.Trial
