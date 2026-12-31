import PatternAntichains.DoubleProbability

/-! Exact conditional mean of the successful double moves, and the
first-moment estimate obtained by charging all of them. -/
namespace Patterns.Trial
open Finset Matching Moment Sites Far
open scoped Classical
noncomputable section

variable {D : ℕ}
def above (s : Finset (Fin D)) (a : ℕ) := s.filter fun b => a < b.val

theorem right_split (s : Finset (Fin D)) (x : Fin D) (r t : ℝ) :
    (∑ b : Fin D, if b ∈ s ∧ b ≠ x then (if b < x then r else t) else 0) =
      (below s x.val).card * r + (above s x.val).card * t := by
  rw [below,above,← nsmul_eq_mul,← nsmul_eq_mul,← sum_const,← sum_const,
    sum_filter,sum_filter,← sum_add_distrib,← univ_inter s,← filter_mem_eq_inter,sum_filter]
  apply sum_congr rfl
  intro b _
  by_cases h : b ∈ s
  · rcases lt_trichotomy b x with l|l|l
    · simp [h,l,l.ne,l.not_gt]
    · simp [l]
    · simp [h,l,l.ne',l.not_gt]
  · simp [h]

variable {C V : Type} [Fintype C] [Fintype V] [DecidableEq C] [DecidableEq V]
variable (A : Experiment C V D) (g : Graph C V) (x : Draw (C × V) D)

/-- The expression μ(ω) from the first moment calculation. -/
def Model.mu := A.p * ∑ e ∈ edgeSet g,
    ((below (A.left.labels e.1) (x.1 e.1).val).card : ℝ) * A.rMinus *
      ((below (A.right.labels e.2) (x.2 e.2).val).card * A.rMinus +
       (above (A.right.labels e.2) (x.2 e.2).val).card * A.rPlus)

theorem Model.sum_rates : (∑ c ∈ A.moves g x, A.moveRate x c) = A.mu g x := by
  rw [Model.moves,sum_filter,sum_product,Model.mu,mul_sum]
  apply sum_congr rfl
  intro e _
  rw [Fintype.sum_prod_type]
  let s := A.left.labels e.1
  let r := A.right.labels e.2
  let v := (below r (x.2 e.2).val).card * A.rMinus + (above r (x.2 e.2).val).card * A.rPlus
  have eq (a : Fin D) :
      (∑ b : Fin D, if a ∈ s ∧ a < x.1 e.1 ∧ b ∈ r ∧ b ≠ x.2 e.2 then
        A.moveRate x (e,a,b) else 0) =
        if a ∈ below s (x.1 e.1).val then A.p * A.rMinus * v else 0 := by
    by_cases ha : a ∈ s ∧ a < x.1 e.1
    · rw [if_pos (show a ∈ below s (x.1 e.1).val from mem_filter.mpr ha)]
      unfold v
      rw [← right_split,mul_sum]
      apply sum_congr rfl
      intro b _
      simp only [ha.1,ha.2,true_and,Model.moveRate]
      split <;> simp
    · have out : a ∉ below s (x.1 e.1).val := fun h => ha (mem_filter.mp h)
      rw [if_neg out]
      exact sum_eq_zero fun _ _ => if_neg (fun h => ha ⟨h.1,h.2.1⟩)
  rw [sum_congr rfl (fun a _ => eq a),← sum_filter,filter_mem_eq_inter,univ_inter,
    sum_const,nsmul_eq_mul]
  unfold v r s
  ring

def Model.stableWeight :=
  ∑ t ∈ (space (edgeSet g) D).powerset with A.stable g t (assignment x),
    siteWeight (space (edgeSet g) D) A.p t

theorem Model.stableWeight_eq : A.stableWeight g x = A.M₁ * A.drawWeight x := by
  rw [Model.stableWeight,A.stable_mass,A.draw_eq]
  split
  · exact (mul_div_cancel₀ _ A.M₁_pos.ne').symm
  · rw [mul_zero]

def Model.hitWeight :=
  ∑ t ∈ (space (edgeSet g) D).powerset with A.stable g t (assignment x),
    siteWeight (space (edgeSet g) D) A.p t *
      ((A.moves g x).filter fun c => A.succeeds g x c t).card

theorem Model.hitWeight_eq : A.hitWeight g x = A.stableWeight g x * A.mu g x := by
  by_cases hv : A.valid x
  · rw [Model.hitWeight,← A.sum_rates,mul_sum]
    simp_rw [← sum_boole, mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro c hc
    refine Eq.trans ?_ (A.double_mass g x c hv hc)
    rw [sum_filter,sum_filter]
    apply sum_congr rfl
    intro t _
    by_cases a : A.stable g t (assignment x) <;> by_cases b : A.succeeds g x c t <;> simp [a,b]
  · have no (t) : ¬ A.stable g t (assignment x) := fun h => hv ((A.stable_iff g x t).mp h).1
    simp [Model.hitWeight, Model.stableWeight, no]

theorem Model.conditional_mean (hv : A.valid x) :
    A.hitWeight g x / A.stableWeight g x = A.mu g x := by
  have pos : 0 < A.stableWeight g x := by
    rw [Model.stableWeight,A.stable_mass,if_pos hv]
    exact mul_pos (pow_pos A.pos _) (A.base_pos _)
  rw [A.hitWeight_eq,mul_div_cancel_left₀ _ pos.ne']

def Model.canonWeight :=
  ∑ t ∈ (space (edgeSet g) D).powerset with canon A.tables (edgeSet g) t (assignment x),
    siteWeight (space (edgeSet g) D) A.p t

theorem Model.canonical_loss :
    A.stableWeight g x ≤ A.canonWeight g x + A.stableWeight g x * A.mu g x := by
  rw [← A.hitWeight_eq,Model.stableWeight,Model.canonWeight,Model.hitWeight,
    sum_filter,sum_filter,sum_filter,← sum_add_distrib]
  apply sum_le_sum
  intro t ht
  have pos : 0 ≤ siteWeight (space (edgeSet g) D) A.p t :=
    Agreement.mass_nonneg (fun _ _ => ⟨A.pos.le,A.lt.le⟩) ht
  by_cases h : A.stable g t (assignment x)
  · rw [if_pos h, if_pos h]
    split
    · exact le_add_of_nonneg_right (mul_nonneg pos (Nat.cast_nonneg _))
    · next n =>
      have bad : ¬∀ c ∈ A.moves g x, ¬extra g x c ⊆ t :=
        fun k => n ((A.canon_iff g x t).mpr ⟨h,k⟩)
      push Not at bad
      obtain ⟨c,hc,m⟩ := bad
      have hit : ((A.moves g x).filter fun c => A.succeeds g x c t).Nonempty :=
        ⟨c,mem_filter.mpr ⟨hc,(A.succeeds_iff g x c h.1 hc).mpr m⟩⟩
      rw [zero_add]
      exact le_mul_of_one_le_right pos (by exact_mod_cast card_pos.mpr hit)
  · rw [if_neg h,if_neg h,if_neg (fun k => h (A.stable_of_canon g t k)),add_zero]

theorem Model.first_sum :
    A.moment (edgeSet g) 1 = ∑ x : Draw (C × V) D, A.canonWeight g x := by
  simp only [Model.canonWeight,sum_filter,Model.moment,pow_one]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro t _
  rw [number,← sum_boole,mul_sum,assignments,sum_image assignment_injective.injOn]
  apply sum_congr rfl
  intro x _
  split <;> simp

/-- A union bound gives the linear correction. The asymptotic first moment
requires the exponential correction and concentration of μ. -/
theorem Model.first_lower :
    A.M₁ * (1 - ∑ x, A.drawWeight x * A.mu g x) ≤ A.moment (edgeSet g) 1 := by
  rw [A.first_sum,mul_sub,mul_one,sub_le_iff_le_add,mul_sum]
  have total : A.M₁ = ∑ x, A.stableWeight g x := by
    simp_rw [A.stableWeight_eq]
    rw [← mul_sum,A.draw_sum,mul_one]
  conv_lhs => rw [total]
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro x _
  rw [← mul_assoc,← A.stableWeight_eq]
  exact A.canonical_loss g x

end
end Patterns.Trial
