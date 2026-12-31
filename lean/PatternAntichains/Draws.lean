import PatternAntichains.SharpWeight

/-! Full label draws and the replacement step. The multiplier may depend
on the complete assignments and the graph, not just the agreement sets. -/
namespace Patterns.Far
open Finset Matching Agreement
open scoped Classical
noncomputable section

structure LabelLaw (I A : Type*) [Fintype A] where
  w : I → A → ℝ
  pos : ∀ i a, 0 ≤ w i a
  total : ∀ i, ∑ a, w i a = 1

namespace LabelLaw
variable {I A : Type*} [Fintype A] (P : LabelLaw I A)

def collision (i : I) := ∑ a, P.w i a ^ 2

theorem collision_bounds (i : I) : 0 ≤ P.collision i ∧ P.collision i ≤ 1 := by
  refine ⟨sum_nonneg (fun _ _ => sq_nonneg _), ?_⟩
  apply le_trans _ (P.total i).le
  apply sum_le_sum
  intro a _
  have h : P.w i a ≤ 1 := (single_le_sum (f := P.w i) (fun b _ => P.pos i b)
    (mem_univ a)).trans_eq (P.total i)
  exact pow_le_of_le_one (P.pos i a) h (by decide)

variable [Fintype I]

def pairWeight (x : I → A × A) := ∏ i, P.w i (x i).1 * P.w i (x i).2

theorem pair_nonneg (x : I → A × A) : 0 ≤ P.pairWeight x :=
  prod_nonneg fun i _ => mul_nonneg (P.pos i _) (P.pos i _)

end LabelLaw

variable {C V A : Type*} [Fintype C] [DecidableEq C] [Fintype V] [DecidableEq V]
variable [Fintype A] [DecidableEq A]

/-- Paired draws at all right vertices, then at all left vertices, then the graph. -/
abbrev Outcome (C V A : Type*) :=
  ((C × V → A × A) × (C × V → A × A)) × Graph C V

def agreement (x : C × V → A × A) := univ.filter fun i => (x i).1 = (x i).2

def project (x : Outcome C V A) : Sample C V :=
  ((agreement x.1.1, agreement x.1.2), x.2)

variable (P Q : LabelLaw (C × V) A)

def fullWeight (x : Outcome C V A) :=
  Q.pairWeight x.1.1 * P.pairWeight x.1.2 * prob x.2

omit [DecidableEq C] [DecidableEq A] in
theorem full_nonneg (x : Outcome C V A) : 0 ≤ fullWeight P Q x :=
  mul_nonneg (mul_nonneg (Q.pair_nonneg x.1.1) (P.pair_nonneg x.1.2)) (prob_nonneg _)

/-- Sum over all full-label realizations of a given graph and pair of
agreement sets. This removes any independence assumption about the multiplier. -/
theorem project_mass (e : Sample C V) :
    (∑ x : Outcome C V A with project x = e, fullWeight P Q x) =
      joint P.collision Q.collision e := by
  classical
  rcases e with ⟨⟨r,l⟩,g⟩
  let S := univ.filter fun x : C × V → A × A => agreement x = r
  let T := univ.filter fun x : C × V → A × A => agreement x = l
  have se : (univ.filter fun x : Outcome C V A => project x = ((r,l),g)) =
      (S ×ˢ T) ×ˢ {g} := by
    ext x
    simp only [project, S, T, mem_product, mem_singleton, mem_filter, mem_univ, true_and, Prod.mk.injEq]
  have sq : ∑ x ∈ S, Q.pairWeight x = mass univ Q.collision r := collision_law Q.w Q.total r
  have sp : ∑ x ∈ T, P.pairWeight x = mass univ P.collision l := collision_law P.w P.total l
  rw [se, sum_product, sum_product]
  simp only [sum_singleton, fullWeight, ← sum_mul, ← mul_sum, sp, sq, joint, law]

/-- Exact change of variables, restricted to any event of graph and agreement sets. -/
theorem project_sum (E : Finset (Sample C V)) (F : Sample C V → ℝ) :
    (∑ x : Outcome C V A with project x ∈ E, fullWeight P Q x * F (project x)) =
      ∑ e ∈ E, joint P.collision Q.collision e * F e := by
  classical
  let S := univ.filter fun x : Outcome C V A => project x ∈ E
  rw [← sum_fiberwise_of_maps_to (s := S) (t := E) (g := project)
    (fun x hx => (mem_filter.mp hx).2)]
  apply sum_congr rfl
  intro e he
  have h : S.filter (fun x => project x = e) =
      univ.filter (fun x : Outcome C V A => project x = e) := by
    ext x
    by_cases k : project x = e <;> simp [S, k, he]
  rw [h, ← project_mass P Q e, sum_mul]
  exact sum_congr rfl fun x hx => by rw [(mem_filter.mp hx).2]

theorem full_sum : (∑ x, fullWeight P Q x) = 1 := by
  classical
  simpa [joint_sum] using project_sum P Q univ (fun _ => 1)

variable [Nonempty V]

/-- Step 8. Replace an arbitrary full-label statistic by a nonnegative
constant at a cost controlled by its unweighted mean square error. In the
paper the statistic is exp(−μ−μ') and a = exp(−3α/4). -/
theorem replace_moderate {a y : ℝ} (ha : 0 ≤ a) (hy : 1 ≤ y) (m : ℝ)
    (f : Outcome C V A → ℝ) :
    (∑ x : Outcome C V A with project x ∈ moderate C V m ×ˢ (univ : Finset (Graph C V)),
       fullWeight P Q x * (rough 0 y (project x) * f x)) ≤
      a * sharpBound ((y-1)/Fintype.card V) m (∑ i, P.collision i) (∑ i, Q.collision i) +
      Real.sqrt (moderateBound 0 y (Fintype.card V) m *
        ∑ x, fullWeight P Q x * (f x - a)^2) := by
  classical
  let E := moderate C V m ×ˢ (univ : Finset (Graph C V))
  let S := univ.filter fun x : Outcome C V A => project x ∈ E
  let w := fullWeight P Q
  let u := fun x : Outcome C V A => rough 0 y (project x)
  have first : (∑ x ∈ S, w x * u x) ≤
      sharpBound ((y-1)/Fintype.card V) m (∑ i, P.collision i) (∑ i, Q.collision i) :=
    (project_sum P Q E (rough 0 y)).trans_le
      (sharp_graph P.collision_bounds Q.collision_bounds hy m)
  have second : (∑ x ∈ S, w x * (u x)^2) ≤ moderateBound 0 y (Fintype.card V) m :=
    (project_sum P Q E (fun e => (rough 0 y e)^2)).trans_le
      (moderate_square P.collision_bounds Q.collision_bounds (le_refl 0) hy m)
  have err := weighted_cs S w u (fun x => f x - a) (fun x _ => full_nonneg P Q x)
  have pos (x) : 0 ≤ w x * (f x - a)^2 := mul_nonneg (full_nonneg P Q _) (sq_nonneg _)
  have total := sum_le_sum_of_subset_of_nonneg (subset_univ S) (fun x _ _ => pos x)
  refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left first ha)
    (Real.le_sqrt_of_sq_le (err.trans (mul_le_mul second total
      (sum_nonneg fun x _ => pos x) (Real.exp_pos _).le))))
  rw [mul_sum, ← sum_add_distrib]
  apply le_of_eq
  apply sum_congr rfl
  intro x _
  change w x * (u x * f x) = _
  ring

end
end Patterns.Far
