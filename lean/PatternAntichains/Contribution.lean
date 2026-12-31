import PatternAntichains.Discarded

/-! Finite assembly of the far-pair bound. The site experiment is separate.
Its two canonicality estimates are explicit hypotheses. -/
namespace Patterns.Far
open Finset Matching Agreement
open scoped Classical
open Real (exp sqrt)
noncomputable section

variable {C V A : Type*} [Fintype C] [DecidableEq C] [Fintype V] [Nonempty V]
variable [DecidableEq V] [Fintype A] [DecidableEq A]

def totalAgreements (x : Outcome C V A) : ℝ :=
  (project x).1.2.card + ((project x).1.1.card : ℝ)

/-- Section 6.5, Steps 2–5 and 8, conditional on the site estimates.
F is the canonicality ratio, b exp(βk) its rough bound, and f its nonnegative
typical majorant. The error uses the full, unweighted second moment of f−a.
The left side still has to be multiplied by M₁² for the canonical-pair sum. -/
theorem contribution (P Q : LabelLaw (C × V) A) {δ β y a b : ℝ}
    (hd : 0 ≤ δ) (hP : ∀ i, P.collision i ≤ δ) (hQ : ∀ i, Q.collision i ≤ δ)
    (hb : 0 ≤ β) (hb' : 2*β ≤ 1) (hy : 1 < y)
    (hs : slope β ((y-1)/Fintype.card V) (rate univ P.collision) ≤ 3)
    (H m : ℝ) (ha : 0 ≤ a) (hb0 : 0 ≤ b) (F f : Outcome C V A → ℝ)
    (hf : ∀ x, 0 ≤ f x)
    (coarse : ∀ x, totalAgreements x ≤ H → F x ≤ b * exp (β * totalAgreements x))
    (sharp : ∀ x, totalAgreements x ≤ H → (project x).1 ∈ moderate C V m →
      ¬badThree (project x) → F x ≤ f x) :
    (∑ x : Outcome C V A with totalAgreements x ≤ H,
      fullWeight P Q x * (y ^ edges (project x).1.2 (project x).1.1 x.2 * F x)) ≤
      b * discardBound P.collision Q.collision β y H m δ +
      (a * sharpBound ((y-1)/Fintype.card V) m (∑ i, P.collision i) (∑ i, Q.collision i) +
       sqrt (moderateBound 0 y (Fintype.card V) m *
         ∑ x, fullWeight P Q x * (f x - a)^2)) := by
  let D := discarded C V H m
  let S := univ.filter fun x : Outcome C V A => totalAgreements x ≤ H
  let U := fun x : Outcome C V A => y ^ edges (project x).1.2 (project x).1.1 x.2
  let w := fullWeight P Q
  let v := fun x => w x * (U x * F x)
  have hU (x) : 0 ≤ U x := pow_nonneg (zero_le_one.trans hy.le) _
  have hw (x) : 0 ≤ w x := full_nonneg P Q x
  rw [← sum_filter_add_sum_filter_not S (fun x => project x ∈ D) v]
  refine add_le_add (le_trans ?_ (mul_le_mul_of_nonneg_left
    (discarded_full P Q hd hP hQ hb hb' hy hs H m) hb0))
    (le_trans ?_ (replace_moderate P Q ha hy.le m f))
  · have eq : S.filter (fun x => project x ∈ D) =
        univ.filter (fun x : Outcome C V A => project x ∈ discarded C V H m) := by
      ext x
      simp only [S, D, discarded, totalAgreements, mem_filter, mem_univ, true_and]
      tauto
    rw [eq, mul_sum]
    apply sum_le_sum
    intro x hx
    have h := coarse x (mem_filter.mp (mem_filter.mp hx).2).2.1
    apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h (hU x)) (hw x)).trans
    apply le_of_eq
    change w x * (U x * (b * exp (β * totalAgreements x))) =
      b * (w x * (exp (β * totalAgreements x) * U x))
    ring
  · let T := univ.filter fun x : Outcome C V A =>
      project x ∈ moderate C V m ×ˢ (univ : Finset (Graph C V))
    have info (x) (hx : x ∈ S.filter fun x => project x ∉ D) :
        x ∈ T ∧ F x ≤ f x := by
      obtain ⟨hx, hD⟩ := mem_filter.mp hx
      have hk := (mem_filter.mp hx).2
      have good : (project x).1 ∈ moderate C V m ∧ ¬ badThree (project x) := by
        by_contra! h
        apply hD
        exact mem_filter.mpr ⟨mem_univ _, hk, or_iff_not_imp_left.mpr (fun h' => h (not_not.mp h'))⟩
      exact ⟨mem_filter.mpr ⟨mem_univ _, mem_product.mpr ⟨good.1, mem_univ _⟩⟩,
        sharp x hk good.1 good.2⟩
    have h0 (x : Outcome C V A) : rough 0 y (project x) = U x := by
      simp [rough, U, project]
    simp_rw [h0]
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg
      (fun x hx => (info x hx).1) (fun x _ _ => mul_nonneg (hw x) (mul_nonneg (hU x) (hf x))))
    exact sum_le_sum fun x hx => mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (info x hx).2 (hU x)) (hw x)

end
end Patterns.Far
