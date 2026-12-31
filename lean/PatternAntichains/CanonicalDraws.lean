import PatternAntichains.LabelWeights
import PatternAntichains.EdgeSet
import PatternAntichains.Contribution

/-! A single finite experiment tying the sampled table to both full label
draws. In particular, a missing label has mass zero on both sides. -/
namespace Patterns.Trial
open Finset Matching Moment Sites Far
open scoped Classical
noncomputable section
variable {I C V : Type} {D d : ℕ} [DecidableEq I]

def space (E : Finset (I × I)) (D : ℕ) : Table I I := E ×ˢ (range D ×ˢ range D)

theorem used_sub (E : Finset (I × I)) (x : Draw I D) :
    used E (assignment x).1 (assignment x).2 ⊆ space E D := by
  intro z hz
  obtain ⟨e,he,rfl⟩ := mem_image.mp hz
  exact mem_product.mpr ⟨he,mem_product.mpr ⟨mem_range.mpr (x.1 _).isLt,
    mem_range.mpr (x.2 _).isLt⟩⟩

omit [DecidableEq I] in
theorem space_card (E : Finset (I × I)) : (space E D).card = E.card * D^2 := by
  simp [space,sq]

variable (K : Model I D d) (E : Finset (I × I))

theorem Model.available {t : Table I I} {x : Draw I D}
    (h : canon K.tables E t (assignment x)) : K.valid x := by
  constructor
  · intro i
    obtain ⟨a,ha,e⟩ := mem_image.mp (h.valid.1 i)
    exact Fin.ext e ▸ ha
  · intro i
    obtain ⟨a,ha,e⟩ := mem_image.mp (h.valid.2.1 i)
    exact Fin.ext e ▸ ha

theorem Model.conditional_zero (x u : Draw I D) (h : ¬(K.valid x ∧ K.valid u)) :
    conditional K.tables E (space E D) K.p (assignment x) (assignment u) = 0 := by
  unfold conditional
  rw [sum_eq_zero,zero_div]
  intro t ht
  have ht' := (mem_filter.mp ht).2.2
  exact False.elim (h ⟨K.available E ht'.1,K.available E ht'.2⟩)

variable [Fintype I]

def Model.ratio (x u : Draw I D) :=
  conditional K.tables E (space E D) K.p (assignment x) (assignment u) /
    (K.base (assignment x) * K.base (assignment u))

def Model.jointCanon (x u : Draw I D) :=
  pairMass (space E D).powerset (siteWeight (space E D) K.p) (canon K.tables E)
    (assignment x) (assignment u)

def common (x u : Draw I D) := internal E (assignment x).1 (assignment x).2
    (assignment u).1 (assignment u).2

/-- Step 0 as an identity for every pair, including diagonal and zero-weight pairs. -/
theorem Model.pair_eq (size : E.card = d * Fintype.card I) (x u : Draw I D) :
    K.jointCanon E x u = K.M₁^2 * (K.drawWeight x * K.drawWeight u) *
      K.p⁻¹ ^ (common E x u).card * K.ratio E x u := by
  rw [Model.jointCanon, reweight K.tables E (space E D) K.pos K.M₁_pos K.base
    _ _ (used_sub E x) (used_sub E u) (K.base_pos _) (K.base_pos _), size, Model.ratio]
  by_cases h : K.valid x ∧ K.valid u
  · rw [K.draw_eq,K.draw_eq,if_pos h.1,if_pos h.2]
    rfl
  · rw [K.conditional_zero E x u h,zero_div,mul_zero,mul_zero]

def assignments (I : Type) [Fintype I] [DecidableEq I] (D : ℕ) :=
  univ.image (assignment (I := I) (D := D))

def Model.moment (n : ℕ) :=
  ∑ t ∈ (space E D).powerset,
    siteWeight (space E D) K.p t * (number (assignments I D) (canon K.tables E) t)^n

/-- Expand over the full alphabet. The diagonal is the first moment.
The erasure is on draws, so each ordered pair is counted once. -/
theorem Model.fixed_second (size : E.card = d * Fintype.card I) :
    K.moment E 2 = K.moment E 1 +
      ∑ x : Draw I D, ∑ u ∈ univ.erase x,
        K.M₁^2 * (K.drawWeight x * K.drawWeight u) *
          K.p⁻¹ ^ (common E x u).card * K.ratio E x u := by
  have sub (a) (ha : a ∈ assignments I D) : used E a.1 a.2 ⊆ space E D := by
    obtain ⟨x,_,rfl⟩ := mem_image.mp ha
    exact used_sub E x
  unfold Model.moment
  simp only [pow_one]
  rw [canonical_second K.tables E (space E D) K.pos K.M₁_pos _ K.base sub
    (fun x _ => K.base_pos x)]
  congr 1
  rw [assignments,sum_image assignment_injective.injOn]
  apply sum_congr rfl
  intro x _
  -- The fixed-table theorem uses classical equality on unbounded
  -- assignments, whereas draws also have finite decidable equality.
  have eraseEq (a b : DecidableEq (Assignment I I)) (s : Finset (Assignment I I)) :
      @Finset.erase _ a s (assignment x) = @Finset.erase _ b s (assignment x) := by
    rw [Subsingleton.elim a b]
  rw [eraseEq _ (inferInstance : DecidableEq (Assignment I I)),
    ← image_erase assignment_injective univ x, sum_image assignment_injective.injOn]
  apply sum_congr rfl
  intro u _
  rw [← K.pair_eq E size x u, Model.jointCanon]
  exact (reweight K.tables E (space E D) K.pos K.M₁_pos K.base _ _
    (used_sub E x) (used_sub E u) (K.base_pos _) (K.base_pos _)).symm

variable [Fintype C] [Fintype V] [DecidableEq C] [DecidableEq V]

/-- Far.Outcome stores the right draw first. Draw stores the left draw first. -/
def regroup : Outcome C V (Fin D) ≃ Graph C V × Draw (C × V) D × Draw (C × V) D where
  toFun w := (w.2, (fun i => (w.1.2 i).1, fun j => (w.1.1 j).1),
    (fun i => (w.1.2 i).2, fun j => (w.1.1 j).2))
  invFun e := ((fun j => (e.2.1.2 j,e.2.2.2 j), fun i => (e.2.1.1 i,e.2.2.1 i)),e.1)
  left_inv _ := rfl
  right_inv _ := rfl

abbrev Experiment (C V : Type) [Fintype C] (D : ℕ) := Model (C × V) D (Fintype.card C)

variable (A : Experiment C V D)

def Model.multiplier (w : Outcome C V (Fin D)) :=
  A.ratio (edgeSet w.2) (regroup w).2.1 (regroup w).2.2

def agreements (x u : Draw (C × V) D) : ℝ :=
  ((univ.filter fun i => x.1 i = u.1 i).card : ℝ) + (univ.filter fun j => x.2 j = u.2 j).card

omit [DecidableEq C] in
theorem regroup_weight (w : Outcome C V (Fin D)) :
    fullWeight A.P A.Q w =
      prob w.2 * (A.drawWeight (regroup w).2.1 * A.drawWeight (regroup w).2.2) := by
  simp only [fullWeight,LabelLaw.pairWeight,prod_mul_distrib,Model.drawWeight,Pool.weight,
    Model.P,Model.Q,regroup,Equiv.coe_fn_mk]
  ring

theorem regroup_edges (w : Outcome C V (Fin D)) :
    (common (edgeSet w.2) (regroup w).2.1 (regroup w).2.2).card =
      edges (project w).1.2 (project w).1.1 w.2 := by
  rw [common,internal_card]
  simp [assignment,regroup,project,agreement, Fin.val_inj]

def Model.far (H : ℝ) :=
  ∑ g : Graph C V, prob g *
    ∑ x : Draw (C × V) D, ∑ u : Draw (C × V) D with agreements x u ≤ H,
      A.jointCanon (edgeSet g) x u

/-- The exact far contribution before using any canonicality estimate. -/
theorem Model.far_eq (H : ℝ) :
    A.far H = A.M₁^2 * ∑ w : Outcome C V (Fin D) with totalAgreements w ≤ H,
      fullWeight A.P A.Q w *
        (A.p⁻¹ ^ edges (project w).1.2 (project w).1.1 w.2 * A.multiplier w) := by
  rw [sum_filter, mul_sum, ← Equiv.sum_comp regroup.symm, Fintype.sum_prod_type, Model.far]
  apply sum_congr rfl
  intro g _
  conv_rhs => rw [Fintype.sum_prod_type]
  rw [mul_sum]
  apply sum_congr rfl
  intro x _
  rw [sum_filter,mul_sum]
  apply sum_congr rfl
  intro u _
  let w : Outcome C V (Fin D) := regroup.symm (g,x,u)
  have eq : totalAgreements w = agreements x u := rfl
  rw [eq, regroup_weight, ← regroup_edges, A.pair_eq _ (card_edgeSet g)]
  change prob g * (if agreements x u ≤ H then _ else 0) =
    A.M₁^2 * (if agreements x u ≤ H then
      prob g * (A.drawWeight x * A.drawWeight u) *
        (A.p⁻¹ ^ (common (edgeSet g) x u).card * A.ratio (edgeSet g) x u) else 0)
  split <;> ring

end
end Patterns.Trial
