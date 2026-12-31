import PatternAntichains.RankBounds

/-! Deterministic bounds on the exact center, uniform in the graph.
Charge the total deficit of available ranks at all vertices, so one
exceptional label set need not have size close to D. -/
namespace Patterns.Trial
open Finset Matching Far
open scoped Classical
noncomputable section

variable {C V : Type} [Fintype C] [Fintype V] [DecidableEq C] [DecidableEq V] {D : ℕ}
variable (A : Experiment C V D) (g : Graph C V)

theorem regular_sum (v : (C × V) × (C × V) → C × V)
    (degree : ∀ i, ((edgeSet g).filter (fun e => v e = i)).card = Fintype.card C)
    (f : C × V → ℝ) :
    (∑ e ∈ edgeSet g, f (v e)) = Fintype.card C * ∑ i, f i := by
  rw [← sum_fiberwise_of_maps_to (s := edgeSet g) (t := univ) (g := v)
    (fun _ _ => mem_univ _),mul_sum]
  apply sum_congr rfl
  intro i _
  refine Eq.trans (sum_congr rfl (fun e he => congrArg f (mem_filter.mp he).2)) ?_
  rw [sum_const,nsmul_eq_mul,degree]

theorem left_regular_sum (f : C × V → ℝ) :
    (∑ e ∈ edgeSet g, f e.1) = Fintype.card C * ∑ i, f i := by
  apply regular_sum g Prod.fst _ f
  intro i
  have eq : (edgeSet g).filter (fun e => e.1 = i) =
      (rightN g i).image (fun j => (i,j)) := by
    ext ⟨a,b⟩
    simp only [mem_filter,mem_image,Prod.mk.injEq,right_iff]
    exact ⟨fun h => ⟨b,h.2 ▸ h.1,h.2.symm,rfl⟩,by rintro ⟨_,m,rfl,rfl⟩; exact ⟨m,rfl⟩⟩
  rw [eq,card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2),right_degree]

theorem right_regular_sum (f : C × V → ℝ) :
    (∑ e ∈ edgeSet g, f e.2) = Fintype.card C * ∑ j, f j := by
  apply regular_sum g Prod.snd _ f
  intro j
  have eq : (edgeSet g).filter (fun e => e.2 = j) =
      (leftN g j).image (fun i => (i,j)) := by
    ext ⟨a,b⟩
    simp only [mem_filter,mem_image,Prod.mk.injEq,left_iff]
    exact ⟨fun h => ⟨a,h.2 ▸ h.1,rfl,h.2.symm⟩,by rintro ⟨_,m,rfl,rfl⟩; exact ⟨m,rfl⟩⟩
  rw [eq,card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1),left_degree]

/-- One unit per vertex for the current label, plus all missing labels. -/
def Model.rankDeficit := (∑ i, ((D : ℝ) - A.left.span i)) +
  ∑ j, ((D : ℝ) - A.right.span j)

def Model.capacity (C V : Type) [Fintype C] [Fintype V] (D : ℕ) := ((Fintype.card C * Fintype.card (C × V) : ℕ) : ℝ) * (D : ℝ)^2

def Model.centerLow := A.tilt^2 * A.rankScale *
  (Model.capacity (C := C) (V := V) (D := D) - D * (Fintype.card C * A.rankDeficit))

def Model.centerHigh := (A.tilt⁻¹)^2 * A.rankScale * Model.capacity (C := C) (V := V) (D := D)

theorem Model.span_sum :
    Model.capacity (C := C) (V := V) (D := D) - D * (Fintype.card C * A.rankDeficit) ≤
      ∑ e ∈ edgeSet g, A.left.span e.1 * A.right.span e.2 := by
  have eq : (∑ e ∈ edgeSet g, ((D : ℝ)^2 - (D : ℝ) *
        (((D : ℝ) - A.left.span e.1) + ((D : ℝ) - A.right.span e.2)))) =
      Model.capacity (C := C) (V := V) (D := D) - D * (Fintype.card C * A.rankDeficit) := by
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul,card_edgeSet,← mul_sum,sum_add_distrib,
      left_regular_sum g (fun i => (D : ℝ) - A.left.span i),
      right_regular_sum g (fun j => (D : ℝ) - A.right.span j),← mul_add]
    rfl
  rw [← eq]
  apply sum_le_sum
  intro e _
  have loss := mul_nonneg (sub_nonneg.mpr (A.left.span_bounds e.1).2)
    (sub_nonneg.mpr (A.right.span_bounds e.2).2)
  linarith only [loss]

theorem Model.center_bounds : A.centerLow ≤ A.center g ∧ A.center g ≤ A.centerHigh := by
  constructor
  · apply (mul_le_mul_of_nonneg_left (A.span_sum g)
      (mul_nonneg (sq_nonneg _) A.rankScale_nonneg)).trans
    rw [mul_sum]
    exact sum_le_sum fun e _ => (A.edgeAverage_bounds e).1
  · apply (sum_le_sum (s := edgeSet g) (fun e _ => (A.edgeAverage_bounds e).2)).trans_eq
    rw [sum_const,nsmul_eq_mul,card_edgeSet,Model.centerHigh,Model.capacity]
    ring

def Model.centerError (t : ℝ) := max (t - A.centerLow) (A.centerHigh - t)

def Model.deviationBound (t : ℝ) := A.varianceBound + (A.centerError t)^2

/-- Complete finite mean-square estimate. All quantities on the right
are scalar functions of the parameters and availability sizes. -/
theorem Model.mu_concentration (t : ℝ) :
    avg A.drawWeight (fun x => (A.mu g x - t)^2) ≤ A.deviationBound t := by
  refine (A.mu_deviation g t).trans (add_le_add le_rfl ?_)
  have h := A.center_bounds g
  have bound : |A.center g - t| ≤ A.centerError t := by
    rw [abs_sub_comm,abs_le,Model.centerError]
    constructor
    · exact neg_le.mp ((sub_le_sub_right h.2 t).trans (le_max_right _ _) |>.trans'
        (by rw [neg_sub]))
    · exact (sub_le_sub_left h.1 t).trans (le_max_left _ _)
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) bound _

end
end Patterns.Trial
