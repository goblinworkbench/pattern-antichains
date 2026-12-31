import PatternAntichains.LocalVariance
import PatternAntichains.MoveLoss

/-! Concentration of the double-move intensity over a single full
draw. The graph is arbitrary. Only edges meeting at a vertex can
give nonzero covariance. -/
namespace Patterns.Trial
open Finset Matching Moment Sites Far
open scoped Classical
noncomputable section

variable {C V : Type} [Fintype C] {D : ℕ} (A : Experiment C V D)

theorem Model.residual_bounds : 0 ≤ A.rMinus ∧ A.rMinus ≤ A.rPlus := by
  have hq : A.q ≤ A.p := by
    simpa only [pow_one] using pow_le_pow_of_le_one A.pos.le A.lt.le A.degree
  have hp : 0 ≤ A.rPlus := pow_nonneg A.pos.le _
  exact ⟨div_nonneg (mul_nonneg hp (sub_nonneg.mpr A.lt.le)) (sub_nonneg.mpr A.q_lt.le),
    (div_le_iff₀ (sub_pos.mpr A.q_lt)).mpr
      (mul_le_mul_of_nonneg_left (sub_le_sub_left hq 1) hp)⟩

def Model.leftTerm (i : C × V) (a : Fin D) :=
  A.p * ((below (A.left.labels i) a.val).card * A.rMinus)

def Model.rightTerm (j : C × V) (b : Fin D) :=
  (below (A.right.labels j) b.val).card * A.rMinus +
    (above (A.right.labels j) b.val).card * A.rPlus

def Model.edgeIntensity (e : (C × V) × (C × V)) (x : Draw (C × V) D) :=
  A.leftTerm e.1 (x.1 e.1) * A.rightTerm e.2 (x.2 e.2)

def Model.edgeAverage (e : (C × V) × (C × V)) :=
  avg (A.P.w e.1) (A.leftTerm e.1) * avg (A.Q.w e.2) (A.rightTerm e.2)

def Model.edgeBound := A.p * (D * A.rPlus) * (D * A.rPlus + D * A.rPlus)

theorem Model.edgeIntensity_bounds (e : (C × V) × (C × V)) (x : Draw (C × V) D) :
    0 ≤ A.edgeIntensity e x ∧ A.edgeIntensity e x ≤ A.edgeBound := by
  have lo := A.residual_bounds.1
  have hi := A.residual_bounds.2
  have hr := lo.trans hi
  have b (s : Finset (Fin D)) : (s.card : ℝ) * A.rMinus ≤ D * A.rPlus :=
    mul_le_mul (Nat.cast_le.mpr ((card_le_univ s).trans_eq (Fintype.card_fin D))) hi lo
      (Nat.cast_nonneg _)
  have c (s : Finset (Fin D)) : (s.card : ℝ) * A.rPlus ≤ D * A.rPlus :=
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr
      ((card_le_univ s).trans_eq (Fintype.card_fin D))) hr
  have hp := A.pos
  unfold Model.edgeIntensity Model.leftTerm Model.rightTerm Model.edgeBound
  exact ⟨by positivity,mul_le_mul (mul_le_mul_of_nonneg_left (b _) hp.le)
    (add_le_add (b _) (c _)) (by positivity) (by positivity)⟩

variable [Fintype V] [DecidableEq C] [DecidableEq V]

omit [DecidableEq C] [DecidableEq V] in
theorem Model.draw_nonneg (x : Draw (C × V) D) : 0 ≤ A.drawWeight x :=
  mul_nonneg (prod_nonneg fun i _ => A.P.pos i _) (prod_nonneg fun j _ => A.Q.pos j _)

theorem Model.draw_product (f h : ((C × V) → Fin D) → ℝ) :
    avg A.drawWeight (fun x => f x.1 * h x.2) =
      avg (vectorWeight A.P) f * avg (vectorWeight A.Q) h := by
  rw [avg,Fintype.sum_prod_type,avg,avg,sum_mul]
  apply sum_congr rfl
  intro x _
  rw [mul_sum]
  apply sum_congr rfl
  intro y _
  exact mul_mul_mul_comm _ _ _ _

theorem Model.edge_avg (e : (C × V) × (C × V)) :
    avg A.drawWeight (A.edgeIntensity e) = A.edgeAverage e := by
  rw [Model.edgeAverage,← vector_one A.P,← vector_one A.Q,← A.draw_product]
  rfl

theorem Model.edge_independent (e a : (C × V) × (C × V)) (l : e.1 ≠ a.1) (r : e.2 ≠ a.2) :
    avg A.drawWeight (fun x => A.edgeIntensity e x * A.edgeIntensity a x) =
      avg A.drawWeight (A.edgeIntensity e) * avg A.drawWeight (A.edgeIntensity a) := by
  have eq (x : Draw (C × V) D) : A.edgeIntensity e x * A.edgeIntensity a x =
      (A.leftTerm e.1 (x.1 e.1) * A.leftTerm a.1 (x.1 a.1)) *
      (A.rightTerm e.2 (x.2 e.2) * A.rightTerm a.2 (x.2 a.2)) :=
    mul_mul_mul_comm _ _ _ _
  simp_rw [eq]
  rw [A.draw_product (fun v => A.leftTerm e.1 (v e.1) * A.leftTerm a.1 (v a.1))
    (fun v => A.rightTerm e.2 (v e.2) * A.rightTerm a.2 (v a.2)),
    vector_two A.P l,vector_two A.Q r,A.edge_avg,A.edge_avg]
  exact mul_mul_mul_comm _ _ _ _

variable (g : Graph C V)


theorem incident_bound (e : (C × V) × (C × V)) :
    ((edgeSet g).filter fun a => e.1 = a.1 ∨ e.2 = a.2).card ≤ 2 * Fintype.card C := by
  have sub : ((edgeSet g).filter fun a => e.1 = a.1 ∨ e.2 = a.2) ⊆
      incident g (.inl e.1) ∪ incident g (.inr e.2) := by
    intro a h
    obtain ⟨ha,h⟩ := mem_filter.mp h
    rcases h with l|r
    · rw [l]
      exact mem_union_left _ (mem_image.mpr ⟨a.2,(right_iff g _ _).mpr ha,rfl⟩)
    · rw [r]
      exact mem_union_right _ (mem_image.mpr ⟨a.1,(left_iff g _ _).mpr ha,rfl⟩)
  rw [two_mul]
  exact (card_le_card sub).trans ((card_union_le _ _).trans
    (add_le_add (incident_card _ _) (incident_card _ _)))

theorem Model.mu_edges (x : Draw (C × V) D) :
    A.mu g x = ∑ e ∈ edgeSet g, A.edgeIntensity e x := by
  rw [Model.mu,mul_sum]
  apply sum_congr rfl
  intro e _
  rw [Model.edgeIntensity,Model.leftTerm,Model.rightTerm,← mul_assoc A.p]

def Model.center := ∑ e ∈ edgeSet g, A.edgeAverage e

theorem Model.mu_avg : avg A.drawWeight (A.mu g) = A.center g := by
  simp_rw [show A.mu g = fun x => ∑ e ∈ edgeSet g, A.edgeIntensity e x from
    funext (A.mu_edges g),avg_sum A.drawWeight (edgeSet g) A.edgeIntensity,A.edge_avg]
  rfl

def Model.varianceBound :=
  ((Fintype.card C * Fintype.card (C × V) : ℕ) : ℝ) *
    (((2 * Fintype.card C : ℕ) : ℝ) * A.edgeBound^2)

/-- Uniform in g. The second term is the squared deterministic bias
relative to any proposed center t, including 3α/8. -/
theorem Model.mu_deviation (t : ℝ) :
    avg A.drawWeight (fun x => (A.mu g x - t)^2) ≤
      A.varianceBound + (A.center g - t)^2 := by
  have v := local_variance A.draw_nonneg A.draw_sum (edgeSet g) A.edgeIntensity
    (fun e a => e.1 = a.1 ∨ e.2 = a.2)
    (fun e _ => A.edgeIntensity_bounds e) (fun e _ => incident_bound g e)
    (fun e _ a _ h => A.edge_independent e a (not_or.mp h).1 (not_or.mp h).2) t
  simp_rw [card_edgeSet,A.edge_avg] at v
  simp_rw [A.mu_edges g]
  exact v

theorem Model.mu_variance :
    avg A.drawWeight (fun x => (A.mu g x - avg A.drawWeight (A.mu g))^2) ≤ A.varianceBound := by
  rw [A.mu_avg]
  simpa using A.mu_deviation g (A.center g)

end
end Patterns.Trial
