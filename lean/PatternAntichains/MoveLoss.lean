import PatternAntichains.MovePoisson

/-! Loss of double-move intensity for two draws. An edge incident to
an agreeing vertex already has its other end in the danger set. We
also remove two label strips per edge. -/
namespace Patterns.Trial
open Finset Matching Moment Sites Far
open Real (exp)
open scoped Classical
noncomputable section

variable {C V : Type} [Fintype C] [Fintype V] [DecidableEq C] [DecidableEq V] {D : ℕ}
variable (A : Experiment C V D) (g : Graph C V) (x u : Draw (C × V) D)

def incident : Vertex (C × V) → Finset ((C × V) × (C × V))
  | .inl i => (rightN g i).image fun j => (i,j)
  | .inr j => (leftN g j).image fun i => (i,j)

omit [Fintype V] in
theorem incident_card (v) : (incident g v).card ≤ Fintype.card C := by
  cases v with
  | inl i => exact card_image_le.trans_eq (right_degree g i)
  | inr j => exact card_image_le.trans_eq (left_degree g j)

def strips : Finset (Change (C × V) D) :=
  ((edgeSet g ×ˢ (univ : Finset (Fin D))).image
    fun t => (t.1,u.1 t.1.1,t.2)) ∪
  ((edgeSet g ×ˢ (univ : Finset (Fin D))).image
    fun t => (t.1,t.2,u.2 t.1.2))

theorem strips_card : (strips g u).card ≤ 2 * (edgeSet g).card * D := by
  apply (card_union_le _ _).trans
  apply (add_le_add card_image_le card_image_le).trans
  rw [card_product,card_univ,Fintype.card_fin,two_mul,add_mul]

def Model.survivors := (A.moves g x).filter (compatible g x u)

theorem Model.lost_card :
    (A.moves g x \ A.survivors g x u).card ≤
      (danger g x u).card * Fintype.card C * D^2 + 2 * (edgeSet g).card * D := by
  let E := (danger g x u).biUnion (incident g)
  have sub : A.moves g x \ A.survivors g x u ⊆
      (E ×ˢ (univ : Finset (Fin D × Fin D))) ∪ strips g u := by
    intro c hc
    obtain ⟨m,no⟩ := mem_sdiff.mp hc
    have edge := ((A.mem_moves g x c).mp m).1
    by_cases l : c.2.1 = u.1 c.1.1
    · exact mem_union_right _ (mem_union_left _ (mem_image.mpr
        ⟨(c.1,c.2.2),mem_product.mpr ⟨edge,mem_univ _⟩,Prod.ext rfl (Prod.ext l.symm rfl)⟩))
    by_cases r : c.2.2 = u.2 c.1.2
    · exact mem_union_right _ (mem_union_right _ (mem_image.mpr
        ⟨(c.1,c.2.1),mem_product.mpr ⟨edge,mem_univ _⟩,Prod.ext rfl (Prod.ext rfl r.symm)⟩))
    refine mem_union_left _ (mem_product.mpr ⟨?_,mem_univ _⟩)
    by_cases a : (leftKey c).1 ∈ danger g x u
    · exact mem_biUnion.mpr ⟨.inl c.1.1,a,mem_image.mpr
        ⟨c.1.2,(right_iff g _ _).mpr edge,rfl⟩⟩
    have b : (rightKey c).1 ∈ danger g x u :=
      Classical.byContradiction fun h => no (mem_filter.mpr ⟨m,l,r,a,h⟩)
    exact mem_biUnion.mpr ⟨.inr c.1.2,b,mem_image.mpr
      ⟨c.1.1,(left_iff g _ _).mpr edge,rfl⟩⟩
  refine (card_le_card sub).trans ((card_union_le _ _).trans
    (add_le_add ?_ (strips_card g u)))
  rw [card_product,card_univ,Fintype.card_prod,Fintype.card_fin,← sq]
  exact Nat.mul_le_mul_right _ (card_biUnion_le_card_mul _ _ _ (fun v _ => incident_card g v))

def Model.survivingMean := ∑ c ∈ A.survivors g x u, A.moveRate x c

theorem Model.survivingMean_nonneg : 0 ≤ A.survivingMean g x u :=
  sum_nonneg fun c _ => (A.rate_bounds x c).1

/-- k is an upper bound on the total number of agreeing vertices. -/
def Model.lossBound (k : ℝ) :=
  ((Fintype.card C : ℝ) * k * Fintype.card C * (D : ℝ)^2 +
    2 * (Fintype.card C * Fintype.card (C × V) : ℝ) * D) *
    A.p^(2 * (Fintype.card C - 1) + 1)

omit [DecidableEq C] [DecidableEq V] in
theorem Model.lossBound_nonneg {k} (hk : 0 ≤ k) : 0 ≤ A.lossBound k := by
  have := A.pos
  unfold Model.lossBound
  positivity

theorem Model.mean_loss {k : ℝ} (hk : agreements x u ≤ k) :
    A.mu g x - A.survivingMean g x u ≤ A.lossBound k := by
  have sub : A.survivors g x u ⊆ A.moves g x := filter_subset _ _
  rw [← A.sum_rates,Model.survivingMean,← sum_sdiff_eq_sub sub]
  refine (sum_le_sum (fun c _ => (A.rate_bounds x c).2)).trans ?_
  rw [sum_const,nsmul_eq_mul,Model.lossBound]
  apply mul_le_mul_of_nonneg_right _ (pow_nonneg A.pos.le _)
  have h := A.lost_card g x u
  rw [card_edgeSet] at h
  refine (Nat.cast_le (α := ℝ) |>.mpr h).trans ?_
  push_cast
  have danger_le := (danger_card g x u).trans
    (mul_le_mul_of_nonneg_left hk (Nat.cast_nonneg _))
  gcongr

end
end Patterns.Trial
