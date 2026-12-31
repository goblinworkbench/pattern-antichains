import PatternAntichains.MoveLocal
import PatternAntichains.SievePoisson

/-! A move can interact only with moves using the same alternative at
one of its ends. Count these on the matching graph and specialize the
conditional Poisson bound to arbitrary indexed families of moves. -/
namespace Patterns.Trial
open Finset Matching Moment Sites Far
open Real (exp)
open scoped Classical
noncomputable section

variable {C V : Type} [Fintype C] [Fintype V] [DecidableEq C] [DecidableEq V] {D : ℕ}
variable (A : Experiment C V D) (g : Graph C V) (x : Draw (C × V) D)
variable (c : Change (C × V) D)

/-- All candidates sharing an end and its proposed label, including
the move itself. This superset does not depend on label availability. -/
def neighbors : Finset (Change (C × V) D) :=
  (((rightN g c.1.1) ×ˢ (univ : Finset (Fin D))).image
    fun t => ((c.1.1,t.1),c.2.1,t.2)) ∪
  (((leftN g c.1.2) ×ˢ (univ : Finset (Fin D))).image
    fun t => ((t.1,c.1.2),t.2,c.2.2))

theorem mem_neighbors {e : Change (C × V) D} (he : e.1 ∈ edgeSet g) (h : touches c e) :
    e ∈ neighbors g c := by
  rcases h with l|r
  · have a := Sum.inl.inj (Prod.mk.inj l).1
    have b := (Prod.mk.inj l).2
    exact mem_union_left _ (mem_image.mpr ⟨(e.1.2,e.2.2),
      mem_product.mpr ⟨(right_iff g _ _).mpr (a.symm ▸ he),mem_univ _⟩,
      Prod.ext (Prod.ext a rfl) (Prod.ext b rfl)⟩)
  · have a := Sum.inr.inj (Prod.mk.inj r).1
    have b := (Prod.mk.inj r).2
    exact mem_union_right _ (mem_image.mpr ⟨(e.1.1,e.2.1),
      mem_product.mpr ⟨(left_iff g _ _).mpr (a.symm ▸ he),mem_univ _⟩,
      Prod.ext (Prod.ext rfl a) (Prod.ext rfl b)⟩)

omit [Fintype V] in
theorem neighbors_card : (neighbors g c).card ≤ 2 * Fintype.card C * D := by
  apply (card_union_le _ _).trans
  apply (add_le_add card_image_le card_image_le).trans
  rw [card_product,card_product,right_degree,left_degree,card_univ,Fintype.card_fin,
    two_mul,add_mul]

theorem Model.moves_card : (A.moves g x).card ≤ (edgeSet g).card * D^2 := by
  apply (card_filter_le _ _).trans
  rw [card_product,card_univ,Fintype.card_prod,Fintype.card_fin,sq]

/-- The parameter n counts copies of the move system (one or two). -/
def Model.moveError (n : ℕ) :=
  poissonError (n * (Fintype.card C * Fintype.card (C × V) * D^2))
    (n * (2 * Fintype.card C * D)) (A.p^(2 * (Fintype.card C - 1) + 1))
    (A.p^(3 * (Fintype.card C - 1) + 1))

omit [DecidableEq C] [DecidableEq V] in
theorem Model.moveError_nonneg (n : ℕ) : 0 ≤ A.moveError n :=
  poissonError_nonneg _ _ _ (pow_nonneg A.pos.le _)

/-- Check coordinates against every draw in the family. Across different
draws, even two copies of the same bridge may be kept if their endpoints
have no agreeing neighbors. -/
def compatible (g : Graph C V) (x u : Draw (C × V) D) (c : Change (C × V) D) :=
  c.2.1 ≠ u.1 c.1.1 ∧ c.2.2 ≠ u.2 c.1.2 ∧
  (leftKey c).1 ∉ danger g x u ∧ (rightKey c).1 ∉ danger g x u

theorem Model.move_poisson {J : Type} [Fintype J] {F B}
    (hf : F ⊆ space (edgeSet g) D) (sub : ∀ b ∈ B, b ⊆ space (edgeSet g) D)
    (T : Finset J) (w : J → Draw (C × V) D) (a : J → Change (C × V) D) (n : ℕ)
    (valid : ∀ i ∈ T, a i ∈ A.moves g (w i))
    (iso : ∀ i ∈ T, A.isolated g (w i) (a i) F B)
    (cross : ∀ i ∈ T, ∀ j ∈ T, i ≠ j →
      (w i = w j ∧ a i ≠ a j) ∨ compatible g (w i) (w j) (a i))
    (count : T.card ≤ n * ((edgeSet g).card * D^2))
    (degree : ∀ i ∈ T, (T.filter fun j => touches (a i) (a j)).card ≤
      n * (2 * Fintype.card C * D)) :
    |sieve (space (edgeSet g) D) A.p F (B ∪ T.image (fun i => extra g (w i) (a i))) -
      sieve (space (edgeSet g) D) A.p F B *
        exp (-(∑ i ∈ T, A.moveRate (w i) (a i)))| ≤
      sieve (space (edgeSet g) D) A.p F B * A.moveError n := by
  have data (i) (hi : i ∈ T) := (A.mem_moves g _ _).mp (valid i hi)
  have fresh (i) (hi : i ∈ T) (j) (hj : j ∈ T) (ne : i ≠ j) :
      (a i).2.1 ≠ (w j).1 (a i).1.1 ∧ (a i).2.2 ≠ (w j).2 (a i).1.2 ∧
      (a i ≠ a j ∨ (leftKey (a i)).1 ∉ danger g (w i) (w j) ∧
        (rightKey (a i)).1 ∉ danger g (w i) (w j)) := by
    rcases cross i hi j hj ne with ⟨eq,d⟩|h
    · rw [← eq]
      obtain ⟨_,_,l,_,r⟩ := data i hi
      exact ⟨l.ne,r,Or.inl d⟩
    · exact ⟨h.1,h.2.1,Or.inr h.2.2⟩
  rw [card_edgeSet] at count
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (poissonError_mono count _ _ (pow_nonneg A.pos.le _))
    (sieve_nonneg A.pos.le A.lt.le _ _ _))
  refine sieve_poisson A.pos A.lt hf sub T (fun i => extra g (w i) (a i))
    (fun i => A.moveRate (w i) (a i)) (fun i j => touches (a i) (a j))
    _ _ _ ?_ ?_ degree ?_
  · intro i hi
    obtain ⟨e,_,l,_,r⟩ := data i hi
    exact ⟨extra_sub g _ _ e,(iso i hi).1.mono_right (extra_footprint g _ _),
      (extra_card g _ _ e l.ne r).ge⟩
  · intro i hi j hj ne _
    obtain ⟨e,_,l,_,r⟩ := data i hi
    obtain ⟨u,v,h⟩ := fresh i hi j hj ne
    exact extra_union_lower g _ _ _ _ e (data j hj).1 l.ne r u v h
  · intro i hi U hu away
    apply A.remote_rate g _ _ (valid i hi) (iso i hi) hf sub
    · intro b hb
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hb
      exact extra_sub g _ _ (data j (hu hj)).1
    · intro b hb
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hb
      have ne : i ≠ j := by
        rintro rfl
        exact away i hj (Or.inl rfl)
      have z := fresh i hi j (hu hj) ne
      have y := fresh j (hu hj) i hi ne.symm
      exact (footprint_remote g _ _ _ _ z.1 z.2.1 y.1 y.2.1 (away j hj)).mono_left
        (extra_footprint g _ _)

end
end Patterns.Trial
