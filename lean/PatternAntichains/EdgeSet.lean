import PatternAntichains.Exceptions
import PatternAntichains.Sites

/-! The graph in the matching experiment as an actual simple bipartite edge set. -/
namespace Patterns.Matching
open Finset Far Sites
noncomputable section
variable {C V : Type} [Fintype C] [DecidableEq C] [Fintype V] [DecidableEq V]
variable (g : Graph C V)

def edgeAt (t : (C × C) × V) : (C × V) × (C × V) :=
  ((t.1.1,t.2), (t.1.2,g t.1 t.2))

omit [Fintype C] [DecidableEq C] [Fintype V] [DecidableEq V] in
theorem edgeAt_injective : Function.Injective (edgeAt g) := by
  rintro ⟨⟨i,j⟩,v⟩ ⟨⟨k,l⟩,w⟩ h
  simp only [edgeAt, Prod.mk.injEq] at h
  exact Prod.ext (Prod.ext h.1.1 h.2.1) h.1.2

def edgeSet := univ.image (edgeAt g)

theorem mem_edgeSet (i j : C × V) :
    (i,j) ∈ edgeSet g ↔ g (i.1,j.1) i.2 = j.2 := by
  constructor
  · intro h
    obtain ⟨⟨⟨a,b⟩,v⟩,_,he⟩ := mem_image.mp h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
    rfl
  · intro h
    exact mem_image.mpr ⟨((i.1,j.1),i.2),mem_univ _,Prod.ext rfl (Prod.ext rfl h)⟩

theorem card_edgeSet : (edgeSet g).card = Fintype.card C * Fintype.card (C × V) := by
  rw [edgeSet,card_image_of_injective _ (edgeAt_injective g),card_univ]
  simp [Fintype.card_prod,mul_assoc]

theorem right_iff (i j : C × V) : j ∈ rightN g i ↔ (i,j) ∈ edgeSet g := by
  rw [mem_edgeSet]
  constructor
  · intro h
    obtain ⟨k,_,rfl⟩ := mem_image.mp h
    rfl
  · exact fun h => mem_image.mpr ⟨j.1,mem_univ _,Prod.ext rfl h⟩

theorem left_iff (i j : C × V) : i ∈ leftN g j ↔ (i,j) ∈ edgeSet g := by
  rw [mem_edgeSet]
  constructor
  · intro h
    obtain ⟨k,_,rfl⟩ := mem_image.mp h
    exact Equiv.apply_symm_apply _ _
  · exact fun h => mem_image.mpr ⟨i.1,mem_univ _,Prod.ext rfl ((g (i.1,j.1)).symm_apply_eq.mpr h.symm)⟩

omit [Fintype V] in
theorem right_degree (i : C × V) : (rightN g i).card = Fintype.card C := by
  rw [rightN,card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h),card_univ]

omit [Fintype V] in
theorem left_degree (j : C × V) : (leftN g j).card = Fintype.card C := by
  rw [leftN,card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h),card_univ]

/-- The exponent in the joint solution probability is exactly the one
used by the matching MGF, with no multiplicity or normalization factors. -/
theorem internal_card {A : Type} [DecidableEq A] (x y u v : C × V → A) :
    (internal (edgeSet g) x y u v).card =
      edges (univ.filter fun i => x i = u i) (univ.filter fun j => y j = v j) g := by
  rw [internal,card_filter,edgeSet,sum_image (edgeAt_injective g).injOn,
    Fintype.sum_prod_type,edges]
  apply sum_congr rfl
  intro ij _
  simp only [edgeAt, count, fiber, mem_filter, mem_univ, true_and, card_filter, sum_filter]
  apply sum_congr rfl
  intro a _
  split_ifs <;> simp_all

end
end Patterns.Matching
