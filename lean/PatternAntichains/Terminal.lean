import PatternAntichains.Marked
import PatternAntichains.Localization

/-! Recognition of a terminal skew component using increasing pairs only.
The earlier summand may have arbitrary further skew cuts. -/
namespace Patterns.Skew
open Finset
noncomputable section

variable {π β : Pattern}

/-- An increasing-pair invariant on the selected positions is constant. -/
structure Linked (π : Pattern) (S : Positions π) : Prop where
  occupied : S.Nonempty
  constant : ∀ P : Fin π.len → Prop,
    (∀ i ∈ S, ∀ j ∈ S, i < j → π.perm i < π.perm j → (P i ↔ P j)) →
    ∀ i ∈ S, ∀ j ∈ S, P i ↔ P j

theorem linked_image {f : Fin β.len → Fin π.len} (h : Matches π β f) (S : Positions β) :
    Linked π (S.image f) ↔ Linked β S := by
  constructor
  · intro k
    refine ⟨image_nonempty.mp k.occupied,?_⟩
    intro P hp a ha b hb
    let Q := fun x => ∃ i, f i = x ∧ P i
    have eq (i) : Q (f i) ↔ P i := by simp [Q,h.1.injective.eq_iff]
    rw [← eq,← eq b]
    apply k.constant Q _ _ (mem_image_of_mem f ha) _ (mem_image_of_mem f hb)
    intro x hx y hy l t
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
    rw [eq,eq]
    exact hp i hi j hj (h.1.lt_iff_lt.mp l) ((h.2 i j).mpr t)
  · intro k
    refine ⟨k.occupied.image _,?_⟩
    intro P hp x hx y hy
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
    exact k.constant (P ∘ f) (fun a ha b hb l t => hp _ (mem_image_of_mem f ha)
      _ (mem_image_of_mem f hb) (h.1 l) ((h.2 _ _).mp t)) i hi j hj

structure Terminal (π : Pattern) (S : Positions π) : Prop where
  linked : Linked π S
  cut : ∀ i ∉ S, ∀ j ∈ S, i < j ∧ π.perm j < π.perm i

variable {S T : Positions π}

theorem Terminal.same (h : Terminal π S) {i j} (l : i < j) (v : π.perm i < π.perm j) :
    i ∈ S ↔ j ∈ S := by
  constructor
  · exact fun hi => by_contra fun hj => l.not_gt (h.cut j hj i hi).1
  · exact fun hj => by_contra fun hi => v.not_gt (h.cut i hi j hj).2

theorem Terminal.unique (h : Terminal π S) (k : Terminal π T) : S = T := by
  obtain ⟨i,hi⟩ := h.linked.occupied
  obtain ⟨j,hj⟩ := k.linked.occupied
  have meet : ∃ a, a ∈ S ∧ a ∈ T := by
    by_cases a : i ∈ T
    · exact ⟨i,hi,a⟩
    exact ⟨j,by_contra fun b => (k.cut _ a _ hj).1.not_gt (h.cut _ b _ hi).1,hj⟩
  obtain ⟨a,hs,ht⟩ := meet
  exact Subset.antisymm
    (fun x hx => (h.linked.constant (· ∈ T) (fun _ _ _ _ => k.same) a hs x hx).mp ht)
    (fun x hx => (k.linked.constant (· ∈ S) (fun _ _ _ _ => h.same) a ht x hx).mp hs)

/-- Recover the terminal subpattern and everything preceding it, before
using any information about the contents of those two subpatterns. -/
theorem split_patterns {R : Positions π}
    (cut : ∀ i ∉ R, ∀ j ∈ R, i < j ∧ π.perm j < π.perm i)
    (hs : Linked π (S ∩ R)) (ht : Linked π (T ∩ R))
    (eq : pattern π S = pattern π T) :
    pattern π (S \ R) = pattern π (T \ R) ∧ pattern π (S ∩ R) = pattern π (T ∩ R) := by
  have trace {β : Pattern} (U : Positions π) (hu : Linked π (U ∩ R)) (e : pattern π U = β) :
      ∃ W : Positions β, Terminal β W ∧ pattern π (U \ R) = pattern β (univ \ W) ∧
        pattern π (U ∩ R) = pattern β W := by
    subst β
    let f : Fin (pattern π U).len → Fin π.len := U.orderEmbOfFin rfl
    let W := univ.filter fun i => f i ∈ R
    have hf : Matches π (pattern π U) f := matches_pattern _ _
    have onto (x) : (∃ i, f i = x) ↔ x ∈ U := by
      change x ∈ Set.range (U.orderEmbOfFin rfl) ↔ _
      rw [range_orderEmbOfFin]
      rfl
    have back : W.image f = U ∩ R := by
      ext x
      simp only [W,mem_image,mem_filter,mem_univ,true_and,mem_inter,← onto]
      exact ⟨fun ⟨i,h,e⟩ => ⟨⟨i,e⟩,e ▸ h⟩,
        fun ⟨⟨i,e⟩,h⟩ => ⟨i,e.symm ▸ h,e⟩⟩
    have front : (univ \ W).image f = U \ R := by
      ext x
      simp only [W,mem_image,mem_filter,mem_sdiff,mem_univ,true_and,← onto]
      exact ⟨fun ⟨i,h,e⟩ => ⟨⟨i,e⟩,e ▸ h⟩,
        fun ⟨⟨i,e⟩,h⟩ => ⟨i,e.symm ▸ h,e⟩⟩
    refine ⟨W,⟨(linked_image hf W).mp (back.symm ▸ hu),?_⟩,
      front ▸ restrict_matches hf (univ \ W),back ▸ restrict_matches hf W⟩
    intro i hi j hj
    have h := cut (f i) (fun m => hi (mem_filter.mpr ⟨mem_univ _,m⟩)) (f j)
      (mem_filter.mp hj).2
    exact ⟨hf.1.lt_iff_lt.mp h.1,(hf.2 j i).mpr h.2⟩
  obtain ⟨A,a,x,y⟩ := trace S hs eq
  obtain ⟨B,b,u,v⟩ := trace T ht rfl
  rw [a.unique b] at x y
  exact ⟨x.trans u.symm,y.trans v.symm⟩

end
end Patterns.Skew
