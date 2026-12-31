import PatternAntichains.FarSplit
import PatternAntichains.LineBlocks

/-! Lines of the actual table. Left and right vertices use separate tags.
We count all lower alternatives, including at the exceptional hub. -/
namespace Patterns.Trial
open Finset Matching Moment Sites Far
open scoped Classical
noncomputable section

abbrev Vertex (I : Type) := I ⊕ I
abbrev Alt (I : Type) (D : ℕ) := Vertex I × Fin D

variable {I C V : Type} {D d : ℕ}
variable (K : Model I D d)

def current (x : Draw I D) : Vertex I → Fin D := Sum.elim x.1 x.2

def Model.options : Vertex I → Finset (Fin D) := Sum.elim K.left.labels K.right.labels

variable [Fintype I]

def Model.lower (x : Draw I D) : Finset (Alt I D) :=
  univ.filter fun k => k.2 ∈ K.options k.1 ∧ k.2 < current x k.1

theorem Model.mem_lower (x : Draw I D) (k) :
    k ∈ K.lower x ↔ k.2 ∈ K.options k.1 ∧ k.2 < current x k.1 :=
  mem_filter.trans (and_iff_right (mem_univ _))

theorem Model.lower_card (x : Draw I D) : (K.lower x).card = K.singles (assignment x) := by
  rw [Model.lower,card_filter,Fintype.sum_prod_type,Fintype.sum_sum_type]
  have term (s : Finset (Fin D)) (b : Fin D) :
      (∑ a : Fin D, if a ∈ s ∧ a < b then 1 else 0) = (below s b.val).card := by
    rw [below,card_filter]
    conv_rhs => rw [← univ_inter s,← filter_mem_eq_inter,sum_filter]
    exact sum_congr rfl fun a _ => by
      by_cases h : a ∈ s <;> simp [h]
  exact congrArg₂ (· + ·)
    (sum_congr rfl fun i _ => term (K.left.labels i) (x.1 i))
    (sum_congr rfl fun j _ => term (K.right.labels j) (x.2 j))

variable [Fintype C] [Fintype V] [DecidableEq C] [DecidableEq V]
variable (g : Graph C V) (x u : Draw (C × V) D)

def required := used (edgeSet g) (assignment x).1 (assignment x).2

def line : Alt (C × V) D → Table (C × V) (C × V)
  | (.inl i,a) => (rightN g i).image fun j => ((i,j),a.val,(x.2 j).val)
  | (.inr j,b) => (leftN g j).image fun i => ((i,j),(x.1 i).val,b.val)

theorem left_line (i : C × V) (a : Fin D) (z : Site (C × V) (C × V) ℕ) :
    z ∈ line g x (.inl i,a) ↔ z.1 ∈ edgeSet g ∧ z.1.1 = i ∧
      z.2.1 = a.val ∧ z.2.2 = (x.2 z.1.2).val := by
  constructor
  · intro h
    obtain ⟨j,hj,rfl⟩ := mem_image.mp h
    exact ⟨(right_iff g i j).mp hj,rfl,rfl,rfl⟩
  · rintro ⟨h,e,a',b'⟩
    exact mem_image.mpr ⟨z.1.2,(right_iff g _ _).mpr (e ▸ h),
      Prod.ext (Prod.ext e.symm rfl) (Prod.ext a'.symm b'.symm)⟩

theorem right_line (j : C × V) (b : Fin D) (z : Site (C × V) (C × V) ℕ) :
    z ∈ line g x (.inr j,b) ↔ z.1 ∈ edgeSet g ∧ z.1.2 = j ∧
      z.2.1 = (x.1 z.1.1).val ∧ z.2.2 = b.val := by
  constructor
  · intro h
    obtain ⟨i,hi,rfl⟩ := mem_image.mp h
    exact ⟨(left_iff g i j).mp hi,rfl,rfl,rfl⟩
  · rintro ⟨h,e,a',b'⟩
    exact mem_image.mpr ⟨z.1.1,(left_iff g _ _).mpr (e ▸ h),
      Prod.ext (Prod.ext rfl e.symm) (Prod.ext a'.symm b'.symm)⟩

omit [Fintype V] in
theorem line_size (k : Alt (C × V) D) : (line g x k).card = Fintype.card C := by
  rcases k with ⟨i|j,a⟩
  · rw [line,card_image_of_injective _ (fun _ _ h => (Prod.mk.inj (Prod.mk.inj h).1).2),
      right_degree]
  · rw [line,card_image_of_injective _ (fun _ _ h => (Prod.mk.inj (Prod.mk.inj h).1).1),
      left_degree]

theorem line_sub (k : Alt (C × V) D) : line g x k ⊆ space (edgeSet g) D := by
  rintro z hz
  rcases k with ⟨i|j,a⟩
  · obtain ⟨v,hv,rfl⟩ := mem_image.mp hz
    exact mem_product.mpr ⟨(right_iff g _ _).mp hv,
      mem_product.mpr ⟨mem_range.mpr a.isLt,mem_range.mpr (x.2 v).isLt⟩⟩
  · obtain ⟨v,hv,rfl⟩ := mem_image.mp hz
    exact mem_product.mpr ⟨(left_iff g _ _).mp hv,
      mem_product.mpr ⟨mem_range.mpr (x.1 v).isLt,mem_range.mpr a.isLt⟩⟩

theorem line_off (k : Alt (C × V) D) (ne : k.2 ≠ current u k.1) :
    Disjoint (required g u) (line g x k) := by
  apply disjoint_left.mpr
  intro z hz hl
  obtain ⟨⟨i,j⟩,_,rfl⟩ := mem_image.mp hz
  rcases k with ⟨a|b,v⟩
  · obtain ⟨_,rfl,e,_⟩ := (left_line _ _ _ _ _).mp hl
    exact ne (Fin.ext e.symm)
  · obtain ⟨_,rfl,_,e⟩ := (right_line _ _ _ _ _).mp hl
    exact ne (Fin.ext e.symm)

/-- Vertices with an agreeing neighbor. The two sides have opposite tags. -/
def danger : Finset (Vertex (C × V)) :=
  ((univ.filter fun j => x.2 j = u.2 j).biUnion (leftN g)).disjSum
    ((univ.filter fun i => x.1 i = u.1 i).biUnion (rightN g))

theorem danger_card : ((danger g x u).card : ℝ) ≤ Fintype.card C * agreements x u := by
  let L := univ.filter fun i => x.1 i = u.1 i
  let R := univ.filter fun j => x.2 j = u.2 j
  have hl := card_biUnion_le_card_mul R (leftN g) (Fintype.card C)
    (fun j _ => (left_degree g j).le)
  have hr := card_biUnion_le_card_mul L (rightN g) (Fintype.card C)
    (fun i _ => (right_degree g i).le)
  rw [danger,card_disjSum,agreements,mul_add,mul_comm,mul_comm (Fintype.card C : ℝ),add_comm _ (_ * _)]
  exact_mod_cast add_le_add hl hr

/-- If the changed label differs from the other draw's label, an
intersection forces the very same vertex and alternative in both draws,
and the opposite endpoint agrees. -/
theorem line_meet {k l : Alt (C × V) D} (ne : k.2 ≠ current u k.1)
    {z} (hz : z ∈ line g x k) (hw : z ∈ line g u l) :
    k = l ∧ k.1 ∈ danger g x u := by
  rcases k with ⟨i|j,a⟩ <;> rcases l with ⟨v|w,b⟩
  · obtain ⟨e,rfl,t,s⟩ := (left_line _ _ _ _ _).mp hz
    obtain ⟨_,rfl,t',s'⟩ := (left_line _ _ _ _ _).mp hw
    exact ⟨Prod.ext rfl (Fin.ext (t.symm.trans t')), mem_disjSum.mpr (.inl ⟨_,
      mem_biUnion.mpr ⟨z.1.2,mem_filter.mpr ⟨mem_univ _,Fin.ext (s.symm.trans s')⟩,
        (left_iff g _ _).mpr e⟩,rfl⟩)⟩
  · obtain ⟨_,rfl,t,_⟩ := (left_line _ _ _ _ _).mp hz
    exact False.elim (ne (Fin.ext (t.symm.trans ((right_line _ _ _ _ _).mp hw).2.2.1)))
  · obtain ⟨_,rfl,_,s⟩ := (right_line _ _ _ _ _).mp hz
    exact False.elim (ne (Fin.ext (s.symm.trans ((left_line _ _ _ _ _).mp hw).2.2.2)))
  · obtain ⟨e,rfl,t,s⟩ := (right_line _ _ _ _ _).mp hz
    obtain ⟨_,rfl,t',s'⟩ := (right_line _ _ _ _ _).mp hw
    exact ⟨Prod.ext rfl (Fin.ext (s.symm.trans s')), mem_disjSum.mpr (.inr ⟨_,
      mem_biUnion.mpr ⟨z.1.1,mem_filter.mpr ⟨mem_univ _,Fin.ext (t.symm.trans t')⟩,
        (right_iff g _ _).mpr e⟩,rfl⟩)⟩

end
end Patterns.Trial
