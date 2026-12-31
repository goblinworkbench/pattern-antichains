import PatternAntichains.Wiring

namespace Patterns.Array
open Finset Marked Encoding
open scoped Classical
noncomputable section

variable {m n l : ℕ} (B : Blueprint m n l)

open Trial Matching Moment Sites

variable {C V : Type} [Fintype C] [Fintype V] [DecidableEq C] [DecidableEq V] {D : ℕ}
variable (W : Circuit C V D l) (g : Graph C V)
local notation "I" => C × V
local notation "d" => Fintype.card (C × V)

theorem Circuit.pool_mem (A : Word l) (j : I) (b : Fin D) :
    b ∈ (W.pool A).labels j ↔ b ∈ W.fixed j ∧ (j = W.hub → W.need b ⊆ A) := by
  by_cases h : j = W.hub <;> simp [pool,fixed,h]

theorem Circuit.positive (A : Word l) (t : Table (I) (I)) :
    0 < number (assignments (I) D) (canon (W.trial A).tables (edgeSet g)) t ↔
      ∃ x y : (I) → Fin D, (∀ i, x i ∈ W.A.left.labels i) ∧
        (∀ j, y j ∈ W.fixed j) ∧ W.need (y W.hub) ⊆ A ∧
        ∀ i j, (i,j) ∈ edgeSet g → ((i,j),(x i).val,(y j).val) ∈ t := by
  rw [Model.positive_iff]
  constructor
  · rintro ⟨u,v,h⟩
    have a (i) := mem_image.mp (h.1 i)
    have b (j) := mem_image.mp (h.2.1 j)
    choose x k e using a
    choose y z f using b
    have r (j) := (W.pool_mem A j (y j)).mp (z j)
    refine ⟨x,y,k,fun j => (r j).1,(r _).2 rfl,?_⟩
    intro i j ij
    rw [e i,f j]
    exact h.2.2 _ _ ij
  rintro ⟨x,y,h,k,v,u⟩
  refine ⟨fun i => (x i).val,fun j => (y j).val,fun i => mem_image_of_mem Fin.val (h i),
    fun j => mem_image_of_mem Fin.val ((W.pool_mem A j (y j)).mpr ⟨k j,?_⟩),u⟩
  rintro rfl
  exact v

theorem Circuit.left_mem (i) (a : Fin D) :
    a.val ∈ (W.grid g).left i ↔ a ∈ W.A.left.labels (W.orig i) := by
  change _ ∈ (W.A.left.labels (W.orig i)).image Fin.val ↔ _
  simp [mem_image,Fin.val_injective.eq_iff]

theorem Circuit.right_mem (j) (b : Fin D) :
    b.val ∈ (W.grid g).right j ↔ b ∈ W.fixed (W.origR j) := by
  change _ ∈ (W.fixed (W.origR j)).image Fin.val ↔ _
  simp [mem_image,Fin.val_injective.eq_iff]

theorem Circuit.wired (A : Word l) (t : Table (I) (I)) :
    (W.grid g).Solvable A (fun w => W.wire g w ∈ t) ↔
      0 < number (assignments (I) D) (canon (W.trial A).tables (edgeSet g)) t := by
  rw [W.positive]
  constructor
  · rintro ⟨x,y,h,k,f,u⟩
    refine ⟨x ∘ W.src,y ∘ W.dst,?_,?_,?_,?_⟩
    · intro i
      have v := (W.left_mem g _ _).mp (h _ (W.src_ge i))
      rwa [W.orig_src] at v
    · intro j
      have v := (W.right_mem g _ _).mp (k (W.dst j))
      rwa [W.orig_dst] at v
    · exact (W.tag_val (y (W.dst W.hub))) ▸
        (show W.tag (y (W.dst W.hub)).val ⊆ A from f)
    intro i j e
    have q := u ⟨_,W.map_edge g e⟩
    change ((W.orig (W.src i),W.origR (W.dst j)),(x (W.src i)).val,(y (W.dst j)).val) ∈ t at q
    rwa [W.orig_src,W.orig_dst] at q
  rintro ⟨x,y,h,k,f,u⟩
  refine ⟨x ∘ W.orig,y ∘ W.origR,fun i _ => (W.left_mem g _ _).mpr (h _),
    fun j => (W.right_mem g _ _).mpr (k _),?_,fun e => u _ _ (W.unmap_edge g e.property)⟩
  change W.tag (y (W.origR (W.dst W.hub))).val ⊆ A
  rwa [W.orig_dst,W.tag_val]

def Circuit.opened {π} (p : Reserve.Padding D (top (W.grid g).M) π) (U : Positions π) :=
  (univ.filter fun w => (W.grid g).inputs p w ∈ U).image (W.wire g)

theorem Circuit.opened_sub {π} (p : Reserve.Padding D (top (W.grid g).M) π) (U) :
    W.opened g p U ⊆ space (edgeSet g) D := by
  rw [← W.wire_range g]
  unfold opened
  apply image_mono
  exact filter_subset _ _

theorem Circuit.occurrence {π} (p : Reserve.Padding D (top (W.grid g).M) π)
    {U : Positions π} (h : Clean p (W.L/2) U) :
    (W.grid g).bottom ≤ pattern π U ↔
      0 < number (assignments (I) D)
        (canon (W.trial ((W.grid g).wordOf p U)).tables (edgeSet g)) (W.opened g p U) := by
  rw [(W.grid g).occurs p h,← W.wired]
  have e : (fun w => W.wire g w ∈ W.opened g p U) =
      (fun w => (W.grid g).inputs p w ∈ U) := by
    funext w
    simp [opened,mem_image,(W.wire_inj g).eq_iff]
  rw [e]
  rfl

end
end Patterns.Array
