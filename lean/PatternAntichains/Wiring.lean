import PatternAntichains.Realize
import PatternAntichains.CanonicalSupport

namespace Patterns.Array
open Finset Marked Encoding
open scoped Classical
noncomputable section

variable {m n l : ℕ} (B : Blueprint m n l)

open Trial Matching Moment Sites

/-- One set of ordinary pools and one partition of the hub, for every word
and every draw of the matching graph. The chosen order can be lexicographic. -/
structure Circuit (C V : Type) [Fintype C] [Fintype V] (D l : ℕ) where
  A : Experiment C V D
  L : ℕ
  big : 20 ≤ D
  wide : 4 ≤ L
  hub : C × V
  order : (C × V) ≃ Fin (Fintype.card (C × V))
  need : Fin D → Word l
  free : ∃ b, need b = ∅

variable {C V : Type} [Fintype C] [Fintype V] [DecidableEq C] [DecidableEq V] {D : ℕ}
variable (W : Circuit C V D l) (g : Graph C V)
local notation "I" => C × V
local notation "d" => Fintype.card (C × V)

def Circuit.pool (A : Word l) : Pool (I) D where
  labels j := if j = W.hub then univ.filter fun b => W.need b ⊆ A else W.A.right.labels j
  exists_label j := by
    split
    · obtain ⟨b,h⟩ := W.free
      exact ⟨b,mem_filter.mpr ⟨mem_univ _,by simp [h]⟩⟩
    exact W.A.right.exists_label j

def Circuit.trial (A : Word l) : Experiment C V D := { W.A with right := W.pool A }
def Circuit.src (i : I) := Fin.natAdd l (W.order i)
def Circuit.dst (j : I) := W.order j
def Circuit.orig (i : Fin (l+d)) :=
  if h : l ≤ i.val then W.order.symm ⟨i.val-l,by omega⟩ else W.hub
def Circuit.origR (j : Fin d) := W.order.symm j
def Circuit.tag (b : ℕ) := if h : b < D then W.need ⟨b,h⟩ else ∅
def Circuit.vertices (e : (I) × (I)) := (W.src e.1,W.dst e.2)
def Circuit.G := (edgeSet g).image W.vertices

omit [DecidableEq C] [DecidableEq V] in
theorem Circuit.src_ge (i) : l ≤ (W.src i).val := Nat.le_add_right _ _

omit [DecidableEq C] [DecidableEq V] in
theorem Circuit.src_orig {i : Fin (l+d)} (h : l ≤ i.val) : W.src (W.orig i) = i := by
  rw [orig,dif_pos h,src,W.order.apply_symm_apply]
  exact Fin.ext (Nat.add_sub_of_le h)

omit [DecidableEq C] [DecidableEq V] in
theorem Circuit.orig_src (i) : W.orig (W.src i) = i := by
  rw [orig,dif_pos (W.src_ge i)]
  convert W.order.symm_apply_apply i using 2
  exact Fin.ext (Nat.add_sub_cancel_left _ _)

omit [DecidableEq C] [DecidableEq V] in
theorem Circuit.orig_dst (j) : W.origR (W.dst j) = j := W.order.symm_apply_apply _
omit [DecidableEq C] [DecidableEq V] in
theorem Circuit.dst_orig (j) : W.dst (W.origR j) = j := W.order.apply_symm_apply _
omit [DecidableEq C] [DecidableEq V] in
theorem Circuit.tag_val (b : Fin D) : W.tag b.val = W.need b := dif_pos b.isLt

omit [DecidableEq C] [DecidableEq V] in
theorem Circuit.vertices_inj : Function.Injective W.vertices := by
  rintro ⟨i,j⟩ ⟨a,b⟩ e
  obtain ⟨u,v⟩ := Prod.mk.inj e
  exact Prod.ext (Function.LeftInverse.injective W.orig_src u) (W.order.injective v)

theorem Circuit.edges_card : (W.G g).card = Fintype.card C * d := by
  rw [G,card_image_of_injective _ W.vertices_inj,card_edgeSet]

theorem Circuit.map_edge {e} (h : e ∈ edgeSet g) : W.vertices e ∈ W.G g :=
  mem_image_of_mem _ h

theorem Circuit.unmap_edge {e} (h : e ∈ W.G g) : (W.orig e.1,W.origR e.2) ∈ edgeSet g := by
  obtain ⟨⟨i,j⟩,m,rfl⟩ := mem_image.mp h
  simpa only [vertices,orig_src,orig_dst] using m

def Circuit.fixed (j : I) := if j = W.hub then univ else W.A.right.labels j

theorem Circuit.fixed_some (j) : (W.fixed j).Nonempty := by
  unfold fixed
  split
  · obtain ⟨b,_⟩ := W.free
    exact ⟨b,mem_univ _⟩
  exact W.A.right.exists_label j

def Circuit.grid : Blueprint (l+d) d l where
  D := D
  L := W.L
  big := W.big
  wide := W.wide
  bits := Nat.le_add_right _ _
  hub := W.dst W.hub
  G := W.G g
  ord := by
    intro e he
    obtain ⟨z,_,rfl⟩ := mem_image.mp he
    exact W.src_ge z.1
  neighbor := by
    intro i hi
    let a := W.orig i
    let b : I := (a.1,g (a.1,a.1) a.2)
    have h : (a,b) ∈ edgeSet g := (mem_edgeSet _ _ _).mpr rfl
    have e : (W.src a,W.dst b) ∈ W.G g := W.map_edge g h
    rw [show W.src a = i from W.src_orig hi] at e
    exact ⟨_,e⟩
  left i := (W.A.left.labels (W.orig i)).image Fin.val
  right j := (W.fixed (W.origR j)).image Fin.val
  leftSome i _ := by
    obtain ⟨a,h⟩ := W.A.left.exists_label (W.orig i)
    exact ⟨a.val,a.isLt,mem_image_of_mem _ h⟩
  rightSome j := by
    obtain ⟨b,h⟩ := W.fixed_some (W.origR j)
    exact ⟨b.val,b.isLt,mem_image_of_mem _ h⟩
  fullHub b h := by
    rw [W.orig_dst,fixed,if_pos rfl]
    exact mem_image.mpr ⟨⟨b,h⟩,mem_univ _,rfl⟩
  need := W.tag
  free := by
    obtain ⟨b,h⟩ := W.free
    exact ⟨b.val,b.isLt,(W.tag_val b).trans h⟩

def Circuit.wire (w : (W.grid g).Input) : Site (I) (I) ℕ :=
  ((W.orig w.1.val.1,W.origR w.1.val.2),w.2.1.val,w.2.2.val)

theorem Circuit.wire_inj : Function.Injective (W.wire g) := by
  intro x y h
  obtain ⟨u,v⟩ := Prod.mk.inj h
  obtain ⟨a,b⟩ := Prod.mk.inj u
  have f := congrArg W.src a
  rw [W.src_orig ((W.grid g).ord _ x.1.property),W.src_orig ((W.grid g).ord _ y.1.property)] at f
  exact Prod.ext (Subtype.ext (Prod.ext f (W.order.symm.injective b)))
    (Prod.ext (Fin.ext (Prod.mk.inj v).1) (Fin.ext (Prod.mk.inj v).2))

theorem Circuit.wire_range :
    univ.image (W.wire g) = space (edgeSet g) D := by
  apply eq_of_subset_of_card_le
  · intro z hz
    obtain ⟨w,_,rfl⟩ := mem_image.mp hz
    exact mem_product.mpr ⟨W.unmap_edge g w.1.property,
      mem_product.mpr ⟨mem_range.mpr w.2.1.isLt,mem_range.mpr w.2.2.isLt⟩⟩
  rw [card_image_of_injective _ (W.wire_inj g),card_univ,space_card]
  simp only [Blueprint.Input,Fintype.card_prod,Fintype.card_coe,Fintype.card_fin]
  change _ ≤ (W.G g).card * (D*D)
  rw [W.edges_card,card_edgeSet,pow_two]

end
end Patterns.Array
