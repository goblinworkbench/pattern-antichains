import PatternAntichains.Basic
import Mathlib.Tactic.Linarith

namespace Patterns
open Finset

def IncreasingOn (π : Pattern) (C : Positions π) :=
  ∀ i ∈ C, ∀ j ∈ C, i < j → π.perm i < π.perm j

/-- A certificate for the counting part of anchor rigidity. The height of
the sparse anchor must exceed the indicated bound. The geometric estimates
for the five kinds of marks are explicit obligations. -/
structure AnchorData (π : Pattern) where
  row : Fin π.len → ℕ
  same : ∀ i j, i < j → row i = row j → π.perm j < π.perm i
  anchors : Positions π
  fill : Positions π
  left : Positions π
  right : Positions π
  core : Positions π
  gates : Positions π
  cover : ∀ i ∉ anchors, i ∈ fill ∪ left ∪ right ∪ core ∪ gates
  L : ℕ
  D : ℕ
  bits : ℕ
  chainLimit : ℕ
  Lpos : 0 < L
  fillBound : ∀ C, IncreasingOn π C → (C ∩ fill).card ≤ 6*L
  leftBound : ∀ C, IncreasingOn π C → (C ∩ left).card ≤ 2*D
  rightBound : ∀ C, IncreasingOn π C → (C ∩ right).card ≤ 2*D
  coreBound : ∀ C, IncreasingOn π C → (C ∩ core).card ≤ chainLimit*D
  gateBound : ∀ C, IncreasingOn π C → (C ∩ gates).card ≤ 2*bits
  blocked : Fin π.len → Finset ℕ
  rows : ∀ i ∉ anchors, blocked i ⊆ anchors.image row
  inversion : ∀ i ∉ anchors, ∀ j ∈ anchors, row j ∈ blocked i →
    (i < j ∧ π.perm j < π.perm i) ∨ (j < i ∧ π.perm i < π.perm j)
  ends : ∀ i ∉ anchors, i ∈ fill → 8*L ≤ (blocked i).card
  sparse : ∀ i ∉ anchors, i ∉ fill →
    6*L + 4*D + chainLimit*D + 2*bits < (blocked i).card

variable {π : Pattern} (G : AnchorData π) {C : Positions π}

def height := (G.anchors.image G.row).card

theorem distinct_rows (hc : IncreasingOn π C) : Set.InjOn G.row ↑C := by
  intro i hi j hj he
  rcases lt_trichotomy i j with h|h|h
  · exact False.elim ((hc i hi j hj h).not_gt (G.same i j h he))
  · exact h
  · exact False.elim ((hc j hj i hi h).not_gt (G.same j i h he.symm))

private theorem extra_bound (hc : IncreasingOn π C) :
    (C \ G.anchors).card ≤ 6*G.L + 4*G.D + G.chainLimit*G.D + 2*G.bits := by
  have h : C \ G.anchors ⊆ (C ∩ G.fill) ∪ (C ∩ G.left) ∪ (C ∩ G.right) ∪
      (C ∩ G.core) ∪ (C ∩ G.gates) := by
    intro i hi
    obtain ⟨hi,ho⟩ := mem_sdiff.mp hi
    simpa only [mem_union,mem_inter,hi,true_and] using G.cover i ho
  apply le_trans (card_le_card h)
  refine le_trans (card_union_le _ _) (add_le_add ?_ (G.gateBound C hc))
  refine le_trans (card_union_le _ _) (add_le_add ?_ (G.coreBound C hc))
  have h1 := G.fillBound C hc
  have h2 := G.leftBound C hc
  have h3 := G.rightBound C hc
  have h4 := card_union_le (C ∩ G.fill) (C ∩ G.left)
  have h5 := card_union_le ((C ∩ G.fill) ∪ (C ∩ G.left)) (C ∩ G.right)
  omega

private theorem missing_rows (hc : IncreasingOn π C) {i : Fin π.len}
    (hi : i ∈ C) (ho : i ∉ G.anchors) :
    (C ∩ G.anchors).card + (G.blocked i).card ≤ height G := by
  let S := C ∩ G.anchors
  have ha : Disjoint (S.image G.row) (G.blocked i) := by
    apply disjoint_left.mpr
    intro r hr hb
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hr
    obtain ⟨hj,hj'⟩ := mem_inter.mp hj
    rcases G.inversion i ho j hj' hb with ⟨h,k⟩|⟨h,k⟩
    · exact (hc _ hi _ hj h).not_gt k
    · exact (hc _ hj _ hi h).not_gt k
  have hh := card_le_card (union_subset (image_mono G.row
    (show S ⊆ G.anchors from inter_subset_right)) (G.rows i ho))
  have hinj : Set.InjOn G.row ↑S :=
    (distinct_rows G hc).mono (show S ⊆ C from inter_subset_left)
  rwa [card_union_of_disjoint ha,card_image_of_injOn hinj] at hh

theorem rigidity (hc : IncreasingOn π C) (hh : height G ≤ C.card) :
    C ⊆ G.anchors ∧ C.image G.row = G.anchors.image G.row ∧ C.card = height G := by
  have hs : C ⊆ G.anchors := by
    by_contra h
    have he := card_sdiff_add_card_inter C G.anchors
    by_cases hf : C \ G.anchors ⊆ G.fill
    · obtain ⟨i,hi⟩ := sdiff_nonempty.mpr h
      obtain ⟨hc',ho⟩ := mem_sdiff.mp hi
      have h1 := missing_rows G hc hc' ho
      have h2 := G.ends i ho (hf hi)
      have h3 := (card_le_card (subset_inter (sdiff_subset : C \ G.anchors ⊆ C) hf)).trans
        (G.fillBound C hc)
      have h4 := G.Lpos
      omega
    · obtain ⟨i,hi⟩ := sdiff_nonempty.mpr hf
      obtain ⟨hi,hf'⟩ := mem_sdiff.mp hi
      obtain ⟨hc',ho⟩ := mem_sdiff.mp hi
      have h1 := missing_rows G hc hc' ho
      have h2 := G.sparse i ho hf'
      have h3 := extra_bound G hc
      omega
  have hcard := card_image_of_injOn (distinct_rows G hc)
  have he : C.image G.row = G.anchors.image G.row :=
    eq_of_subset_of_card_le (image_mono _ hs) (hcard.symm ▸ hh)
  exact ⟨hs,he,hcard.symm.trans (congrArg card he)⟩
