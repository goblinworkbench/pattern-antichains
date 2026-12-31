import PatternAntichains.GridTotal
import PatternAntichains.ReserveRisk

namespace Patterns.Array
open Finset Marked Encoding
open scoped Classical
noncomputable section

variable {m n l : ℕ} (B : Blueprint m n l)

open Reserve AnchorData

theorem Blueprint.edge_count : B.E.card = B.G.card + l := by
  let f := fun i => (B.gate i,B.hub)
  have inj : Function.Injective f :=
    fun _ _ h => Fin.ext (congrArg (@Fin.val m) (congrArg Prod.fst h))
  have dis : Disjoint B.G (univ.image f) := by
    apply disjoint_left.mpr
    intro e h u
    obtain ⟨k,_,rfl⟩ := mem_image.mp u
    exact k.isLt.not_ge (B.ord _ h)
  rw [E,card_union_of_disjoint dis,card_image_of_injective _ inj,card_univ,Fintype.card_fin]

theorem Blueprint.bottom_length :
    B.bottom.len = Patterns.height B.pieces.data + 2*(m+n) + B.G.card + l := by
  have h : Reading B.plan.layout B.pick := B.source.choose_spec
  rw [bottom,h.length,B.edge_count,Fintype.card_fin,Fintype.card_fin]
  omega

variable {π : Pattern} (p : Padding B.D (top B.M) π)

def Blueprint.keys := p.embed ∘ B.key
def Blueprint.inputs := p.embed ∘ B.dot
def Blueprint.wordOf (U : Positions π) := pull (B.keys p) U
def Blueprint.solvesAt (U : Positions π) :=
  B.Solvable (B.wordOf p U) (fun w => B.inputs p w ∈ U)

theorem Blueprint.index_inj : Function.Injective (Sum.elim (B.keys p) (B.inputs p)) := by
  have j := p.matches.1.injective
  rintro (i|x) (k|y) e
  · exact congrArg Sum.inl (B.distinct (j e))
  · exact (B.dot_ne_key y i (j e.symm)).elim
  · exact (B.dot_ne_key x k (j e)).elim
  exact congrArg Sum.inr (B.dot_inj (j e))

theorem Blueprint.at_main {S U} (h : p.Picks S U) :
    B.solvesAt p U ↔ B.success S := by
  have a : B.wordOf p U = B.word S := paddedBits_eq B.gates p h
  unfold solvesAt success
  rw [a]
  simp only [inputs,Function.comp_apply,p.selected h]

theorem Blueprint.occurs {U} (h : Clean p (B.L/2) U) :
    B.bottom ≤ pattern π U ↔ B.solvesAt p U := by
  obtain ⟨S,e,f⟩ := h
  exact (B.encoding p e f).trans (B.at_main p e).symm

theorem Blueprint.unique :
    Set.InjOn (pattern π) {U | Clean p (B.L/2) U} := by
  rintro U ⟨S,e,f⟩ V ⟨T,g,h⟩ eq
  exact decode_padded B.tiles p ⟨S,hits f,e⟩ ⟨T,hits h,g⟩ eq

theorem Blueprint.mono {U V} (h : Clean p (B.L/2) U) (k : Clean p (B.L/2) V)
    (e : pattern π U ≤ pattern π V) : B.wordOf p U ⊆ B.wordOf p V := by
  obtain ⟨S,s,f⟩ := h
  obtain ⟨T,t,_⟩ := k
  change paddedBits B.gates p U ⊆ paddedBits B.gates p V
  rw [paddedBits_eq _ _ s,paddedBits_eq _ _ t]
  exact Gate.padded_word_mono B.gates p s t B.pieces.above_reserve (B.covered f) (B.chain f) e

theorem Blueprint.select (A : Finset (Positions π)) (t : Word l → ℝ)
    (ht : Antitone t) {r : ℕ}
    (good : ∀ U ∈ A, Clean p (B.L/2) U ∧ B.solvesAt p U)
    (groups : ∀ U ∈ A, ∀ V ∈ A, U.card < V.card →
      t (B.wordOf p U) < t (B.wordOf p V))
    (few : (A.image card).card ≤ r) :
    Anti (A.image (pattern π)) ∧ A.card ≤ widthAtMost B.bottom π r := by
  refine B.menu p A t ht ?_ groups few
  intro U h
  obtain ⟨⟨S,e,f⟩,u⟩ := good U h
  exact ⟨S,e,f,(B.at_main p e).mp u⟩

/-- One top of the prescribed length, with all sites and distinguished
positions embedded simultaneously. The error is a count of actual subsets,
valid without assuming any independence conditional on a word. -/
theorem Blueprint.realize {N} (room : 2*(B.G.card*B.D^2+B.overhead)+B.D^2 ≤ 2*N) :
    ∃ (π : Pattern) (p : Padding B.D (top B.M) π), π.len = N ∧ B.bottom ≤ π ∧
      Function.Injective (Sum.elim (B.keys p) (B.inputs p)) ∧
      2^min (B.L/2) (B.D/20) * (misses (Clean p (B.L/2))).card ≤ 2*N*2^N ∧
      Set.InjOn (pattern π) {U | Clean p (B.L/2) U} ∧
      (∀ U, Clean p (B.L/2) U → (B.bottom ≤ pattern π U ↔ B.solvesAt p U)) ∧
      (∀ U V, Clean p (B.L/2) U → Clean p (B.L/2) V → pattern π U ≤ pattern π V →
        B.wordOf p U ⊆ B.wordOf p V) := by
  obtain ⟨π,⟨p⟩,e⟩ := B.pad room
  have w : 0 < B.L/2 := by have := B.wide; omega
  refine ⟨π,p,e,?_,B.index_inj p,?_,B.unique p,fun _ => B.occurs p,fun _ _ => B.mono p⟩
  · obtain ⟨U,h⟩ := p.extend B.big univ
    exact ((B.encoding p h (strips_full w)).mpr B.success_full).trans (pattern_le _ _)
  rw [← e]
  exact bad_choices p B.big w

end
end Patterns.Array
