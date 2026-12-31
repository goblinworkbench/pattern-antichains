import PatternAntichains.PaddedEncoding
import PatternAntichains.TileDecode
import PatternAntichains.PaddedWords
import PatternAntichains.ReserveSelection

/-! A finite selector for the physically encoded bottom and the padded
top. Thresholds use the bits at their actual positions in the padded top. -/
namespace Patterns.Array
open Finset Marked Encoding AnchorData Reserve
open scoped Classical
noncomputable section

variable {M : Finset Cell} {F : Frame M} {m n l r : ℕ} {E : Finset (Fin m × Fin n)}
variable {P : Pieces F} {B : Plan P E} {π : Pattern}
variable (gates : Fin l → Gate P.bands) (p : Padding P.D (top M) π)

def paddedBits (U : Positions π) : Word l :=
  univ.filter fun i => p.embed (gates i).bit ∈ U

theorem paddedBits_eq {U : Positions π} {S : Positions (top M)} (h : p.Picks S U) :
    paddedBits gates p U = Gate.bits gates S := by
  ext i
  simp only [paddedBits,Gate.bits,mem_filter,p.selected h]

/-- A selection is certified by tests on its main part and hits in the
reserve squares. Qualification is a chain and a solution of the physical
table. No assumptions on decoding or transport of words are required. -/
def Qualified (B : Plan P E) (T : Tiles F) (gates : Fin l → Gate P.bands)
    (p : Padding P.D (top M) π) (U : Positions π) : Prop :=
  ∃ S, p.Picks S U ∧ Hits T S ∧ (∀ i, (gates i).Covered S) ∧
    increasing (height P.data) ≤ pattern (top M) S ∧ ∃ x y, (B.table S).Solves x y

theorem padded_menu {f : Pick P.data E} (source : Reading B.layout f) (H : Cells B)
    (T : Tiles F) (A : Finset (Positions π)) (t : Word l → ℝ) (ht : Antitone t)
    (good : ∀ U ∈ A, Qualified B T gates p U)
    (groups : ∀ U ∈ A, ∀ V ∈ A, U.card < V.card →
      t (paddedBits gates p U) < t (paddedBits gates p V))
    (few : (A.image card).card ≤ r) :
    Anti (A.image (pattern π)) ∧ A.card ≤ widthAtMost (bottom f) π r := by
  refine selector A (paddedBits gates p) t ht ?_ ?_ ?_ groups few
  · intro U hu
    obtain ⟨S,sel,_,_,h⟩ := good U hu
    exact (padded_encoding source H p sel).mpr h
  · intro U hu V hv eq
    obtain ⟨S,s,h,_,_⟩ := good U hu
    obtain ⟨R,r,k,_,_⟩ := good V hv
    exact decode_padded T p ⟨S,h,s⟩ ⟨R,k,r⟩ eq
  intro U hu V hv emb
  obtain ⟨S,s,_,cov,ch,_⟩ := good U hu
  obtain ⟨R,v,_⟩ := good V hv
  rw [paddedBits_eq gates p s,paddedBits_eq gates p v]
  exact Gate.padded_word_mono gates p s v P.above_reserve cov ch emb

end
end Patterns.Array
