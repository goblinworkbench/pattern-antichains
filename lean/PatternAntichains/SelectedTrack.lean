import PatternAntichains.GlobalPieces
import PatternAntichains.StripTest

namespace Patterns.Array
open Finset Marked Encoding
open scoped Classical
noncomputable section

variable {m n l : ℕ} (B : Blueprint m n l)

open AnchorData

/-- A deterministic sufficient event for a selected chain, using a different
horizontal strip for each row of each diagonal tile. -/
theorem Blueprint.strip_track {S : Positions (top B.M)} (H : Strips (B.L/2) B.M S)
    {r} (hr : r ∈ B.frame.anchors.image (row B.M)) :
    ∃ t ∈ B.diag, t.onRow r ∧ ∃ p ∈ S, row B.M p = r ∧
      t.c + (r-t.r)*B.L ≤ col B.M p ∧ col B.M p < t.c+(r-t.r)*B.L+B.L := by
  obtain ⟨h,m⟩ := B.frame.locate hr
  have g : B.X.code r = 2*B.frame.block r := (B.frame.level_at h m).1
  have v := mem_Icc.mp h
  change _ ∧ _ ≤ B.last at v
  rcases B.rows (B.X.bound (i := 2*B.frame.block r)
      (by change _ < 2*B.last+1; omega) g) with ⟨_,_,_,eq⟩|⟨t,ht,k⟩
  · omega
  refine ⟨t,ht,k,H.across _ _ (by omega) ?_⟩
  intro c l f
  have z := (B.tile_size ht).2
  have w := Ruler.offset (u := B.L) (show r-t.r < t.height by unfold Rect.onRow at k; omega)
  exact B.tile_mark ht k ⟨by omega,by omega⟩

theorem chain_of_order {M : Finset Cell} {S : Positions (top M)} {d : ℕ}
    (p : Fin d → Fin (top M).len) (hp : ∀ i, p i ∈ S) (mono : StrictMono (row M ∘ p))
    (cols : StrictMono (col M ∘ p)) : increasing d ≤ pattern (top M) S := by
  have pos : StrictMono p := fun _ _ l => (Marked.rows M).reflect_lt (mono l)
  have vals : StrictMono ((top M).perm ∘ p) :=
    fun _ _ l => (val_lt M _ _).mpr (.inl (cols l))
  have emb : Matches (top M) (increasing d) p := ⟨pos,fun _ _ => vals.lt_iff_lt.symm⟩
  have sub : univ.image p ⊆ S := image_subset_iff.mpr (fun i _ => hp i)
  have le := pattern_mono sub
  rwa [Reserve.image_pattern emb] at le

theorem Blueprint.chain {S : Positions (top B.M)} (H : Strips (B.L/2) B.M S) :
    increasing (Patterns.height B.pieces.data) ≤ pattern (top B.M) S := by
  let R := B.pieces.data.rowAt
  have f (i) := B.strip_track H (r := R i) (orderEmbOfFin_mem _ _ _)
  choose t ht h p hp e lo hi using f
  have mono : StrictMono (row B.M ∘ p) := by
    intro i j l
    simp only [Function.comp_apply,e]
    exact R.strictMono l
  have cols : StrictMono (col B.M ∘ p) := by
    intro i j l
    have lt := R.strictMono l
    have a := h i
    have b := h j
    have u := hi i
    have v := lo j
    change col B.M (p i) < col B.M (p j)
    rcases B.ordered (ht i) (ht j) a b lt with eq|w
    · have d : R i - (t i).r < R j - (t j).r := by
        unfold Rect.onRow at a
        rw [← eq]
        omega
      have := Ruler.offset (u := B.L) d
      rw [eq] at this u
      omega
    have := (B.tile_size (ht i)).2
    have := Ruler.offset (u := B.L)
      (show R i - (t i).r < (t i).height by unfold Rect.onRow at a; omega)
    omega
  exact chain_of_order p hp mono cols

end
end Patterns.Array
