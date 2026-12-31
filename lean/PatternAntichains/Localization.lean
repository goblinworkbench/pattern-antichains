import PatternAntichains.Anchors

/-! Anchor witnesses and localization for arbitrary occurrences in a marked array.
The hypotheses about the layout are separate from the construction of the array. -/
namespace Patterns
open Finset
noncomputable section

variable {π β γ : Pattern}

/-- Compose actual occurrences, retaining both comparison directions. -/
theorem Matches.comp {f : Fin β.len → Fin π.len} {g : Fin γ.len → Fin β.len}
    (hf : Matches π β f) (hg : Matches β γ g) : Matches π γ (f ∘ g) :=
  ⟨hf.1.comp hg.1, fun i j => (hg.2 i j).trans (hf.2 _ _)⟩

namespace AnchorData
variable (G : AnchorData π)

/-- Enumerate only occupied anchor rows. There may be gaps between them. -/
def rowAt : Fin (height G) ↪o ℕ := (G.anchors.image G.row).orderEmbOfFin rfl

/-- A weakly increasing choice of column on the anchor rows gives a full chain.
For the sparse tiles one may take a constant column on each diagonal group. -/
theorem height_witness (rows : Monotone G.row) (col : Fin π.len → ℕ)
    (rise : ∀ i j, G.row i < G.row j → col i ≤ col j → π.perm i < π.perm j)
    (track : ℕ → ℕ) (ordered : Monotone track)
    (marked : ∀ r ∈ G.anchors.image G.row,
      ∃ i ∈ G.anchors, G.row i = r ∧ col i = track r) :
    ∃ f : Fin (height G) → Fin π.len, Matches π (increasing (height G)) f ∧
      ∀ t, f t ∈ G.anchors := by
  have avail (t : Fin (height G)) := marked (G.rowAt t) (orderEmbOfFin_mem _ _ _)
  choose f hf using avail
  have hrow : StrictMono (G.row ∘ f) := by
    intro i j hij
    change G.row (f i) < G.row (f j)
    rw [(hf i).2.1, (hf j).2.1]
    exact G.rowAt.strictMono hij
  have hpos : StrictMono f := fun _ _ h => rows.reflect_lt (hrow h)
  have hval : StrictMono (π.perm ∘ f) := by
    intro i j hij
    apply rise _ _ (hrow hij)
    rw [(hf i).2.2, (hf j).2.2]
    exact ordered (G.rowAt.strictMono hij).le
  exact ⟨f, ⟨hpos, fun _ _ => hval.lt_iff_lt.symm⟩, fun i => (hf i).1⟩

private theorem increasing_image {n : ℕ} {f : Fin n → Fin π.len}
    (hf : Matches π (increasing n) f) :
    IncreasingOn π (univ.image f) := by
  intro i hi j hj hij
  obtain ⟨a, _, rfl⟩ := mem_image.mp hi
  obtain ⟨b, _, rfl⟩ := mem_image.mp hj
  exact (hf.2 a b).mp (hf.1.lt_iff_lt.mp hij)

/-- All increasing occurrences, regardless of their length. -/
theorem length_bound {n : ℕ} (chain : increasing n ≤ π) : n ≤ height G := by
  obtain ⟨f, hf⟩ := chain
  have hc := increasing_image hf
  have hh : (univ.image f).card = n := by
    rw [card_image_of_injective _ hf.1.injective]
    simp [increasing]
  rcases le_total n (height G) with h | h
  · exact h
  · exact (hh.symm.trans (rigidity G hc (h.trans_eq hh.symm)).2.2).le

/-- Rigidity determines the row of each entry, even when the anchor marks
are chosen by an arbitrary embedding. -/
theorem anchor_rows (rows : Monotone G.row) {f : Fin (height G) → Fin π.len}
    (hf : Matches π (increasing (height G)) f) :
    ∀ t, f t ∈ G.anchors ∧ G.row (f t) = G.rowAt t := by
  have hc := increasing_image hf
  have hh : (univ.image f).card = height G := by
    rw [card_image_of_injective _ hf.1.injective]
    simp [increasing]
  have ha (t) := (rigidity G hc hh.ge).1 (mem_image_of_mem f (mem_univ t))
  have hm : StrictMono (G.row ∘ f) := by
    intro i j hij
    have h := hf.1 hij
    exact (rows h.le).lt_of_ne fun he => ((hf.2 i j).mp hij).not_gt (G.same _ _ h he)
  have he : G.row ∘ f = ⇑G.rowAt :=
    orderEmbOfFin_unique rfl (fun t => mem_image_of_mem _ (ha t)) hm
  exact fun t => ⟨ha t, congrFun he t⟩

/-- Even numbers denote anchor blocks, odd numbers the gaps following them.
Only the two end anchors may contain fill outside their diagonal block. -/
structure Bands where
  rows : Monotone G.row
  pos : Fin π.len → ℕ
  val : Fin π.len → ℕ
  posMono : Monotone pos
  valMono : ∀ i j, π.perm i < π.perm j → val i ≤ val j
  last : ℕ
  block : ℕ → ℕ
  anchor : ∀ i ∈ G.anchors, pos i = 2 * block (G.row i) ∧ val i = 2 * block (G.row i)
  occupied : ∀ b, 1 ≤ b → b ≤ last → ∃ r ∈ G.anchors.image G.row, block r = b
  interior : ∀ i b, 2 ≤ b → b < last → (pos i = 2*b ↔ val i = 2*b)

namespace Bands
variable {G} (B : G.Bands)

/-- Every anchor block supplies one source entry landing in that block
in *both* occurrences. -/
theorem common_anchor {f g : Fin β.len → Fin π.len}
    (hf : Matches π β f) (hg : Matches π β g) (chain : increasing (height G) ≤ β)
    {b : ℕ} (hb : 1 ≤ b) (hl : b ≤ B.last) :
    ∃ j, B.pos (f j) = 2*b ∧ B.val (f j) = 2*b ∧
         B.pos (g j) = 2*b ∧ B.val (g j) = 2*b := by
  obtain ⟨a, ha⟩ := chain
  obtain ⟨r, hr, hbr⟩ := B.occupied b hb hl
  have hmem : r ∈ Set.range G.rowAt := by
    rw [rowAt, range_orderEmbOfFin]
    exact hr
  obtain ⟨t, rfl⟩ := hmem
  obtain ⟨af, rf⟩ := G.anchor_rows B.rows (hf.comp ha) t
  obtain ⟨ag, rg⟩ := G.anchor_rows B.rows (hg.comp ha) t
  have ef := B.anchor _ af
  have eg := B.anchor _ ag
  rw [rf, hbr] at ef
  rw [rg, hbr] at eg
  exact ⟨a t, ef.1, ef.2, eg.1, eg.2⟩

/-- Section 8, encoding lemma, Step 1. The dummy gap separates the two
pairs of bounding anchor blocks. No conclusion about end gaps is used. -/
theorem localize {f g : Fin β.len → Fin π.len}
    (hf : Matches π β f) (hg : Matches π β g) (chain : increasing (height G) ≤ β)
    {s u : ℕ} (hs : 2 ≤ s) (hsep : s + 2 ≤ u) (hu : u + 2 ≤ B.last)
    {i : Fin β.len} (hp : B.pos (f i) = 2*s + 1) (hv : B.val (f i) = 2*u + 1) :
    B.pos (g i) = 2*s + 1 ∧ B.val (g i) = 2*u + 1 := by
  obtain ⟨a, ha, _, ha', _⟩ := B.common_anchor hf hg chain (b := s) (by omega) (by omega)
  obtain ⟨b, hb, _, hb', _⟩ := B.common_anchor hf hg chain (b := s+1) (by omega) (by omega)
  obtain ⟨c, _, hc, _, hc'⟩ := B.common_anchor hf hg chain (b := u) (by omega) (by omega)
  obtain ⟨d, _, hd, _, hd'⟩ := B.common_anchor hf hg chain (b := u+1) (by omega) (by omega)
  have px : ∀ j k, B.pos (f j) < B.pos (f k) → B.pos (g j) ≤ B.pos (g k) :=
    fun _ _ h => B.posMono (hg.1 (hf.1.lt_iff_lt.mp (B.posMono.reflect_lt h))).le
  have vx : ∀ j k, B.val (f j) < B.val (f k) → B.val (g j) ≤ B.val (g k) := by
    intro j k h
    have hlt : π.perm (f j) < π.perm (f k) := by
      rcases lt_trichotomy (π.perm (f j)) (π.perm (f k)) with l | e | l
      · exact l
      · exact False.elim (h.ne (congrArg B.val (π.perm.injective e)))
      · exact False.elim (h.not_ge (B.valMono _ _ l))
    exact B.valMono _ _ ((hg.2 j k).mp ((hf.2 j k).mpr hlt))
  have lo := px a i (by omega)
  have hi := px i b (by omega)
  have lo' := vx c i (by omega)
  have hi' := vx i d (by omega)
  have a0 := B.interior (g i) s hs (by omega)
  have a1 := B.interior (g i) (s+1) (by omega) (by omega)
  have a2 := B.interior (g i) u (by omega) (by omega)
  have a3 := B.interior (g i) (u+1) (by omega) (by omega)
  omega

end Bands
end AnchorData
end
end Patterns
