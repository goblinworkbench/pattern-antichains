import PatternAntichains.ReserveLength

/-! Occurrences cannot move into the padding when the pattern starts
with its least element and contains a chain too long for one square. -/
namespace Patterns.Reserve
open Finset Marked Skew
noncomputable section

variable {π β T : Pattern} {D n : ℕ}

theorem linked_minimum {a : Fin β.len}
    (h : ∀ i, i ≠ a → a < i ∧ β.perm a < β.perm i) : Linked β univ := by
  refine ⟨⟨a,mem_univ _⟩,?_⟩
  intro P hp
  have ha (i) : P a ↔ P i := by
    by_cases he : i = a
    · rw [he]
    exact hp _ (mem_univ _) _ (mem_univ _) (h _ he).1 (h _ he).2
  exact fun i _ j _ => (ha i).symm.trans (ha j)

theorem image_pattern {f : Fin β.len → Fin π.len} (h : Matches π β f) :
    pattern π (univ.image f) = β :=
  matched_eq h (fun i => mem_image_of_mem _ (mem_univ i))
    (by rw [card_image_of_injective _ h.1.injective]; simp)

theorem stay {M : Finset Cell} (ins : M ⊆ square D) (big : D < n)
    (chain : increasing n ≤ β) (h : Linked β univ)
    (X : Positions π) (Y : Positions (top M)) :
    β ≤ pattern (skew π (top M)) (join π (top M) X Y) ↔ β ≤ pattern π X := by
  let τ := top M
  let Z := join π τ X Y
  constructor
  · rintro ⟨e,he⟩
    let f : Fin β.len → Fin (skew π τ).len := (Z.orderEmbOfFin rfl) ∘ e
    have hf : Matches (skew π τ) β f := (matches_pattern _ Z).comp he
    have mem (i) : f i ∈ Z := orderEmbOfFin_mem _ _ _
    have same (i j) (l : i < j) (v : β.perm i < β.perm j) :
        f i ∈ suffix π τ ↔ f j ∈ suffix π τ := by
      constructor
      · exact fun a => by_contra fun b => (hf.1 l).not_gt (separated π τ _ b _ a).1
      · exact fun a => by_contra fun b => ((hf.2 i j).mp v).not_gt (separated π τ _ b _ a).2
    have out (i) : f i ∉ suffix π τ := by
      intro hi
      have sub : univ.image f ⊆ suffix π τ := by
        intro x hx
        obtain ⟨j,_,rfl⟩ := mem_image.mp hx
        exact (h.constant (fun k => f k ∈ suffix π τ) (fun _ _ _ _ => same _ _)
          i (mem_univ _) j (mem_univ _)).mp hi
      have q := pattern_mono sub
      rw [image_pattern hf,suffix,restrict_matches (back_matches π τ)] at q
      exact big.not_ge (height_bound ins (chain.trans (q.trans (pattern_le _ _))))
    have sub : univ.image f ⊆ Z \ suffix π τ := by
      intro x hx
      obtain ⟨i,_,rfl⟩ := mem_image.mp hx
      exact mem_sdiff.mpr ⟨mem i,out i⟩
    have q := pattern_mono sub
    rw [image_pattern hf,show Z = join π τ X Y from rfl,join_front,
      restrict_matches (front_matches π τ)] at q
    exact q
  intro hb
  rw [← restrict_matches (front_matches π (top M)) X] at hb
  exact hb.trans (pattern_mono subset_union_left)

theorem Padding.occurrence (p : Padding D T π) {X : Positions T} {S : Positions π}
    (hs : p.Picks X S) (big : D < n) (chain : increasing n ≤ β)
    (h : Linked β univ) : β ≤ pattern π S ↔ β ≤ pattern T X := by
  induction p with
  | base =>
    rw [Padding.Picks] at hs
    rw [hs]
  | add p M _ ins _ ih =>
    rw [Padding.Picks] at hs
    obtain ⟨U,V,hU,_,rfl⟩ := hs
    exact (stay ins big chain h U V).trans (ih hU)

end
end Patterns.Reserve
