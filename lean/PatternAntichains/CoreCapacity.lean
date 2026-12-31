import PatternAntichains.StripBounds

/-! The graph chain condition controls concrete ordinary core sites.
Only their plus rows and right-vertex column intervals enter this bound. -/
namespace Patterns.Array
open Finset Marked
noncomputable section

def ChainCap (E : Finset (ℕ × ℕ)) (k : ℕ) : Prop :=
  ∀ S ⊆ E, (∀ a ∈ S, ∀ b ∈ S, a.1 < b.1 → a.2 ≤ b.2) → S.card ≤ k

structure Core (M : Finset Cell) (S : Positions (top M)) (D : ℕ) where
  E : Finset (ℕ × ℕ)
  edge : Fin (top M).len → ℕ × ℕ
  label : Fin (top M).len → ℕ
  base : ℕ → ℕ
  low : ℕ → ℕ
  high : ℕ → ℕ
  valid : ∀ p ∈ S, edge p ∈ E
  small : ∀ p ∈ S, label p < D
  plus : ∀ p ∈ S, row M p = base (edge p).1 + 2*label p + 1
  slot : ∀ p ∈ S, low (edge p).2 ≤ col M p ∧ col M p < high (edge p).2
  rows : ∀ e ∈ E, ∀ f ∈ E, e.1 < f.1 → base e.1 + 2*D ≤ base f.1
  cols : ∀ e ∈ E, ∀ f ∈ E, e.2 < f.2 → high e.2 ≤ low f.2

variable {M : Finset Cell} {S C : Positions (top M)} {D k : ℕ} (K : Core M S D)

theorem Core.chain (hc : IncreasingOn (top M) C) (cap : ChainCap K.E k) :
    ((C ∩ S).image K.edge).card ≤ k := by
  apply cap _ (image_subset_iff.mpr (fun i hi => K.valid i (mem_inter.mp hi).2))
  intro a ha b hb lt
  obtain ⟨p,hp,rfl⟩ := mem_image.mp ha
  obtain ⟨q,hq,rfl⟩ := mem_image.mp hb
  obtain ⟨cp,sp⟩ := mem_inter.mp hp
  obtain ⟨cq,sq⟩ := mem_inter.mp hq
  have l : row M p < row M q := by
    have := K.rows _ (K.valid _ sp) _ (K.valid _ sq) lt
    have := K.small _ sp
    rw [K.plus _ sp,K.plus _ sq]
    omega
  have h := Marked.cols M (hc p cp q cq ((pos_lt M _ _).mpr (.inl l)))
  by_contra! bad
  exact (K.slot _ sq).2.not_ge
    ((K.cols _ (K.valid _ sq) _ (K.valid _ sp) bad).trans ((K.slot _ sp).1.trans h))

theorem Core.capacity (hc : IncreasingOn (top M) C) (cap : ChainCap K.E k) :
    (C ∩ S).card ≤ k*D := by
  let f := fun i => (K.edge i,K.label i)
  have bound := card_le_card_of_injOn (s := C ∩ S)
    (t := ((C ∩ S).image K.edge) ×ˢ range D) f
    (fun i hi => mem_product.mpr ⟨mem_image_of_mem _ hi,
      mem_range.mpr (K.small i (mem_inter.mp hi).2)⟩) (by
      intro i hi j hj e
      obtain ⟨a,b⟩ := Prod.mk.inj e
      apply row_inj hc (mem_inter.mp hi).1 (mem_inter.mp hj).1
      rw [K.plus i (mem_inter.mp hi).2,K.plus j (mem_inter.mp hj).2,a,b])
  rw [card_product,card_range] at bound
  exact bound.trans (Nat.mul_le_mul_right D (K.chain hc cap))

/-- Gate cores only use the two plus rows per gate. -/
theorem gate_capacity {bits : ℕ} (g : Fin (top M).len → ℕ) (base : ℕ → ℕ)
    (gate : ∀ i ∈ S, g i < bits)
    (site : ∀ i ∈ S, row M i = base (g i)+1 ∨ row M i = base (g i)+3)
    (hc : IncreasingOn (top M) C) : (C ∩ S).card ≤ 2*bits := by
  let r := fun e : ℕ × ℕ => base e.2 + 2*e.1 + 1
  let X := range 2 ×ˢ range bits
  refine (by_rows hc S (X.image r) ?_).trans (card_image_le.trans_eq ?_)
  · intro i hi
    have m := (mem_inter.mp hi).2
    have a := mem_range.mpr (gate i m)
    rcases site i m with h|h
    · exact mem_image.mpr ⟨(0,g i),mem_product.mpr ⟨by simp,a⟩,by simp [r,h]⟩
    · exact mem_image.mpr ⟨(1,g i),mem_product.mpr ⟨by simp,a⟩,by simp [r,h,Nat.add_assoc]⟩
  · simp [X]

end
end Patterns.Array
