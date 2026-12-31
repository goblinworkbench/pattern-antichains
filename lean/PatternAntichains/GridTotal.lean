import PatternAntichains.GridCost

namespace Patterns.Array
open Finset Marked Encoding
open scoped Classical
noncomputable section

variable {m n l : ℕ} (B : Blueprint m n l)

def Blueprint.bulk (b : ℕ) := B.height b + B.count b*(3*(B.u b*B.v b))

def Blueprint.patch (b : ℕ) (z : Cell) :=
  (∃ i < B.height b, z = (B.r b+i,B.c b+4*i)) ∨
  ∃ k < B.count b, ∃ j, (k = j ∨ k+1 = j ∨ j+1 = k) ∧
    (B.tile b k).onRow z.1 ∧ (B.tile b j).onCol z.2

theorem Blueprint.patch_budget (b) : Budget (B.patch b) (B.bulk b) := by
  apply Budget.both
  · let f := fun i => (B.r b+i,B.c b+4*i)
    refine ⟨(range (B.height b)).image f,card_image_le.trans_eq (card_range _),?_⟩
    rintro z ⟨i,hi,rfl⟩
    exact mem_image_of_mem f (mem_range.mpr hi)
  let cells := fun k j (z : Cell) => (B.tile b k).onRow z.1 ∧ (B.tile b j).onCol z.2
  have one (k j) : Budget (cells k j) (B.u b*B.v b) := by
    apply (Budget.rect (B.r b+k*B.u b) (B.c b+j*B.v b) (B.u b) (B.v b)).weaken
    exact fun _ h => ⟨h.1.1,h.1.2,h.2⟩
  have h := Budget.times (range (B.count b)) (fun k z =>
      cells k k z ∨ cells k (k+1) z ∨ cells k (k-1) z) (3*(B.u b*B.v b)) (by
    intro k
    rw [show 3*(B.u b*B.v b) = B.u b*B.v b+(B.u b*B.v b+B.u b*B.v b) by omega]
    exact (one _ _).both ((one _ _).both (one _ _)))
  rw [card_range] at h
  apply h.weaken
  rintro z ⟨k,hk,j,e,r,c⟩
  refine ⟨k,mem_range.mpr hk,?_⟩
  rcases e with rfl|rfl|e
  · exact .inl ⟨r,c⟩
  · exact .inr (.inl ⟨r,c⟩)
  rw [show k-1 = j by omega]
  exact .inr (.inr ⟨r,c⟩)

theorem Blueprint.anchor_cost : Budget B.Anchor (∑ b ∈ Icc 1 B.last, B.bulk b) := by
  apply (Budget.sum _ _ _ B.patch_budget).weaken
  rintro z (⟨b,hb,g⟩|⟨t,ht,u,hu,eq,f,r,c⟩)
  · exact ⟨b,hb,.inl g⟩
  obtain ⟨b,hb,k,hk,rfl⟩ := B.mem_diag.mp ht
  obtain ⟨a,ha,j,hj,rfl⟩ := B.mem_diag.mp hu
  rw [B.index hb hk,B.index ha hj] at eq
  subst a
  refine ⟨b,hb,.inr ⟨k,hk,j,?_,r,c⟩⟩
  rcases f with h|h|h
  · have w := congrArg Rect.r h
    simp only [tile] at w
    exact .inl (Nat.eq_of_mul_eq_mul_right (B.up _) (Nat.add_left_cancel w))
  · simp only [tile,add_assoc,← Nat.succ_mul] at h
    exact .inr (.inl (Nat.eq_of_mul_eq_mul_right (B.up _) (Nat.add_left_cancel h)))
  simp only [tile,add_assoc,← Nat.succ_mul] at h
  exact .inr (.inr (Nat.eq_of_mul_eq_mul_right (B.up _) (Nat.add_left_cancel h)))

def Blueprint.overhead :=
  (∑ b ∈ Icc 1 B.last, B.bulk b) +
  (B.L*B.Y.total + (B.last-3)*(B.groups*(B.L*B.L)) +
    (B.L*B.Y.total + (B.last-3)*(B.groups*(B.L*B.L)))) +
  (m*(B.D*(2*(2*B.L))) + n*(B.D*(2*(2*B.L+1)))) + l*(B.D*(4*B.L))

theorem Blueprint.size :
    B.G.card*B.D^2 ≤ B.M.card ∧ B.M.card ≤ B.G.card*B.D^2 + B.overhead := by
  constructor
  · rw [← B.dot_count]
    exact (card_le_univ _).trans_eq (Fintype.card_fin _)
  have f := (B.end_cost (.inl rfl)).both (B.end_cost (.inr rfl))
  rw [(B.end_dim (.inl rfl)).1,(B.end_dim (.inr rfl)).1] at f
  have a := B.site_cost.both (((B.anchor_cost.both f).both B.ties_cost).both B.gate_cost)
  obtain ⟨s,k,h⟩ := a
  refine (card_le_card (t := s) ?_).trans k
  intro z hz
  apply h
  rcases B.mark.mp hz with a|⟨_,rfl|rfl,f⟩|w
  · exact .inr (.inl (.inl (.inl a)))
  · exact .inr (.inl (.inl (.inr (.inl f))))
  · exact .inr (.inl (.inl (.inr (.inr f))))
  rcases w with t|t|t|t
  · exact .inr (.inl (.inr (.inl t)))
  · exact .inr (.inl (.inr (.inr t)))
  · exact .inl t
  exact .inr (.inr t)

/-- A finite residual-length test that only uses the graph and scalar
parameters. The actual number of marks can be smaller. -/
theorem Blueprint.pad {N} (h : 2*(B.G.card*B.D^2+B.overhead) + B.D^2 ≤ 2*N) :
    ∃ π, Nonempty (Reserve.Padding B.D (top B.M) π) ∧ π.len = N := by
  have := B.size.2
  have := B.big
  have pos : 0 < B.D^2 := pow_pos (by omega) _
  obtain ⟨π,p,e⟩ := Reserve.exact_length (top B.M) B.D (N-B.M.card) B.big (by omega)
  change π.len = B.M.card + _ at e
  exact ⟨π,p,by omega⟩

end
end Patterns.Array
