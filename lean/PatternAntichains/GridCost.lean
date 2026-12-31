import PatternAntichains.GridSolution

namespace Patterns.Array
open Finset Marked Encoding
open scoped Classical
noncomputable section

variable {m n l : ℕ} (B : Blueprint m n l)

/-- A finite cover of a predicate, with its numerical price. -/
def Budget (p : Cell → Prop) (k : ℕ) :=
  ∃ s : Finset Cell, s.card ≤ k ∧ ∀ z, p z → z ∈ s

variable {p q : Cell → Prop} {a b : ℕ}

theorem Budget.weaken (h : Budget p a) (f : ∀ z, q z → p z) : Budget q a := by
  obtain ⟨s,c,g⟩ := h
  exact ⟨s,c,fun z e => g z (f z e)⟩

theorem Budget.both (h : Budget p a) (k : Budget q b) :
    Budget (fun z => p z ∨ q z) (a+b) := by
  obtain ⟨s,c,g⟩ := h
  obtain ⟨t,d,f⟩ := k
  exact ⟨s ∪ t,(card_union_le _ _).trans (Nat.add_le_add c d),
    fun z e => mem_union.mpr (e.imp (g z) (f z))⟩

theorem Budget.sum {I : Type} (s : Finset I) (p : I → Cell → Prop) (f : I → ℕ)
    (h : ∀ i, Budget (p i) (f i)) :
    Budget (fun z => ∃ i ∈ s, p i z) (∑ i ∈ s, f i) := by
  choose t k ht using h
  refine ⟨s.biUnion t,card_biUnion_le.trans (sum_le_sum (fun i _ => k i)),?_⟩
  rintro z ⟨i,m,a⟩
  exact mem_biUnion.mpr ⟨i,m,ht i z a⟩

theorem Budget.times {I : Type} (s : Finset I) (p : I → Cell → Prop) (k : ℕ)
    (h : ∀ i, Budget (p i) k) :
    Budget (fun z => ∃ i ∈ s, p i z) (s.card*k) := by
  simpa using Budget.sum s p (fun _ => k) h

theorem Budget.fin {d} (p : Fin d → Cell → Prop) (k : ℕ)
    (h : ∀ i, Budget (p i) k) : Budget (fun z => ∃ i, p i z) (d*k) := by
  simpa using Budget.times univ p k h

theorem Budget.rect (r c u v : ℕ) :
    Budget (fun z => r ≤ z.1 ∧ z.1 < r+u ∧ c ≤ z.2 ∧ z.2 < c+v) (u*v) :=
  ⟨Ico r (r+u) ×ˢ Ico c (c+v),by simp,fun _ h =>
    mem_product.mpr ⟨mem_Ico.mpr ⟨h.1,h.2.1⟩,mem_Ico.mpr h.2.2⟩⟩

theorem Blueprint.ties_cost :
    Budget (fun z => B.Left z ∨ B.Right z)
      (m*(B.D*(2*(2*B.L))) + n*(B.D*(2*(2*B.L+1)))) := by
  apply Budget.both
  · apply Budget.fin B.Ltie
    intro i
    have h := Budget.times (range B.D) (fun a z =>
      B.lr i+2*a ≤ z.1 ∧ z.1 < B.lr i+2*a+2 ∧ B.lcol i a ≤ z.2 ∧ z.2 < B.lcol i a+2*B.L)
      _ (fun a => Budget.rect _ _ _ _)
    rw [card_range] at h
    apply h.weaken
    rintro z ⟨a,ha,t⟩
    exact ⟨a,mem_range.mpr ha.1,by rcases t with t|t <;> omega⟩
  apply Budget.fin B.Rtie
  intro j
  let p := fun b z => B.rrow j b ≤ (z : Cell).1 ∧ z.1 < B.rrow j b+2 ∧
    ((B.rcol j b ≤ z.2 ∧ z.2 < B.rcol j b+B.L) ∨
     (B.single j b ≤ z.2 ∧ z.2 < B.single j b+(B.L+1)))
  have h := Budget.times (range B.D) p (2*(2*B.L+1)) (by
    intro b
    rw [show 2*(2*B.L+1) = 2*B.L + 2*(B.L+1) by omega]
    apply ((Budget.rect (B.rrow j b) (B.rcol j b) 2 B.L).both
      (Budget.rect (B.rrow j b) (B.single j b) 2 (B.L+1))).weaken
    rintro z ⟨a,c,r|r⟩
    · exact .inl ⟨a,c,r⟩
    exact .inr ⟨a,c,r⟩)
  rw [card_range] at h
  apply h.weaken
  rintro z ⟨b,hb,_,t⟩
  refine ⟨b,mem_range.mpr hb,?_⟩
  unfold p
  unfold mid at t
  rcases t with t|t <;> omega

theorem Blueprint.gate_cost : Budget B.Gates (l*(B.D*(4*B.L))) := by
  apply Budget.fin B.Chunk
  intro i
  have h := Budget.times (range B.D) (fun b z =>
    B.lr (B.gate i) ≤ z.1 ∧ z.1 < B.lr (B.gate i)+4 ∧
    B.mid B.hub b+i.val*B.L ≤ z.2 ∧ z.2 < B.mid B.hub b+i.val*B.L+B.L)
    _ (fun _ => Budget.rect _ _ _ _)
  rw [card_range] at h
  apply h.weaken
  rintro z ⟨a,b,⟨f,_⟩,v,u,c,d⟩
  rw [Nat.add_mul,one_mul] at d
  exact ⟨b,mem_range.mpr v,by omega⟩

theorem Blueprint.site_cost : Budget B.Ordinary (B.G.card*B.D^2) := by
  refine ⟨univ.image B.coord,card_image_le.trans_eq ?_,?_⟩
  · simp [Input,Fintype.card_prod,pow_two]
  rintro z ⟨e,he,a,ha,b,hb,rfl⟩
  exact mem_image.mpr ⟨(⟨e,he⟩,⟨a,ha⟩,⟨b,hb⟩),mem_univ _,rfl⟩

theorem Blueprint.end_cost {b} (e : B.End b) : Budget (fun z =>
    (B.X.code z.1 = 2*b ∧ Band B.last (B.Y.code z.2)) ∨ ∃ t ∈ B.boxes b, t.inside z)
    (B.height b*B.Y.total + (B.last-3)*(B.groups*(B.L*B.L))) := by
  have hb := B.end_valid e
  apply Budget.both
  · apply (Budget.rect (B.r b) 0 (B.height b) B.Y.total).weaken
    rintro z ⟨hr,s,_,u,e⟩
    have h := (B.rlevel hb _).mp hr
    have := B.Y.bound (i := 2*s+1) (by change _ < 2*B.last+1; omega) e
    omega
  have h := Budget.times (Icc 2 (B.last-2)) (fun s z =>
    ∃ k ∈ range B.groups, (B.box b s k).inside z) _ (fun s =>
      Budget.times (range B.groups) (fun k => (B.box b s k).inside) (B.L*B.L)
        (fun _ => Budget.rect _ _ _ _))
  have := B.late
  have := B.early
  rw [card_range,Nat.card_Icc,show B.last-2+1-2=B.last-3 by omega] at h
  apply h.weaken
  rintro z ⟨t,ht,hi⟩
  obtain ⟨s,u,v,k,a,rfl⟩ := B.box_mem.mp ht
  exact ⟨s,mem_Icc.mpr (by omega),k,mem_range.mpr a,hi⟩


end
end Patterns.Array
