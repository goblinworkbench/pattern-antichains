import PatternAntichains.SingleChanges

/-! Dropping lower lines for a pair of assignments (§6.5, Step 1). -/
namespace Patterns.Trial
open Finset Matching Moment Sites Far
open scoped Classical
noncomputable section

variable {C V : Type} [Fintype C] [Fintype V] [DecidableEq C] [DecidableEq V] {D : ℕ}
variable (A : Experiment C V D) (g : Graph C V) (x u : Draw (C × V) D)

def Model.keep := (A.lower x).filter fun k => k.2 ≠ current u k.1

def Model.secondKeep :=
  A.keep u x \ (danger g x u ×ˢ (univ : Finset (Fin D)))

def Model.tests := (A.keep x u).disjSum (A.secondKeep g x u)

def testLine := Sum.elim (line g x) (line g u)
def forced := required g x ∪ required g u

omit [DecidableEq C] [DecidableEq V] in
theorem Model.keep_card :
    A.singles (assignment x) ≤ (A.keep x u).card + 2 * Fintype.card (C × V) := by
  let J := univ.image fun i : Vertex (C × V) => (i,current u i)
  have sub : A.lower x ⊆ A.keep x u ∪ J := by
    intro k hk
    by_cases h : k.2 = current u k.1
    · exact mem_union_right _ (mem_image.mpr ⟨k.1,mem_univ _,Prod.ext rfl h.symm⟩)
    · exact mem_union_left _ (mem_filter.mpr ⟨hk,h⟩)
  rw [← A.lower_card]
  refine (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add_left ?_ _))
  apply card_image_le.trans
  rw [card_univ,Fintype.card_sum,two_mul]

theorem Model.tests_card :
    A.singles (assignment x) + A.singles (assignment u) ≤
      (A.tests g x u).card + (4 * Fintype.card (C × V) + D * (danger g x u).card) := by
  have one := A.keep_card x u
  have two := A.keep_card u x
  have three : (A.keep u x).card ≤ (A.secondKeep g x u).card + D * (danger g x u).card := by
    unfold Model.secondKeep
    have h := card_sdiff_add_card_inter (A.keep u x) (danger g x u ×ˢ (univ : Finset (Fin D)))
    have e := card_le_card (inter_subset_right :
      A.keep u x ∩ (danger g x u ×ˢ (univ : Finset (Fin D))) ⊆ _)
    rw [card_product,card_univ,Fintype.card_fin,mul_comm] at e
    omega
  rw [Model.tests,card_disjSum]
  omega

theorem forced_sub : forced g x u ⊆ space (edgeSet g) D :=
  union_subset (used_sub _ _) (used_sub _ _)

theorem Model.keep_off {k} (hk : k ∈ A.keep x u) :
    Disjoint (forced g x u) (line g x k) := by
  obtain ⟨hx,hu⟩ := mem_filter.mp hk
  exact disjoint_union_left.mpr ⟨line_off g x x k ((A.mem_lower x _).mp hx).2.ne,
    line_off g x u k hu⟩

theorem Model.test_off {k} (hk : k ∈ A.tests g x u) :
    Disjoint (forced g x u) (testLine g x u k) := by
  rcases k with k|k
  · exact A.keep_off g x u (inl_mem_disjSum.mp hk)
  · rw [forced,union_comm]
    exact A.keep_off g u x (mem_sdiff.mp (inr_mem_disjSum.mp hk)).1

theorem Model.cross_disjoint {k l} (hk : k ∈ A.keep x u) (hl : l ∈ A.secondKeep g x u) :
    Disjoint (line g x k) (line g u l) := by
  apply disjoint_left.mpr
  intro z h k'
  obtain ⟨rfl,bad⟩ := line_meet g x u (mem_filter.mp hk).2 h k'
  exact (mem_sdiff.mp hl).2 (mem_product.mpr ⟨bad,mem_univ _⟩)

theorem Model.keep_disjoint {k l} (hk : k ∈ A.keep x u) (hne : k ≠ l) :
    Disjoint (line g x k) (line g x l) := by
  have ne := ((A.mem_lower x k).mp (mem_filter.mp hk).1).2.ne
  exact disjoint_left.mpr fun _ h m => hne (line_meet g x x ne h m).1

theorem Model.tests_disjoint {k l} (hk : k ∈ A.tests g x u) (hl : l ∈ A.tests g x u)
    (hne : k ≠ l) : Disjoint (testLine g x u k) (testLine g x u l) := by
  rcases k with k|k <;> rcases l with l|l
  · exact A.keep_disjoint g x u (inl_mem_disjSum.mp hk) (fun h => hne (congrArg _ h))
  · exact A.cross_disjoint g x u (inl_mem_disjSum.mp hk) (inr_mem_disjSum.mp hl)
  · exact (A.cross_disjoint g x u (inl_mem_disjSum.mp hl) (inr_mem_disjSum.mp hk)).symm
  · exact A.keep_disjoint g u x (mem_sdiff.mp (inr_mem_disjSum.mp hk)).1
      (fun h => hne (congrArg _ h))

theorem Model.test_avoid {t} (hx : canon A.tables (edgeSet g) t (assignment x))
    (hu : canon A.tables (edgeSet g) t (assignment u)) {k} (hk : k ∈ A.tests g x u) :
    ¬testLine g x u k ⊆ t := by
  rcases k with k|k
  · exact ((A.stable_iff g x t).mp (A.stable_of_canon g t hx)).2.2 k
      (mem_filter.mp (inl_mem_disjSum.mp hk)).1
  · exact ((A.stable_iff g u t).mp (A.stable_of_canon g t hu)).2.2 k
      (mem_filter.mp (mem_sdiff.mp (inr_mem_disjSum.mp hk)).1).1

/-- Compare a conditional canonicality event with any event implied by
the two canonical predicates, after forcing both solutions. -/
theorem Model.conditional_le (P : Table (C × V) (C × V) → Prop)
    (imp : ∀ t, canon A.tables (edgeSet g) t (assignment x) →
      canon A.tables (edgeSet g) t (assignment u) → P t) :
    conditional A.tables (edgeSet g) (space (edgeSet g) D) A.p (assignment x) (assignment u) ≤
    (∑ t ∈ (space (edgeSet g) D).powerset with forced g x u ⊆ t ∧ P t,
      Agreement.mass (space (edgeSet g) D) (fun _ => A.p) t) / A.p^(forced g x u).card := by
  let s := space (edgeSet g) D
  have den : (∑ t ∈ s.powerset with used (edgeSet g) (assignment x).1 (assignment x).2 ⊆ t ∧
        used (edgeSet g) (assignment u).1 (assignment u).2 ⊆ t, siteWeight s A.p t) =
      A.p^(forced g x u).card := by
    refine Eq.trans ?_ (force_const A.p (forced_sub g x u))
    apply sum_congr _ (fun _ _ => rfl)
    ext t
    simp only [mem_filter,forced,required,union_subset_iff,s]
  rw [conditional,den]
  refine div_le_div_of_nonneg_right ?_ (pow_nonneg A.pos.le _)
  apply sum_le_sum_of_subset_of_nonneg
  · intro t ht
    simp only [mem_filter] at ht ⊢
    obtain ⟨ht,⟨a,b⟩,c,d⟩ := ht
    exact ⟨ht,union_subset a b,imp t c d⟩
  · intro t ht _
    exact Agreement.mass_nonneg (fun _ _ => ⟨A.pos.le,A.lt.le⟩) (mem_filter.mp ht).1

theorem Model.disjoint_bound :
    conditional A.tables (edgeSet g) (space (edgeSet g) D) A.p (assignment x) (assignment u) ≤
      (1 - A.q) ^ (A.tests g x u).card := by
  refine (A.conditional_le g x u (fun t => ∀ k ∈ A.tests g x u, ¬testLine g x u k ⊆ t)
    (fun _ h h' _ hk => A.test_avoid g x u h h' hk)).trans_eq ?_
  have size (k) (_ : k ∈ A.tests g x u) : (testLine g x u k).card = Fintype.card C := by
    cases k with
    | inl i => exact line_size g x i
    | inr i => exact line_size g u i
  have sub (k) (_ : k ∈ A.tests g x u) : testLine g x u k ⊆ space (edgeSet g) D := by
    cases k with
    | inl i => exact line_sub g x i
    | inr i => exact line_sub g u i
  have t := disjoint_lines A.pos (testLine g x u) (A.tests g x u) size (forced_sub g x u) sub
    (fun _ hk => A.test_off g x u hk) (fun _ hk _ hl => A.tests_disjoint g x u hk hl)
  refine Eq.trans ?_ t
  apply congrArg (fun n : ℝ => n / A.p^(forced g x u).card)
  apply sum_congr _ (fun _ _ => rfl)
  ext w
  simp only [mem_filter]

end
end Patterns.Trial
