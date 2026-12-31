import PatternAntichains.ActualLines

/-! Before the double changes, the expected count is exactly M₁. -/
namespace Patterns.Trial
open Finset Matching Moment Sites Far Function
open scoped Classical
noncomputable section

variable {C V : Type} [Fintype C] [Fintype V] [DecidableEq C] [DecidableEq V] {D : ℕ}
variable (A : Experiment C V D) (g : Graph C V) (x : Draw (C × V) D)
variable (t : Table (C × V) (C × V))

def Model.openTable := system A.tables (edgeSet g) t

def Model.stable (w : Assignment (C × V) (C × V)) :=
  (A.openTable g t).Solves w.1 w.2 ∧
  (∀ i a, a < w.1 i → ¬(A.openTable g t).Solves (update w.1 i a) w.2) ∧
  (∀ j b, b < w.2 j → ¬(A.openTable g t).Solves w.1 (update w.2 j b))

theorem Model.stable_of_canon {w} (h : canon A.tables (edgeSet g) t w) :
    A.stable g t w := ⟨h.valid,h.singleLeft,h.singleRight⟩

theorem Model.solves_iff :
    (A.openTable g t).Solves (assignment x).1 (assignment x).2 ↔
      A.valid x ∧ required g x ⊆ t := by
  constructor
  · intro h
    refine ⟨⟨?_,?_⟩,?_⟩
    · intro i
      obtain ⟨a,ha,e⟩ := mem_image.mp (h.1 i)
      exact Fin.ext e ▸ ha
    · intro j
      obtain ⟨b,hb,e⟩ := mem_image.mp (h.2.1 j)
      exact Fin.ext e ▸ hb
    · intro z hz
      obtain ⟨⟨i,j⟩,e,rfl⟩ := mem_image.mp hz
      exact h.2.2 i j e
  · rintro ⟨⟨l,r⟩,h⟩
    exact ⟨fun i => mem_image_of_mem _ (l i), fun j => mem_image_of_mem _ (r j),
      fun i j e => h (mem_image_of_mem _ (show (i,j) ∈ edgeSet g from e))⟩

theorem Model.switch_left
    (h : (A.openTable g t).Solves (assignment x).1 (assignment x).2)
    (i) (a : Fin D) (ha : a ∈ A.left.labels i) :
    (A.openTable g t).Solves (update (assignment x).1 i a.val) (assignment x).2 ↔
      line g x (.inl i,a) ⊆ t := by
  constructor
  · intro hs z hz
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hz
    have m := hs.2.2 i j ((right_iff _ _ _).mp hj)
    rw [update_self] at m
    exact m
  · intro hl
    refine ⟨?_,h.2.1,?_⟩
    · intro v
      by_cases he : v = i
      · subst v; rw [update_self]; exact mem_image_of_mem _ ha
      · rw [update_of_ne he]; exact h.1 v
    · intro v j hv
      by_cases he : v = i
      · subst v; rw [update_self]; exact hl (mem_image_of_mem _ ((right_iff _ _ _).mpr hv))
      · rw [update_of_ne he]; exact h.2.2 v j hv

theorem Model.switch_right
    (h : (A.openTable g t).Solves (assignment x).1 (assignment x).2)
    (j) (b : Fin D) (hb : b ∈ A.right.labels j) :
    (A.openTable g t).Solves (assignment x).1 (update (assignment x).2 j b.val) ↔
      line g x (.inr j,b) ⊆ t := by
  constructor
  · intro hs z hz
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
    have m := hs.2.2 i j ((left_iff _ _ _).mp hi)
    rw [update_self] at m
    exact m
  · intro hl
    refine ⟨h.1,?_,?_⟩
    · intro v
      by_cases he : v = j
      · subst v; rw [update_self]; exact mem_image_of_mem _ hb
      · rw [update_of_ne he]; exact h.2.1 v
    · intro i v hv
      by_cases he : v = j
      · subst v; rw [update_self]; exact hl (mem_image_of_mem _ ((left_iff _ _ _).mpr hv))
      · rw [update_of_ne he]; exact h.2.2 i v hv

theorem Model.stable_iff :
    A.stable g t (assignment x) ↔ A.valid x ∧ required g x ⊆ t ∧
      ∀ k ∈ A.lower x, ¬line g x k ⊆ t := by
  constructor
  · rintro ⟨sol,l,r⟩
    obtain ⟨a,b⟩ := (A.solves_iff g x t).mp sol
    refine ⟨a,b,?_⟩
    rintro ⟨i|j,c⟩ hc hl
    · obtain ⟨m,n⟩ := (A.mem_lower x _).mp hc
      exact l i c.val n ((A.switch_left g x t sol i c m).mpr hl)
    · obtain ⟨m,n⟩ := (A.mem_lower x _).mp hc
      exact r j c.val n ((A.switch_right g x t sol j c m).mpr hl)
  · rintro ⟨a,b,hl⟩
    have sol := (A.solves_iff g x t).mpr ⟨a,b⟩
    refine ⟨sol,?_,?_⟩
    · intro i v hv h
      have m := h.1 i
      rw [update_self] at m
      obtain ⟨c,hc,rfl⟩ := mem_image.mp m
      exact hl (.inl i,c) ((A.mem_lower _ _).mpr ⟨hc,hv⟩) ((A.switch_left g x t sol i c hc).mp h)
    · intro j v hv h
      have m := h.2.1 j
      rw [update_self] at m
      obtain ⟨c,hc,rfl⟩ := mem_image.mp m
      exact hl (.inr j,c) ((A.mem_lower _ _).mpr ⟨hc,hv⟩) ((A.switch_right g x t sol j c hc).mp h)

/-- Product law for all lower lines, including noncontiguous label sets. -/
theorem Model.stable_mass :
    (∑ t ∈ (space (edgeSet g) D).powerset with A.stable g t (assignment x),
      siteWeight (space (edgeSet g) D) A.p t) =
      if A.valid x then A.p^(Fintype.card C * Fintype.card (C × V)) *
        A.base (assignment x) else 0 := by
  simp_rw [A.stable_iff g x]
  by_cases hv : A.valid x
  · simp only [hv,true_and,if_true]
    have h := disjoint_lines A.pos (line g x) (A.lower x) (fun k _ => line_size g x k)
      (used_sub (edgeSet g) x) (fun k _ => line_sub g x k)
      (fun k hk => line_off g x x k ((A.mem_lower _ _).mp hk).2.ne) (by
        intro k hk l _ ne
        exact disjoint_left.mpr fun _ ha hb =>
          ne (line_meet g x x ((A.mem_lower _ _).mp hk).2.ne ha hb).1)
    rw [div_eq_iff (pow_ne_zero _ A.pos.ne'),used_card,card_edgeSet,A.lower_card,mul_comm] at h
    refine Eq.trans ?_ h
    apply sum_congr _ (fun _ _ => rfl)
    ext t
    simp only [mem_filter,required]
  · simp [hv]

/-- First moment of solutions with no improving single move. -/
theorem Model.stable_first :
    (∑ t ∈ (space (edgeSet g) D).powerset, siteWeight (space (edgeSet g) D) A.p t *
      number (assignments (C × V) D) (A.stable g) t) = A.M₁ := by
  rw [← A.single_sum, sum_filter]
  simp_rw [← A.stable_mass g]
  simp only [sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro t _
  rw [number,← sum_boole, mul_sum,assignments,sum_image assignment_injective.injOn]
  apply sum_congr rfl
  intro x _
  split <;> simp

/-- Dropping double-change prohibitions gives a graph-uniform upper bound. -/
theorem Model.first_le : A.moment (edgeSet g) 1 ≤ A.M₁ := by
  rw [← A.stable_first g, Model.moment]
  apply sum_le_sum
  intro t ht
  rw [pow_one]
  refine mul_le_mul_of_nonneg_left ?_
    (Agreement.mass_nonneg (fun _ _ => ⟨A.pos.le,A.lt.le⟩) ht)
  apply Nat.cast_le.mpr
  apply card_le_card
  intro w hw
  exact mem_filter.mpr ⟨(mem_filter.mp hw).1,A.stable_of_canon g t (mem_filter.mp hw).2⟩

end
end Patterns.Trial
