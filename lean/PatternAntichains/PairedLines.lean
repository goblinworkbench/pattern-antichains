import PatternAntichains.RoughBound

/-! For typical pairs keep both tests at each vertex and alternative.
A block may have one or two tests. Distinct blocks are independent after
conditioning on both solutions. -/
namespace Patterns.Trial
open Finset Matching Moment Sites Far
open scoped Classical
noncomputable section

variable {C V : Type} [Fintype C] [Fintype V] [DecidableEq C] [DecidableEq V] {D : ℕ}
variable (A : Experiment C V D) (g : Graph C V) (x u : Draw (C × V) D)

def few (g : Graph C V) (x u : Draw (C × V) D) :=
  ¬ badThree (((univ.filter fun j => x.2 j = u.2 j),
    (univ.filter fun i => x.1 i = u.1 i)),g)

theorem overlap_two (h : few g x u) (k : Alt (C × V) D) :
    (line g x k ∩ line g u k).card ≤ 2 := by
  rcases k with ⟨i|j,a⟩
  · let R := univ.filter fun j => x.2 j = u.2 j
    have bound : (rightN g i ∩ R).card ≤ 2 := by
      by_contra! large
      exact h (.inl (mem_filter.mpr ⟨mem_univ _,i,mem_filter.mpr ⟨mem_univ _,large⟩⟩))
    let image := (rightN g i ∩ R).image fun j => ((i,j),a.val,(x.2 j).val)
    have sub : line g x (.inl i,a) ∩ line g u (.inl i,a) ⊆ image := by
      intro z hz
      obtain ⟨hz,hw⟩ := mem_inter.mp hz
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hz
      have eq := ((left_line _ _ _ _ _).mp hw).2.2.2
      exact mem_image_of_mem _ (mem_inter.mpr ⟨hj,mem_filter.mpr ⟨mem_univ _,Fin.ext eq⟩⟩)
    exact (card_le_card sub).trans (card_image_le.trans bound)
  · let L := univ.filter fun i => x.1 i = u.1 i
    have bound : (leftN g j ∩ L).card ≤ 2 := by
      by_contra! large
      exact h (.inr (mem_filter.mpr ⟨mem_univ _,j,mem_filter.mpr ⟨mem_univ _,large⟩⟩))
    let image := (leftN g j ∩ L).image fun i => ((i,j),(x.1 i).val,a.val)
    have sub : line g x (.inr j,a) ∩ line g u (.inr j,a) ⊆ image := by
      intro z hz
      obtain ⟨hz,hw⟩ := mem_inter.mp hz
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
      have eq := ((right_line _ _ _ _ _).mp hw).2.2.1
      exact mem_image_of_mem _ (mem_inter.mpr ⟨hi,mem_filter.mpr ⟨mem_univ _,Fin.ext eq⟩⟩)
    exact (card_le_card sub).trans (card_image_le.trans bound)

def Model.keys := A.keep x u ∪ A.keep u x

/-- Repeat the other test if only one draw has a retained lower line. -/
def Model.pickLine (k : Alt (C × V) D) :=
  if k ∈ A.keep x u then line g x k else line g u k

def Model.blockSet (k : Alt (C × V) D) := A.pickLine g x u k ∪ A.pickLine g u x k

def Model.paired := blocks (space (edgeSet g) D) A.p (forced g x u)
    (A.pickLine g x u) (A.pickLine g u x) (A.keys x u)

theorem Model.block_mem {k z} (hk : k ∈ A.keys x u) :
    z ∈ A.blockSet g x u k ↔
      (k ∈ A.keep x u ∧ z ∈ line g x k) ∨ (k ∈ A.keep u x ∧ z ∈ line g u k) := by
  have := mem_union.mp hk
  by_cases l : k ∈ A.keep x u <;> by_cases r : k ∈ A.keep u x <;>
    simp_all [Model.blockSet, Model.pickLine]

theorem Model.block_sub {k} (hk : k ∈ A.keys x u) :
    A.blockSet g x u k ⊆ space (edgeSet g) D := by
  intro z hz
  rcases (A.block_mem g x u hk).mp hz with ⟨_,m⟩|⟨_,m⟩
  · exact line_sub g x k m
  · exact line_sub g u k m

theorem Model.block_off {k} (hk : k ∈ A.keys x u) :
    Disjoint (forced g x u) (A.blockSet g x u k) := by
  apply disjoint_left.mpr
  intro z hz h
  rcases (A.block_mem g x u hk).mp h with ⟨m,l⟩|⟨m,l⟩
  · exact disjoint_left.mp (A.keep_off g x u m) hz l
  · rw [forced,union_comm] at hz
    exact disjoint_left.mp (A.keep_off g u x m) hz l

theorem Model.block_sep {k l} (hk : k ∈ A.keys x u) (hl : l ∈ A.keys x u) (ne : k ≠ l) :
    Disjoint (A.blockSet g x u k) (A.blockSet g x u l) := by
  apply disjoint_left.mpr
  intro z hz hw
  rcases (A.block_mem g x u hk).mp hz with ⟨a,b⟩|⟨a,b⟩ <;>
    rcases (A.block_mem g x u hl).mp hw with ⟨_,m⟩|⟨_,m⟩
  · exact disjoint_left.mp (A.keep_disjoint g x u a ne) b m
  · exact ne (line_meet g x u (mem_filter.mp a).2 b m).1
  · exact ne (line_meet g u x (mem_filter.mp a).2 b m).1
  · exact disjoint_left.mp (A.keep_disjoint g u x a ne) b m

theorem Model.pick_size (k) : (A.pickLine g x u k).card = Fintype.card C := by
  unfold Model.pickLine
  split <;> exact line_size _ _ _

theorem Model.pick_overlap (h : few g x u) {k} (hk : k ∈ A.keys x u)
    (ne : A.pickLine g x u k ≠ A.pickLine g u x k) :
    (A.pickLine g x u k ∩ A.pickLine g u x k).card ≤ 2 := by
  have both : k ∈ A.keep x u ∧ k ∈ A.keep u x := by
    rcases mem_union.mp hk with m|m
    · refine ⟨m,?_⟩
      by_contra n
      apply ne
      simp [Model.pickLine,m,n]
    · refine ⟨?_,m⟩
      by_contra n
      apply ne
      simp [Model.pickLine,m,n]
  rw [Model.pickLine,Model.pickLine,if_pos both.1,if_pos both.2]
  exact overlap_two g x u h k

theorem Model.paired_upper :
    conditional A.tables (edgeSet g) (space (edgeSet g) D) A.p (assignment x) (assignment u) ≤
      A.paired g x u / A.p^(forced g x u).card := by
  have test (v w : Draw (C × V) D) (t)
      (a : canon A.tables (edgeSet g) t (assignment v))
      (b : canon A.tables (edgeSet g) t (assignment w)) (k) (hk : k ∈ A.keys v w) :
      ¬ A.pickLine g v w k ⊆ t := by
    unfold Model.pickLine
    split
    · next h => exact ((A.stable_iff g v t).mp (A.stable_of_canon g t a)).2.2 k (mem_filter.mp h).1
    · next h =>
      exact ((A.stable_iff g w t).mp (A.stable_of_canon g t b)).2.2 k
        (mem_filter.mp ((mem_union.mp hk).resolve_left h)).1
  refine (A.conditional_le g x u (fun t => ∀ k ∈ A.keys x u,
    ¬A.pickLine g x u k ⊆ t ∧ ¬A.pickLine g u x k ⊆ t)
    (fun t a b k hk => ⟨test x u t a b k hk,test u x t b a k (by
      rw [Model.keys,union_comm]; exact hk)⟩)).trans_eq ?_
  apply congrArg (fun n : ℝ => n / A.p^(forced g x u).card)
  unfold Model.paired blocks
  apply sum_congr _ (fun _ _ => rfl)
  ext w
  simp only [mem_filter]

end
end Patterns.Trial
