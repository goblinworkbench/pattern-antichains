import PatternAntichains.SingleChanges

/-! Canonical counts detect existence, and the off-diagonal support
excludes assignments at Hamming distance one or two. -/
namespace Patterns
open Finset Function
open scoped Classical
noncomputable section

namespace TableSystem
variable {L R : Type} [DecidableEq L] [Fintype L] [DecidableEq R] [Fintype R]
variable (P : TableSystem L R)

theorem sum_update_lt (x : L → ℕ) (i : L) (a : ℕ) (ha : a < x i) :
    (∑ v, update x i a v) < ∑ v, x v := by
  apply sum_lt_sum _ ⟨i,mem_univ i,by simpa using ha⟩
  intro j _
  by_cases h : j = i
  · subst j; simpa using ha.le
  · rw [update_of_ne h]

/-- First minimize the sum on the left, then minimize the sum on the
right among those minimizers. No finite bound on the labels is needed. -/
theorem exists_canonical (sol : ∃ x y, P.Solves x y) : ∃ x y, P.Canonical x y := by
  let first := fun n : ℕ => ∃ x y, P.Solves x y ∧ (∑ i, x i) = n
  have hasFirst : ∃ n, first n := by
    obtain ⟨x,y,h⟩ := sol
    exact ⟨_,x,y,h,rfl⟩
  let last := fun m : ℕ => ∃ x y, P.Solves x y ∧ (∑ i, x i) = Nat.find hasFirst ∧
    (∑ j, y j) = m
  have hasLast : ∃ m, last m := by
    obtain ⟨x,y,h,e⟩ := Nat.find_spec hasFirst
    exact ⟨_,x,y,h,e,rfl⟩
  obtain ⟨x,y,h,l,r⟩ := Nat.find_spec hasLast
  have minimal (i a) (lt : a < x i) (z : R → ℕ) : ¬P.Solves (update x i a) z :=
    fun hz => Nat.find_min hasFirst ((sum_update_lt x i a lt).trans_eq l)
      ⟨_,z,hz,rfl⟩
  refine ⟨x,y,h,fun i a lt => minimal i a lt y,?_,fun i _ a _ _ lt _ => minimal i a lt _⟩
  intro j b lt hz
  exact Nat.find_min hasLast ((sum_update_lt y j b lt).trans_eq r) ⟨x,_,hz,l,rfl⟩

/-- Use both halves of the component exclusion: first obtain a differing
edge, then exhibit a third distinct vertex in its component. -/
theorem distance_three {x u : L → ℕ} {y v : R → ℕ}
    (hx : P.Canonical x y) (hu : P.Canonical u v) (ne : (x,y) ≠ (u,v)) :
    3 ≤ (univ.filter fun i => x i ≠ u i).card + (univ.filter fun j => y j ≠ v j).card := by
  obtain ⟨l,r,e⟩ := no_small_components hx hu
  have pair : ∃ i j, P.edge i j ∧ x i ≠ u i ∧ y j ≠ v j := by
    by_cases h : x = u
    · have diff : y ≠ v := fun f => ne (Prod.ext h f)
      obtain ⟨j,hj⟩ := Function.ne_iff.mp diff
      obtain ⟨i,edge,hi⟩ := r j hj
      exact ⟨i,j,edge,hi,hj⟩
    · obtain ⟨i,hi⟩ := Function.ne_iff.mp h
      obtain ⟨j,edge,hj⟩ := l i hi
      exact ⟨i,j,edge,hi,hj⟩
  obtain ⟨i,j,edge,hi,hj⟩ := pair
  let S := univ.filter fun i => x i ≠ u i
  let T := univ.filter fun j => y j ≠ v j
  have a : i ∈ S := mem_filter.mpr ⟨mem_univ _,hi⟩
  have b : j ∈ T := mem_filter.mpr ⟨mem_univ _,hj⟩
  change 3 ≤ S.card + T.card
  rcases e i j edge hi hj with ⟨k,_,kj,hk⟩|⟨k,_,ki,hk⟩
  · have s := card_pos.mpr (show S.Nonempty from ⟨i,a⟩)
    have t := card_le_card (show {k,j} ⊆ T from insert_subset_iff.mpr
      ⟨mem_filter.mpr ⟨mem_univ _,hk⟩,singleton_subset_iff.mpr b⟩)
    rw [card_pair kj] at t
    omega
  · have t := card_pos.mpr (show T.Nonempty from ⟨j,b⟩)
    have s := card_le_card (show {k,i} ⊆ S from insert_subset_iff.mpr
      ⟨mem_filter.mpr ⟨mem_univ _,hk⟩,singleton_subset_iff.mpr a⟩)
    rw [card_pair ki] at s
    omega

end TableSystem

namespace Trial
open Matching Moment
variable {C V : Type} [Fintype C] [Fintype V] [DecidableEq C] [DecidableEq V] {D : ℕ}
variable (A : Experiment C V D) (g : Graph C V)

theorem Model.positive_iff (t) :
    0 < number (assignments (C × V) D) (canon A.tables (edgeSet g)) t ↔
      ∃ x y, (A.openTable g t).Solves x y := by
  rw [number,Nat.cast_pos,card_pos]
  constructor
  · rintro ⟨w,hw⟩
    simp only [mem_filter] at hw
    exact ⟨w.1,w.2,hw.2.valid⟩
  · intro sol
    obtain ⟨x,y,h⟩ := TableSystem.exists_canonical _ sol
    have l (i) : ∃ a : Fin D, a.val = x i := by
      obtain ⟨a,_,e⟩ := mem_image.mp (h.valid.1 i)
      exact ⟨a,e⟩
    have r (j) : ∃ b : Fin D, b.val = y j := by
      obtain ⟨b,_,e⟩ := mem_image.mp (h.valid.2.1 j)
      exact ⟨b,e⟩
    choose a ha using l
    choose b hb using r
    refine ⟨(x,y),?_⟩
    simp only [mem_filter]
    exact ⟨mem_image.mpr ⟨(a,b),mem_univ _,Prod.ext (funext ha) (funext hb)⟩,h⟩

theorem Model.agreement_bound {t} {x u : Draw (C × V) D}
    (a : canon A.tables (edgeSet g) t (assignment x))
    (b : canon A.tables (edgeSet g) t (assignment u)) (ne : u ≠ x) :
    agreements x u + 3 ≤ 2 * (Fintype.card (C × V) : ℝ) := by
  have h := TableSystem.distance_three _ a b (fun e => ne (assignment_injective e.symm))
  simp only [assignment, Function.comp_apply, ne_eq, Fin.val_inj] at h
  have total (v w : C × V → Fin D) :
      (univ.filter fun i => v i = w i).card + (univ.filter fun i => ¬v i = w i).card =
        Fintype.card (C × V) := by
    simpa only [sum_const,smul_eq_mul,mul_one,card_univ] using
      sum_filter_add_sum_filter_not univ (fun i => v i = w i) (fun _ => (1 : ℕ))
  have left := total x.1 u.1
  have right := total x.2 u.2
  unfold agreements
  norm_cast
  omega

theorem Model.joint_zero {x u : Draw (C × V) D} (ne : u ≠ x)
    (h : 2 * (Fintype.card (C × V) : ℝ) < agreements x u + 3) :
    A.jointCanon (edgeSet g) x u = 0 := by
  apply sum_eq_zero
  intro t ht
  simp only [mem_filter] at ht
  exact False.elim (h.not_ge (A.agreement_bound g ht.2.1 ht.2.2 ne))

/-- The exact support restriction in the near sum starts at three
disagreements. The tail estimate for larger components is separate. -/
theorem Model.near_support (H : ℝ) :
    A.near H = ∑ g : Graph C V, prob g *
      ∑ x : Draw (C × V) D, ∑ u ∈ univ.erase x with H < agreements x u ∧
        agreements x u + 3 ≤ 2 * (Fintype.card (C × V) : ℝ), A.jointCanon (edgeSet g) x u := by
  unfold Model.near
  apply sum_congr rfl
  intro g _
  congr 1
  apply sum_congr rfl
  intro x _
  rw [sum_filter,sum_filter]
  apply sum_congr rfl
  intro u hu
  by_cases h : agreements x u + 3 ≤ 2 * (Fintype.card (C × V) : ℝ)
  · simp only [h,and_true]
  · rw [A.joint_zero g (mem_erase.mp hu).1 (lt_of_not_ge h)]
    simp

end Trial
end
end Patterns
