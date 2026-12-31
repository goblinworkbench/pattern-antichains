import PatternAntichains.NearEdges
import PatternAntichains.FirstPoisson

/-! The conditional cost of changing a specified pair of label vectors.
The single-change restrictions of the first vector stay in the estimate. -/
namespace Patterns.Trial
open Finset Matching Moment Sites Agreement
open scoped Classical
noncomputable section

variable {C V : Type} [Fintype C] [Fintype V] [DecidableEq C] [DecidableEq V] {D : ℕ}
variable (g : Graph C V) (x u : Draw (C × V) D)

theorem new_sites :
    (required g u \ required g x).card + edges (diff x u).1 (diff x u).2 g =
      Fintype.card C * distance (diff x u) := by
  have a := card_sdiff_add_card_inter (required g u) (required g x)
  rw [required,required,shared,used_card,used_card] at a
  have total : (edgeSet g).card + (block (edgeSet g) (diff x u)).card =
      Fintype.card C * distance (diff x u) +
        (internal (edgeSet g) (assignment u).1 (assignment u).2
          (assignment x).1 (assignment x).2).card := by
    let S := (diff x u).1
    let T := (diff x u).2
    have left : ((edgeSet g).filter fun e => e.1 ∈ S).card = Fintype.card C * S.card := by
      have h := left_regular_sum g (fun i => if i ∈ S then 1 else 0)
      simp at h
      exact_mod_cast h
    have right : ((edgeSet g).filter fun e => e.2 ∈ T).card = Fintype.card C * T.card := by
      have h := right_regular_sum g (fun i => if i ∈ T then 1 else 0)
      simp at h
      exact_mod_cast h
    rw [distance,mul_add,← left,← right,block,internal,
      show (edgeSet g).card = ∑ _ ∈ edgeSet g, (1:ℕ) by simp]
    simp only [card_filter,← sum_add_distrib,S,T,diff,assignment,mem_filter,
      mem_univ,true_and,Function.comp_apply,Fin.val_inj]
    apply sum_congr rfl
    intro e _
    split_ifs <;> simp_all
  rw [card_block] at total
  unfold required
  omega

def masked (p : ℝ) (k e : ℕ) : ℝ := if 2*k ≤ 3*e then p⁻¹^e else 0

theorem masked_nonneg {p : ℝ} (hp : 0 ≤ p) (k e : ℕ) : 0 ≤ masked p k e := by
  unfold masked
  split <;> positivity

variable (A : Experiment C V D)

theorem Model.stable_nonneg : 0 ≤ A.stableWeight g x :=
  sum_nonneg fun _ ht => mass_nonneg (fun _ _ => ⟨A.pos.le,A.lt.le⟩) (mem_filter.mp ht).1

theorem Model.new_mass (hx : A.valid x) :
    A.jointCanon (edgeSet g) x u ≤ A.stableWeight g x * A.p^(required g u \ required g x).card := by
  rw [A.stable_sieve g x hx]
  refine le_trans ?_ (sieve_force_le A.pos.le A.lt.le (used_sub (edgeSet g) x)
    (sdiff_subset.trans (used_sub (edgeSet g) u)) disjoint_sdiff_self_right ?_)
  · apply sum_le_sum_of_subset_of_nonneg
    · intro t ht
      obtain ⟨ht,h₁,h₂⟩ := mem_filter.mp ht
      obtain ⟨_,f,lo⟩ := (A.stable_iff g x t).mp (A.stable_of_canon g t h₁)
      have h := ((A.solves_iff g u t).mp h₂.valid).2
      refine mem_filter.mpr ⟨ht,union_subset f (sdiff_subset.trans h),?_⟩
      intro b hb
      obtain ⟨k,hk,rfl⟩ := mem_image.mp hb
      exact lo k hk
    · exact fun _ ht _ => mass_nonneg (fun _ _ => ⟨A.pos.le,A.lt.le⟩) (mem_filter.mp ht).1
  · intro b hb
    obtain ⟨k,_,rfl⟩ := mem_image.mp hb
    exact line_sub g x k

theorem Model.near_pair_le :
    A.jointCanon (edgeSet g) x u ≤ A.stableWeight g x *
      (A.q^distance (diff x u) * masked A.p (distance (diff x u))
        (edges (diff x u).1 (diff x u).2 g)) := by
  by_cases h : ∃ t, canon A.tables (edgeSet g) t (assignment x) ∧
      canon A.tables (edgeSet g) t (assignment u)
  · obtain ⟨t,hx,hu⟩ := h
    rw [masked,if_pos (A.near_edges g hx hu),Model.q,← pow_mul,← new_sites,pow_add,
      inv_pow,mul_inv_cancel_right₀ (pow_ne_zero _ A.pos.ne')]
    exact A.new_mass g x u (A.available _ hx)
  refine le_trans (le_of_eq ?_) (mul_nonneg (A.stable_nonneg g x)
    (mul_nonneg (pow_nonneg A.q_pos.le _) (masked_nonneg A.pos.le _ _)))
  exact sum_eq_zero fun t ht => (h ⟨t,(mem_filter.mp ht).2⟩).elim

end
end Patterns.Trial
