import PatternAntichains.MoveLoss
import PatternAntichains.FirstPoisson
import PatternAntichains.TypicalLines

/-! A paired application of the conditional Poisson bound. Keep a
separate index for each copy, even for two events on the same bridge. -/
namespace Patterns.Trial
open Finset Matching Moment Sites Far
open Real (exp)
open scoped Classical
noncomputable section

variable {C V : Type} [Fintype C] [Fintype V] [DecidableEq C] [DecidableEq V] {D : ℕ}
variable (A : Experiment C V D) (g : Graph C V) (x u : Draw (C × V) D)

def Model.pairTests := (A.keep x u).image (line g x) ∪ (A.keep u x).image (line g u)

theorem Model.pairTests_sub : ∀ b ∈ A.pairTests g x u, b ⊆ space (edgeSet g) D := by
  intro b hb
  rcases mem_union.mp hb with h|h
  · obtain ⟨k,_,rfl⟩ := mem_image.mp h
    exact line_sub g x k
  · obtain ⟨k,_,rfl⟩ := mem_image.mp h
    exact line_sub g u k

theorem Model.paired_sieve :
    A.paired g x u = sieve (space (edgeSet g) D) A.p (forced g x u) (A.pairTests g x u) := by
  unfold Model.paired blocks sieve
  apply sum_congr _ (fun _ _ => rfl)
  ext t
  simp only [mem_filter,Model.pairTests,forall_mem_union,forall_mem_image]
  refine and_congr_right fun _ => and_congr_right fun _ => ⟨?_,?_⟩
  · intro h
    constructor
    · intro k hk
      simpa only [Model.pickLine,if_pos hk] using (h k (mem_union_left _ hk)).1
    · intro k hk
      simpa only [Model.pickLine,if_pos hk] using (h k (mem_union_right _ hk)).2
  · rintro ⟨a,b⟩ k hk
    constructor
    · unfold Model.pickLine
      split
      · next h => exact a h
      · next h => exact b ((mem_union.mp hk).resolve_left h)
    · unfold Model.pickLine
      split
      · next h => exact b h
      · next h => exact a ((mem_union.mp hk).resolve_right h)

theorem Model.pair_isolated {c} (hc : c ∈ A.survivors g x u) :
    A.isolated g x c (forced g x u) (A.pairTests g x u) := by
  obtain ⟨hm,l,r,dl,dr⟩ := mem_filter.mp hc
  obtain ⟨_,_,a,_,b⟩ := (A.mem_moves g x c).mp hm
  refine ⟨disjoint_union_left.mpr ⟨footprint_free g x x c a.ne b,
    footprint_free g x u c l r⟩,?_,?_⟩
  · intro s hs
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hs
    refine mem_union_left _ (mem_image_of_mem _ (mem_filter.mpr ⟨(mem_inter.mp hk).1,?_⟩))
    rcases mem_insert.mp (mem_inter.mp hk).2 with rfl|e
    · exact l
    · rw [mem_singleton.mp e]
      exact r
  · intro s hs out
    rcases mem_union.mp hs with hx|hu
    · obtain ⟨k,hk,rfl⟩ := mem_image.mp hx
      exact A.lower_remote g x hm (mem_filter.mp hk).1 out
    · obtain ⟨k,_,rfl⟩ := mem_image.mp hu
      apply disjoint_left.mpr
      intro z hz v
      rcases mem_insert.mp v with rfl|h
      · exact bridge_off g u c l r k hz
      rcases arms_meet g x u c h hz l r with p|p
      · exact dl p.2
      · exact dr p.2

abbrev Tagged (I : Type) (D : ℕ) := Change I D ⊕ Change I D

def Model.pairMoves := (A.survivors g x u).disjSum (A.survivors g u x)

def sourceDraw : Tagged (C × V) D → Draw (C × V) D :=
  Sum.elim (fun _ => x) (fun _ => u)

def untag {I : Type} : Tagged I D → Change I D := Sum.elim id id

def pairExtra (i : Tagged (C × V) D) := extra g (sourceDraw x u i) (untag i)

theorem Model.pair_degree (i : Tagged (C × V) D) :
    ((A.pairMoves g x u).filter fun j => touches (untag i) (untag j)).card ≤
      2 * (2 * Fintype.card C * D) := by
  let N := neighbors g (untag i)
  have sub : ((A.pairMoves g x u).filter fun j => touches (untag i) (untag j)) ⊆
      N.disjSum N := by
    intro j hj
    obtain ⟨m,h⟩ := mem_filter.mp hj
    rcases j with c|c
    · exact inl_mem_disjSum.mpr (mem_neighbors g (untag i)
        ((A.mem_moves g x c).mp (mem_filter.mp (inl_mem_disjSum.mp m)).1).1 h)
    · exact inr_mem_disjSum.mpr (mem_neighbors g (untag i)
        ((A.mem_moves g u c).mp (mem_filter.mp (inr_mem_disjSum.mp m)).1).1 h)
  refine (card_le_card sub).trans ?_
  rw [card_disjSum,two_mul]
  exact add_le_add (neighbors_card _ _) (neighbors_card _ _)

def Model.pairSieve := sieve (space (edgeSet g) D) A.p (forced g x u)
  (A.pairTests g x u ∪ (A.pairMoves g x u).image (pairExtra g x u))

theorem Model.pair_poisson :
    |A.pairSieve g x u - A.paired g x u *
      exp (-(A.survivingMean g x u + A.survivingMean g u x))| ≤
    A.paired g x u * A.moveError 2 := by
  have sumEq :
      (∑ i ∈ A.pairMoves g x u, A.moveRate (sourceDraw x u i) (untag i)) =
        A.survivingMean g x u + A.survivingMean g u x := by
    rw [Model.pairMoves,sum_disjSum]
    rfl
  rw [← sumEq,A.paired_sieve]
  refine A.move_poisson g (forced_sub g x u) (A.pairTests_sub g x u)
    (A.pairMoves g x u) (sourceDraw x u) untag 2 ?_ ?_ ?_ ?_ (fun i _ => A.pair_degree g x u i)
  · rintro (c|c) h
    · exact (mem_filter.mp (inl_mem_disjSum.mp h)).1
    · exact (mem_filter.mp (inr_mem_disjSum.mp h)).1
  · rintro (c|c) h
    · exact A.pair_isolated g x u (inl_mem_disjSum.mp h)
    · rw [forced,union_comm,Model.pairTests,union_comm ((A.keep x u).image (line g x))]
      exact A.pair_isolated g u x (inr_mem_disjSum.mp h)
  · rintro (c|c) hi (e|e) _ ne
    · exact Or.inl ⟨rfl,fun h => ne (congrArg Sum.inl h)⟩
    · exact Or.inr (mem_filter.mp (inl_mem_disjSum.mp hi)).2
    · exact Or.inr (mem_filter.mp (inr_mem_disjSum.mp hi)).2
    · exact Or.inl ⟨rfl,fun h => ne (congrArg Sum.inr h)⟩
  · rw [Model.pairMoves,card_disjSum,two_mul]
    exact add_le_add ((card_filter_le _ _).trans (A.moves_card g x))
      ((card_filter_le _ _).trans (A.moves_card g u))

end
end Patterns.Trial
