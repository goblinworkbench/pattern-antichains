import PatternAntichains.MovePoisson

/-! Exponential suppression of the canonical first moment, on the
actual finite site table and uniformly over the matching graph. -/
namespace Patterns.Trial
open Finset Matching Moment Sites Far
open Real (exp)
open scoped Classical
noncomputable section

variable {C V : Type} [Fintype C] [Fintype V] [DecidableEq C] [DecidableEq V] {D : ℕ}
variable (A : Experiment C V D) (g : Graph C V) (x : Draw (C × V) D)

theorem Model.lower_remote {c : Change (C × V) D} (hc : c ∈ A.moves g x)
    {k} (hk : k ∈ A.lower x) (out : line g x k ∉ A.localTests g x c) :
    Disjoint (line g x k) (footprint g x c) := by
  obtain ⟨_,_,l,_,r⟩ := (A.mem_moves g x c).mp hc
  apply footprint_other g x c l.ne r
  · exact fun eq => out (mem_image_of_mem _ (mem_inter.mpr ⟨hk,mem_insert.mpr (.inl eq.symm)⟩))
  · exact fun eq => out (mem_image_of_mem _ (mem_inter.mpr
      ⟨hk,mem_insert.mpr (.inr (mem_singleton.mpr eq.symm))⟩))

def Model.lowerTests := (A.lower x).image (line g x)

theorem Model.single_isolated {c} (hc : c ∈ A.moves g x) :
    A.isolated g x c (required g x) (A.lowerTests g x) := by
  obtain ⟨_,_,l,_,r⟩ := (A.mem_moves g x c).mp hc
  refine ⟨footprint_free g x x c l.ne r,image_mono (line g x) inter_subset_left,?_⟩
  intro b hb
  obtain ⟨k,hk,rfl⟩ := mem_image.mp hb
  exact A.lower_remote g x hc hk

theorem Model.canon_sieve (hv : A.valid x) :
    A.canonWeight g x = sieve (space (edgeSet g) D) A.p (required g x)
      (A.lowerTests g x ∪ (A.moves g x).image (extra g x)) := by
  unfold Model.canonWeight sieve
  apply sum_congr _ (fun _ _ => rfl)
  ext t
  simp only [mem_filter,A.canon_iff g x,A.stable_iff g x,hv,true_and,
    Model.lowerTests,forall_mem_union,forall_mem_image,and_assoc]

theorem Model.stable_sieve (hv : A.valid x) :
    A.stableWeight g x = sieve (space (edgeSet g) D) A.p (required g x)
      (A.lowerTests g x) := by
  unfold Model.stableWeight sieve
  apply sum_congr _ (fun _ _ => rfl)
  ext t
  simp only [mem_filter,A.stable_iff g x,hv,true_and,Model.lowerTests,forall_mem_image]

/-- The exponential estimate applies even to an unavailable assignment,
in which case both masses vanish. -/
theorem Model.canon_poisson :
    |A.canonWeight g x - A.stableWeight g x * exp (-A.mu g x)| ≤
      A.stableWeight g x * A.moveError 1 := by
  by_cases hv : A.valid x
  · rw [A.canon_sieve g x hv,A.stable_sieve g x hv,← A.sum_rates g x]
    refine A.move_poisson g (used_sub _ _) ?_ (A.moves g x) (fun _ => x) id 1
      (fun _ hc => hc) (fun _ hc => A.single_isolated g x hc)
      (fun _ _ _ _ h => Or.inl ⟨rfl,h⟩) ?_ ?_
    · intro b hb
      obtain ⟨k,_,rfl⟩ := mem_image.mp hb
      exact line_sub g x k
    · rw [one_mul]
      exact A.moves_card g x
    · intro c _
      rw [one_mul]
      refine (card_le_card ?_).trans (neighbors_card g c)
      intro e he
      obtain ⟨m,h⟩ := mem_filter.mp he
      exact mem_neighbors g c ((A.mem_moves g x e).mp m).1 h
  · have no (t) : ¬canon A.tables (edgeSet g) t (assignment x) :=
      fun h => hv (A.available _ h)
    simp [Model.canonWeight,no,Model.stableWeight,A.stable_mass,hv]

/-- A graph-uniform two-sided estimate after summing over both label
vectors. The only remaining label term is a Laplace transform of μ. -/
theorem Model.first_poisson :
    |A.moment (edgeSet g) 1 - A.M₁ * ∑ x, A.drawWeight x * exp (-A.mu g x)| ≤
      A.M₁ * A.moveError 1 := by
  have total : (∑ x, A.stableWeight g x) = A.M₁ := by
    simp_rw [A.stableWeight_eq]
    rw [← mul_sum,A.draw_sum,mul_one]
  rw [A.first_sum,mul_sum]
  simp_rw [← mul_assoc,← A.stableWeight_eq g]
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum
    (fun x _ => A.canon_poisson g x)).trans_eq ?_)
  rw [← sum_mul,total]

end
end Patterns.Trial
