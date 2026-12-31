import PatternAntichains.NearSites

/-! Partition the actual near sum by its disagreement sets. For each
fixed first draw there are at most D^k competing vectors on k vertices. -/
namespace Patterns.Trial
open Finset Matching
open scoped Classical
noncomputable section

variable {I : Type} [Fintype I] {D : ℕ}

def nearSets (I : Type) [Fintype I] := univ.filter fun U : Parts I =>
  0 < distance U ∧ distance U ≤ Fintype.card I

theorem diff_count [DecidableEq I] (x : Draw I D) (U : Parts I) (S : Finset (Draw I D)) :
    (S.filter fun u => diff x u = U).card ≤ D^distance U := by
  let f : Draw I D → (U.1 → Fin D) × (U.2 → Fin D) :=
    fun u => (fun i => u.1 i, fun j => u.2 j)
  have recover {s : Finset I} (a b c : I → Fin D)
      (h : (univ.filter fun i => a i ≠ b i) = s)
      (k : (univ.filter fun i => a i ≠ c i) = s)
      (e : (fun i : s => b i) = (fun i : s => c i)) : b = c := by
    ext i
    by_cases hi : i ∈ s
    · exact congrArg Fin.val (congrFun e ⟨i,hi⟩)
    have hb : a i = b i := by
      by_contra m
      exact hi (h ▸ mem_filter.mpr ⟨mem_univ _,m⟩)
    have hc : a i = c i := by
      by_contra m
      exact hi (k ▸ mem_filter.mpr ⟨mem_univ _,m⟩)
    rw [← hb,← hc]
  have h := card_le_card_of_injOn (t := univ)
    (s := S.filter fun u => diff x u = U) f (fun _ _ => mem_univ _) (by
      intro u hu v hv eq
      have p := (mem_filter.mp hu).2
      have q := (mem_filter.mp hv).2
      exact Prod.ext (recover x.1 u.1 v.1 (congrArg Prod.fst p) (congrArg Prod.fst q)
        (congrArg Prod.fst eq)) (recover x.2 u.2 v.2 (congrArg Prod.snd p) (congrArg Prod.snd q)
        (congrArg Prod.snd eq)))
  simpa [distance,pow_add,Fintype.card_fun] using h

variable {C V : Type} [Fintype C] [Fintype V] [DecidableEq C] [DecidableEq V]
variable (A : Experiment C V D) (g : Graph C V) (x : Draw (C × V) D)

omit [DecidableEq C] [DecidableEq V] in
theorem near_mem {u : Draw (C × V) D} (ne : u ≠ x)
    (h : (Fintype.card (C × V) : ℝ) < agreements x u) :
    diff x u ∈ nearSets (C × V) := by
  have total (v w : C × V → Fin D) :
      (univ.filter fun i => v i = w i).card + (univ.filter fun i => ¬v i = w i).card =
        Fintype.card (C × V) := by
    simpa only [sum_const,smul_eq_mul,mul_one,card_univ] using
      sum_filter_add_sum_filter_not univ (fun i => v i = w i) (fun _ => (1 : ℕ))
  have a := total x.1 u.1
  have b := total x.2 u.2
  refine mem_filter.mpr ⟨mem_univ _,?_,?_⟩
  · by_contra! e
    have zero := Nat.eq_zero_of_le_zero e
    simp only [distance,diff,Nat.add_eq_zero_iff,card_eq_zero,filter_eq_empty_iff,
      mem_univ,forall_true_left,not_not,ne_eq] at zero
    exact ne (Prod.ext (funext zero.1) (funext zero.2)).symm
  · unfold agreements at h
    norm_cast at h
    simp only [diff,distance,ne_eq]
    omega

def Model.nearTerm (U : Parts (C × V)) :=
  ((D : ℝ)*A.q)^distance U * masked A.p (distance U) (edges U.1 U.2 g)

theorem Model.near_row :
    (∑ u ∈ univ.erase x with (Fintype.card (C × V) : ℝ) < agreements x u,
      A.jointCanon (edgeSet g) x u) ≤ A.stableWeight g x *
        ∑ U ∈ nearSets (C × V), A.nearTerm g U := by
  let S := (univ.erase x).filter fun u => (Fintype.card (C × V) : ℝ) < agreements x u
  have cover : ∀ u ∈ S, diff x u ∈ nearSets (C × V) := by
    intro u h
    exact near_mem x (mem_erase.mp (mem_filter.mp h).1).1 (mem_filter.mp h).2
  rw [← sum_fiberwise_of_maps_to cover,mul_sum]
  apply sum_le_sum
  intro U _
  let b := A.stableWeight g x * (A.q^distance U * masked A.p (distance U) (edges U.1 U.2 g))
  have hb : 0 ≤ b := mul_nonneg (A.stable_nonneg g x)
    (mul_nonneg (pow_nonneg A.q_pos.le _) (masked_nonneg A.pos.le _ _))
  refine (sum_le_card_nsmul _ _ b fun u hu => ?_).trans ?_
  · have p := A.near_pair_le g x u
    rwa [(mem_filter.mp hu).2] at p
  rw [nsmul_eq_mul]
  have count : ((S.filter fun u => diff x u = U).card : ℝ) ≤ (D : ℝ)^distance U := by
    exact_mod_cast diff_count x U S
  refine (mul_le_mul_of_nonneg_right count hb).trans_eq ?_
  unfold b Model.nearTerm
  rw [mul_pow]
  ring

def nearKernel (C V : Type) [Fintype C] [Fintype V] [DecidableEq C] [DecidableEq V]
    (p : ℝ) (U : Parts (C × V)) :=
  ∑ g : Graph C V, prob g * masked p (distance U) (edges U.1 U.2 g)

/-- The finite near reduction. Each nonempty support is counted once,
and the graph expectation is taken with the edge lower bound still active. -/
theorem Model.near_reduction :
    A.near (Fintype.card (C × V)) ≤ A.M₁ *
      ∑ U ∈ nearSets (C × V), ((D : ℝ)*A.q)^distance U * nearKernel C V A.p U := by
  have row (g : Graph C V) :
      (∑ x : Draw (C × V) D, ∑ u ∈ univ.erase x with
        (Fintype.card (C × V) : ℝ) < agreements x u, A.jointCanon (edgeSet g) x u) ≤
      A.M₁ * ∑ U ∈ nearSets (C × V), A.nearTerm g U := by
    refine (sum_le_sum (s := univ) (fun x _ => A.near_row g x)).trans_eq ?_
    rw [← sum_mul]
    simp_rw [A.stableWeight_eq]
    rw [← mul_sum,A.draw_sum,mul_one]
  refine (sum_le_sum (s := univ) fun g _ => mul_le_mul_of_nonneg_left (row g)
    (prob_nonneg g)).trans_eq ?_
  simp only [Model.nearTerm,nearKernel,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro U _
  apply sum_congr rfl
  intro g _
  ring

end
end Patterns.Trial
