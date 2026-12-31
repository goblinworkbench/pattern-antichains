import PatternAntichains.ProfileBridge

namespace Patterns.Array
open Finset Marked Encoding
open scoped Classical
noncomputable section

open Filter Topology Trial
open Real (log exp sqrt)
variable {n k m l : ℕ}

variable {I : Type} [Fintype I] {D : ℕ}

/-- Rounding to within one for a finite weighted partition. -/
theorem apportion (w : I → ℝ) (p : ∀ a, 0 ≤ w a) (total : ∑ a, w a = D) :
    ∃ b : I → ℕ, (∑ a, b a) = D ∧ ∀ a, |(b a:ℝ)-w a| ≤ 1 := by
  let f (a) := ⌊w a⌋₊
  have lower : ∑ a, f a ≤ D := by
    have h : ∑ a, (f a:ℝ) ≤ (D:ℝ) :=
      (sum_le_sum (fun a _ => Nat.floor_le (p a))).trans_eq total
    exact_mod_cast h
  have upper : D ≤ (∑ a, f a) + Fintype.card I := by
    have h : (D:ℝ) ≤ ∑ a, ((f a:ℝ)+1) :=
      total.symm.trans_le (sum_le_sum (fun a _ => (Nat.lt_floor_add_one (w a)).le))
    rw [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,mul_one] at h
    exact_mod_cast h
  obtain ⟨s,_,h⟩ := exists_subset_card_eq
    (show D-∑ a, f a ≤ (univ : Finset I).card by rw [card_univ]; omega)
  refine ⟨fun a => f a + if a ∈ s then 1 else 0,?_,?_⟩
  · rw [sum_add_distrib,← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,
      smul_eq_mul,mul_one,h]
    omega
  intro a
  have r : (f a:ℝ) ≤ w a := Nat.floor_le (p a)
  have y : w a < (f a:ℝ)+1 := Nat.lt_floor_add_one _
  dsimp only
  split <;> push_cast <;> rw [abs_le] <;> constructor <;> linarith

theorem realize_parts [DecidableEq I] (b : I → ℕ) (h : ∑ a, b a = D) :
    ∃ f : Fin D → I, ∀ A : Finset I, (univ.filter fun i => f i ∈ A).card = ∑ a ∈ A, b a := by
  let E : (Σ a, Fin (b a)) ≃ Fin D := Fintype.equivOfCardEq (by simp [Fintype.card_sigma,h])
  let f (i) := (E.symm i).1
  have y (a : I) : (univ.filter fun i => f i = a).card = b a := by
    let e (i : Fin (b a)) := E ⟨a,i⟩
    have j : Function.Injective e := fun i k h => by simpa using E.injective h
    have r : (univ.filter fun i => f i = a) = univ.image e := by
      ext i
      simp only [mem_filter,mem_univ,true_and,mem_image,e,f]
      obtain ⟨⟨c,v⟩,rfl⟩ := E.surjective i
      simp only [E.symm_apply_apply,Equiv.apply_eq_iff_eq]
      constructor
      · rintro rfl
        exact ⟨v,rfl⟩
      rintro ⟨i,h⟩
      exact (congrArg Sigma.fst h).symm
    rw [r,card_image_of_injective _ j,card_univ,Fintype.card_fin]
  refine ⟨f,fun A => ?_⟩
  have t : (univ.filter fun i => f i ∈ A) =
      A.biUnion fun a => univ.filter fun i => f i = a := by ext; simp
  rw [t,card_biUnion]
  · exact sum_congr rfl fun a _ => y a
  intro a _ c _ ne
  exact disjoint_left.mpr fun i u v => ne ((mem_filter.mp u).2.symm.trans (mem_filter.mp v).2)


theorem weighted_classes [DecidableEq I] (w : I → ℝ) (p : ∀ a, 0 ≤ w a) (r : 0 < ∑ a, w a) (D : ℕ) :
    ∃ f : Fin D → I, ∀ A : Finset I,
      |((univ.filter fun i => f i ∈ A).card:ℝ) - D * (∑ a ∈ A, w a) / (∑ a, w a)| ≤ A.card := by
  let v (a) := D*w a/(∑ a, w a)
  have t (A : Finset I) : ∑ a ∈ A, v a = D*(∑ a ∈ A, w a)/(∑ a, w a) := by
    simp only [v,div_eq_mul_inv,← sum_mul,← mul_sum]
  have e : ∑ a, v a = (D:ℝ) := by rw [t,mul_div_cancel_right₀ _ r.ne']
  obtain ⟨b,h,g⟩ := apportion v (fun a => div_nonneg (mul_nonneg (by positivity) (p a)) r.le) e
  obtain ⟨f,j⟩ := realize_parts b h
  refine ⟨f,fun A => ?_⟩
  rw [j,Nat.cast_sum,← t,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  simpa using sum_le_sum (s := A) (fun a _ => g a)

end
end Patterns.Array
