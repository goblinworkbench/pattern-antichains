import PatternAntichains.CeilingLimits

namespace Patterns.Array
open Finset Marked Encoding
open scoped Classical
noncomputable section

open Filter Topology Trial
open Real (log exp sqrt)
variable {n k m l : ℕ}

def prefixWords (x : Word l → ℝ) (a : Word l) := univ.filter (fun i => x i ≤ x a)
def levelGroup (x : Word l → ℝ) (a : Word l) :=
  profile (prefixWords x a) (fun _ => max 0 (x a))

def groupCap (x : Word l → ℝ) (δ : ℝ) (a : Word l) (n : ℕ) :=
  2^l * δ * central (n-l) + ∑ i ∈ prefixWords x a, levelCap l i (x a) n

theorem group_limit (x : Word l → ℝ) (δ : ℝ) (a : Word l) :
    Tendsto (fun n => groupCap x δ a n/central n) atTop (𝓝 (δ + levelGroup x a)) := by
  have h := (central_shift l).const_mul ((2:ℝ)^l*δ)
  rw [show (2:ℝ)^l*δ*(1/2)^l=δ by rw [mul_right_comm,← mul_pow]; norm_num] at h
  simp only [groupCap,add_div,mul_div_assoc]
  apply h.add
  simp only [div_eq_mul_inv,Finset.sum_mul]
  exact tendsto_finset_sum _ (fun i _ => cap_limit i (x a))

theorem active_last (x : Word l → ℝ) (n k : ℕ) :
    ∃ a, ∀ i, cut n (x i) < k → x i ≤ x a ∧ cut n (x a) ≤ k := by
  let A := univ.filter fun i => cut n (x i) < k
  by_cases h : A.Nonempty
  · obtain ⟨a,u,b⟩ := exists_max_image A x h
    exact ⟨a,fun i hi => ⟨b i (mem_filter.mpr ⟨mem_univ _,hi⟩),(mem_filter.mp u).2.le⟩⟩
  exact ⟨∅,fun i hi => (h ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩).elim⟩

theorem group_upper (x : Word l → ℝ) {δ : ℝ} (d : 0 < δ) :
    ∀ᶠ n in atTop, ∀ k, ∃ a, ceiling n (fun i => cut n (x i)) δ k ≤ groupCap x δ a n := by
  have h : ∀ᶠ n in atTop, ∀ a i : Word l, ∀ k, cut n (x a) ≤ k →
      bin (n-l) (k-i.card) ≤ levelCap l i (x a) n :=
    eventually_all.mpr fun a => eventually_all.mpr fun i => cap_uniform i (x a)
  filter_upwards [h] with n b k
  obtain ⟨a,v⟩ := active_last x n k
  refine ⟨a,?_⟩
  have eq : (2:ℝ)^l * δ * central (n-l) = ∑ _i : Word l, δ * central (n-l) := by
    simp [Fintype.card_finset,mul_assoc]
  rw [groupCap,eq,prefixWords,sum_filter,← sum_add_distrib]
  apply sum_le_sum
  intro i _
  have p := central_pos (n-l)
  have g : 0 ≤ levelCap l i (x a) n := by
    unfold levelCap
    split
    · unfold bin; positivity
    exact p.le
  by_cases r : k ≤ cut n (x i)
  · rw [if_pos r]
    apply le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left _ d.le) (by split <;> first | exact g | exact le_rfl)
    exact Nat.cast_le.mpr (Nat.choose_le_middle _ _)
  obtain ⟨j,u⟩ := v i (lt_of_not_ge r)
  rw [if_neg r,one_mul,if_pos j]
  exact le_add_of_nonneg_of_le (by positivity) (b a i k u)

theorem ceiling_limit (x : Word l → ℝ) {δ Λ : ℝ} (d : 0 < δ)
    (h : ∀ a, δ + levelGroup x a < Λ) :
    ∀ᶠ n in atTop, ∀ k, ceiling n (fun i => cut n (x i)) δ k < Λ*central n := by
  have v : ∀ᶠ n in atTop, ∀ a, groupCap x δ a n/central n < Λ :=
    eventually_all.mpr (fun a => (group_limit x δ a).eventually_lt_const (h a))
  filter_upwards [group_upper x d,v] with n u w k
  obtain ⟨a,z⟩ := u k
  exact z.trans_lt ((div_lt_iff₀ (central_pos _)).mp (w a))

end
end Patterns.Array
