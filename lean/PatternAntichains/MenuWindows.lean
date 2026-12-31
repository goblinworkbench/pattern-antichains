import PatternAntichains.PositiveWindow

namespace Patterns.Array
open Finset Marked Encoding
open scoped Classical
noncomputable section

open Filter Topology Trial
open Real (log exp sqrt)
variable {n k m l : ℕ}

open Matching Moment Sites

theorem menu_windows (z : Word l → ℝ) {d : ℝ} (p : 0 < d) :
    ∃ q : ℝ, 0 < q ∧ ∀ᶠ n in atTop, ∀ a : Word l,
      a.card ≤ cut n (z a) ∧
      ∃ J : Finset ℕ, (∀ i ∈ J, a.card ≤ i ∧ i ≤ cut n (z a)) ∧
        (∀ i ∈ J, z a - d ≤ score n i) ∧ q*2^n ≤ binMass n a J := by
  let x := fun a => z a - d/2
  have sep (a) : x a < z a := by unfold x; linarith
  obtain ⟨b,_,min⟩ := exists_min_image univ (fun a => allowance l (x a) (z a)) univ_nonempty
  refine ⟨_,allowance_pos (l := l) (sep b),eventually_all.mpr fun a => ?_⟩
  have g : z a-d < x a := by unfold x; linarith
  filter_upwards [window_positive a (sep a),cut_inside (x a) a.card,
    (cut_score (x a)).eventually_const_lt g] with n h j k
  refine ⟨j.1.trans (cut_mono n (sep a).le),Icc (cut n (x a)) (cut n (z a)),?_,?_,
    (mul_le_mul_of_nonneg_right (min a (mem_univ a)) (by positivity)).trans h⟩
  · intro i hi
    exact ⟨j.1.trans (mem_Icc.mp hi).1,(mem_Icc.mp hi).2⟩
  intro i hi
  exact k.le.trans (score_mono n (mem_Icc.mp hi).1)

theorem cut_count (F : Finset (Word l)) (z : Word l → ℝ)
    (n : ℕ) : (F.image (fun a => cut n (z a))).card ≤ (F.image z).card := by
  rw [← Function.comp_def,← image_image]
  exact card_image_le

theorem cut_profile (F : Finset (Word l)) (z : Word l → ℝ) :
    Tendsto (fun n => menuTotal n F (fun a => cut n (z a))/central n)
      atTop (𝓝 (profile F z)) :=
  menu_ratio (N := fun i => i) tendsto_id F (fun i a => cut i (z a)) z
    (fun a _ => cut_score (z a))

def stripRate (N L D : ℕ) := 8*sqrt N*N/2^min (L/2) (D/20)

theorem strip_rate {N L D : ℕ} (p : 0 < N) :
    stripLoss N L D / central N ≤ stripRate N L D := by
  rw [div_le_iff₀ (central_pos N),stripLoss,stripRate,div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  convert mul_le_mul_of_nonneg_left (central_lower p) (by positivity : 0 ≤ 2*(N:ℝ)) using 1
  ring

theorem transfer_rate {N n L D : ℕ} {R ε : ℝ} (h : 0 < N) (p : 0 ≤ R) :
    transferCost N l n L D R ε ≤
      (R + variance N n/ε^2 + stripRate N L D) * 2^N := by
  rw [transferCost,noiseLoss,stripLoss,stripRate,add_mul,add_mul]
  apply add_le_add
  · apply add_le_add
    · rw [mul_comm R]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (Nat.sub_le N l)) p
    exact le_of_eq (by ring)
  have g : 1 ≤ sqrt (N:ℝ) := Real.one_le_sqrt.mpr (by exact_mod_cast h)
  rw [div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (by linarith : 2 ≤ 8*sqrt (N:ℝ)) (by positivity)) (by positivity)

end
end Patterns.Array
