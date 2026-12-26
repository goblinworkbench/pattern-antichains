import PatternAntichains.Running

namespace Patterns
open Finset
open scoped Classical
noncomputable section
variable {σ π β : Pattern} {k : ℕ}

open Real (log exp)
variable {r : ℕ} {a : ℝ}

def fraction (σ π : Pattern) := (largest σ π : ℝ) / central π.len

theorem fraction_pos (hs : σ ≤ π) : 0 < fraction σ π :=
  div_pos (by exact_mod_cast largest_pos hs) (central_pos _)

theorem fraction_le_one (σ π : Pattern) : fraction σ π ≤ 1 :=
  (div_le_one (central_pos _)).mpr (Nat.cast_le.mpr (largest_le_middle _ _))

private theorem normalized (hs : σ ≤ π) {A : Finset Pattern} (ha : A ⊆ interval σ π)
    (han : Anti A) {q : ℝ} (hq : 0 < q) (hr : (lengths A).card ≤ r) :
    (A.card : ℝ) / central π.len ≤ fraction σ π *
      (1 - q * log (fraction σ π) + ((r-1 : ℕ) : ℝ)*fee q) + error π.len := by
  have hR : (0 : ℝ) < largest σ π := by exact_mod_cast largest_pos hs
  have hB := central_pos π.len
  apply le_trans (div_le_div_of_nonneg_right (master hs ha han hq hr) hB.le)
  rw [add_div]
  apply add_le_add _ (cost_sum _)
  unfold fraction credit
  rw [Real.log_div hR.ne' hB.ne']
  exact le_of_eq (by ring)

private theorem width_witness (σ π : Pattern) :
    ∃ A ⊆ interval σ π, Anti A ∧ width σ π = A.card := by
  have hn : ((interval σ π).powerset.filter Anti).Nonempty :=
    ⟨∅,mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),by
      intro a ha; exact absurd ha (notMem_empty _)⟩⟩
  obtain ⟨A,ha,h⟩ := exists_mem_eq_sup _ hn card
  exact ⟨A,mem_powerset.mp (mem_filter.mp ha).1,(mem_filter.mp ha).2,h⟩

private theorem restricted_witness (σ π : Pattern) (r : ℕ) :
    ∃ A ⊆ interval σ π, Anti A ∧ (lengths A).card ≤ r ∧ widthAtMost σ π r = A.card := by
  have hn : ((interval σ π).powerset.filter fun A => Anti A ∧ (lengths A).card ≤ r).Nonempty :=
    ⟨∅,mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),by
      intro a ha; exact absurd ha (notMem_empty _),by simp [lengths]⟩⟩
  obtain ⟨A,ha,h⟩ := exists_mem_eq_sup _ hn card
  obtain ⟨hs,han,hr⟩ := mem_filter.mp ha
  exact ⟨A,mem_powerset.mp hs,han,hr,h⟩

theorem width_bound (hs : σ ≤ π) :
    (width σ π : ℝ) / central π.len ≤
      fraction σ π * (1 + log (1 / fraction σ π)) + error π.len := by
  obtain ⟨A,ha,han,he⟩ := width_witness σ π
  rw [he]
  simpa [fee,one_div,Real.log_inv,sub_eq_add_neg] using
    normalized hs ha han (by norm_num : (0 : ℝ) < 1) le_rfl

private theorem log_ratio (ha : 0 < a) (hr : 2 ≤ r) :
    ((r : ℝ)-1) * log (a ^ (1 / ((r : ℝ)-1))) = log a := by
  have h : 0 < (r : ℝ)-1 := sub_pos.mpr (by exact_mod_cast (show 1 < r by omega))
  rw [Real.log_rpow ha,← mul_assoc,mul_div_cancel₀ _ h.ne',one_mul]

theorem restricted_bound (hs : σ ≤ π) (hr : 2 ≤ r) :
    (widthAtMost σ π r : ℝ) / central π.len ≤
      fraction σ π * (1 + ((r : ℝ)-1) * (1 - fraction σ π ^ (1/((r : ℝ)-1)))) +
        error π.len := by
  obtain ⟨A,ha,han,hl,he⟩ := restricted_witness σ π r
  let q := fraction σ π ^ (1 / ((r : ℝ)-1))
  rw [he]
  apply (normalized hs ha han (show 0 < q from Real.rpow_pos_of_pos (fraction_pos hs) _) hl).trans
  have hq : ((r : ℝ)-1) * log q = log (fraction σ π) := log_ratio (fraction_pos hs) hr
  rw [Nat.cast_pred (by omega : 0 < r),← hq]
  unfold fee q
  exact le_of_eq (by ring)

theorem entropy_max (ha : 0 < a) : a * log (1/a) ≤ 1 / exp 1 := by
  have h := Real.log_le_sub_one_of_pos (by positivity : 0 < 1 / exp 1 / a)
  rw [Real.log_div (by positivity) ha.ne',one_div,Real.log_inv,Real.log_exp] at h
  have he := mul_le_mul_of_nonneg_left h ha.le
  rw [mul_sub a (_ / a),mul_div_cancel₀ _ ha.ne'] at he
  rw [one_div,Real.log_inv,one_div]
  linarith

private theorem log_tangent {x c : ℝ} (hx : 0 < x) (hc : 0 < c) :
    c * (log x - log c) ≤ x - c := by
  have h := Real.log_le_sub_one_of_pos (div_pos hx hc)
  rw [Real.log_div hx.ne' hc.ne'] at h
  have he := mul_le_mul_of_nonneg_left h hc.le
  rwa [mul_sub c (x/c),mul_div_cancel₀ _ hc.ne',mul_one] at he

theorem rectangle_max (ha : 0 < a) (hr : 2 ≤ r) :
    a * (((r : ℝ)-1) * (1 - a ^ (1/((r : ℝ)-1)))) ≤ (1-1/(r : ℝ))^r := by
  let m := (r : ℝ)-1
  let q := a ^ (1/m)
  let c := 1-1/(r : ℝ)
  have hm : 0 < m := sub_pos.mpr (by exact_mod_cast (show 1 < r by omega))
  have hq : 0 < q := Real.rpow_pos_of_pos ha _
  have hr' : (1 : ℝ) < r := by exact_mod_cast (show 1 < r by omega)
  have hc : 0 < c := sub_pos.mpr ((div_lt_one (by linarith : (0 : ℝ) < r)).mpr hr')
  change a * (m * (1-q)) ≤ c^r
  by_cases h : q < 1
  · have hx := mul_pos hm (sub_pos.mpr h)
    apply (Real.log_le_log_iff (mul_pos ha hx) (pow_pos hc _)).mp
    rw [Real.log_mul ha.ne' hx.ne',Real.log_pow]
    have he : m * log q = log a := log_ratio ha hr
    have hmc : (r : ℝ)*c = m := by
      unfold c m
      rw [mul_sub,mul_one,mul_div_cancel₀ _ (by linarith : (r : ℝ) ≠ 0)]
    rw [← he]
    apply le_of_mul_le_mul_left _ hc
    have hm' : m + 1 = (r : ℝ) := sub_add_cancel _ _
    have ht := mul_le_mul_of_nonneg_left (log_tangent hq hc) hm.le
    have ht' := log_tangent hx hc
    rw [← hm'] at hmc ⊢
    linarith
  · exact (mul_nonpos_of_nonneg_of_nonpos ha.le
      (mul_nonpos_of_nonneg_of_nonpos hm.le (sub_nonpos.mpr (le_of_not_gt h)))).trans
        (pow_pos hc _).le

theorem deficit_bound (hs : σ ≤ π) :
    ((width σ π : ℝ) - largest σ π) / central π.len ≤ 1 / exp 1 + error π.len := by
  rw [sub_div]
  have h := width_bound hs
  have he := entropy_max (fraction_pos hs)
  unfold fraction at *
  linarith

theorem restricted_deficit_bound (hs : σ ≤ π) (hr : 2 ≤ r) :
    ((widthAtMost σ π r : ℝ) - largest σ π) / central π.len ≤
      (1-1/(r : ℝ))^r + error π.len := by
  rw [sub_div]
  have h := restricted_bound hs hr
  have he := rectangle_max (fraction_pos hs) hr
  unfold fraction at *
  linarith
