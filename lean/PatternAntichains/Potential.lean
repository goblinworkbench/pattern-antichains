import PatternAntichains.Prices
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! A tangent to the logarithm handles both the unrestricted and bounded
number of rectangles. The parameter q will be 1 or the optimal ratio. -/
namespace Patterns
open Real Finset
noncomputable section

def fee (q : ℝ) := 1 - q + q * log q
def potential (R q t : ℝ) :=
  min R t + R * q * (log (max R t) - log R)

variable {q R B t u d v x : ℝ}

private theorem tangent {z : ℝ} (hq : 0 < q) (hz : 0 < z) :
    1 - z ≤ fee q - q * log z := by
  have h := log_le_sub_one_of_pos (div_pos hz hq)
  rw [log_div hz.ne' hq.ne'] at h
  have h' := mul_le_mul_of_nonneg_left h hq.le
  rw [mul_sub q (z/q),mul_div_cancel₀ _ hq.ne'] at h'
  unfold fee
  linarith

theorem fee_nonneg (hq : 0 < q) : 0 ≤ fee q := by
  simpa using tangent hq (by norm_num : (0 : ℝ) < 1)

theorem potential_zero (hR : 0 < R) : potential R q 0 = 0 := by
  simp [potential,min_eq_right hR.le,max_eq_left hR.le]

theorem potential_start (hR : 0 < R) (hq : 0 < q) (ht : 0 ≤ t)
    (hd : d ≤ 1) (hc : d * t ≤ R) : d * t ≤ potential R q t := by
  have h := log_le_log hR (le_max_left R t)
  exact le_add_of_le_of_nonneg (le_min hc (mul_le_of_le_one_left ht hd))
    (mul_nonneg (mul_pos hR hq).le (sub_nonneg.mpr h))

theorem potential_end (hR : 0 < R) (hq : 0 < q) (ht : t ≤ B) (hb : R ≤ B) :
    potential R q t ≤ R + R * q * (log B - log R) := by
  have h := log_le_log (hR.trans_le (le_max_left R t)) (max_le hb ht)
  exact add_le_add (min_le_left _ _) (mul_le_mul_of_nonneg_left
    (sub_le_sub h le_rfl) (mul_pos hR hq).le)

private theorem tail_bound (hR : 0 < R) (hq : 0 < q) (hu : R ≤ u)
    (ht : 0 < t) (htu : t ≤ u) (hc : d*u ≤ R) :
    d*(u-t) ≤ R*q*(log u-log t) + R*fee q := by
  have hu' := hR.trans_le hu
  have h := tangent hq (div_pos ht hu')
  rw [log_div ht.ne' hu'.ne'] at h
  calc
    _ ≤ R/u*(u-t) := mul_le_mul_of_nonneg_right ((le_div_iff₀ hu').mpr hc) (sub_nonneg.mpr htu)
    _ = R*(1-t/u) := by field_simp
    _ ≤ _ := by linarith [mul_le_mul_of_nonneg_left h hR.le]

theorem potential_step (hR : 0 < R) (hq : 0 < q) (htu : t ≤ u)
    (hd : d ≤ 1) (hc : d * u ≤ R) :
    d*(u-t) ≤ potential R q u - potential R q t + R*fee q := by
  unfold potential
  rcases le_total u R with hu|hu
  · have ht := htu.trans hu
    rw [min_eq_right hu,min_eq_right ht,max_eq_left hu,max_eq_left ht]
    linarith [mul_le_of_le_one_left (sub_nonneg.mpr htu) hd,mul_nonneg hR.le (fee_nonneg hq)]
  rw [min_eq_left hu,max_eq_right hu]
  rcases le_total t R with ht|ht
  · rw [min_eq_right ht,max_eq_left ht]
    linarith [mul_le_of_le_one_left (sub_nonneg.mpr ht) hd,tail_bound hR hq hu hR hu hc]
  · rw [min_eq_left ht,max_eq_right ht]
    linarith [tail_bound hR hq hu (hR.trans_le ht) htu hc]

/-- Clip a payment at the available volume. Any unpaid loss stays in the
invariant at the current price. A zero payment cannot increase t. -/
theorem clip {p e : ℝ} (hd : 0 < d) (hp : d ≤ p) (hx : 0 ≤ x) (he : 0 ≤ e)
    (hm : d * u + x ≤ d * v + e) (ht : t ≤ B) (hv : v ≤ B) :
    ∃ z : ℝ, t ≤ z ∧ z ≤ B ∧ (z = t ∨ z ≤ v) ∧ (x = 0 → z = t) ∧
      x + d * max (z-v) 0 ≤ d * (z-t) + p * max (t-u) 0 + e := by
  have hdue : d*(t-v) + x ≤ p * max (t-u) 0 + e := by
    have h := (mul_le_mul_of_nonneg_left (le_max_left (t-u) 0) hd.le).trans
      (mul_le_mul_of_nonneg_right hp (le_max_right _ _))
    linarith
  have hn := mul_nonneg (hd.le.trans hp) (le_max_right (t-u) 0)
  rcases le_total v t with h|h
  · refine ⟨t,le_rfl,ht,.inl rfl,fun _ => rfl,?_⟩
    rw [max_eq_left (sub_nonneg.mpr h)]
    linarith
  rcases le_total x (d*(v-t)) with h'|h'
  · have hle : t+x/d ≤ v := by
      rw [add_comm,← le_sub_iff_add_le,div_le_iff₀ hd,mul_comm]
      exact h'
    refine ⟨t+x/d,le_add_of_nonneg_right (by positivity),hle.trans hv,.inr hle,?_,?_⟩
    · intro h0; simp [h0]
    rw [max_eq_right (sub_nonpos.mpr hle),add_sub_cancel_left,mul_div_cancel₀ _ hd.ne']
    linarith
  · refine ⟨v,h,hv,.inr le_rfl,?_,?_⟩
    · intro h0
      exact le_antisymm (sub_nonpos.mp (nonpos_of_mul_nonpos_right (h'.trans_eq h0) hd)) h
    rw [sub_self,max_self]
    linarith

def credit (R q : ℝ) (k : ℕ) := ((k-1 : ℕ) : ℝ) * (R * fee q)

theorem credit_mono (hR : 0 < R) (hq : 0 < q) : Monotone (credit R q) :=
  fun _ _ h => mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le_sub_right h _))
    (mul_nonneg hR.le (fee_nonneg hq))

theorem pay_step (hR : 0 < R) (hq : 0 < q) {k : ℕ} {z : ℝ}
    (hzero : k = 0 → t = 0) (ht : t ≤ z) (hd : d ≤ 1) (hc : z = t ∨ d*z ≤ R) :
    potential R q t + credit R q k + d*(z-t) ≤
      potential R q z + credit R q (k+1) := by
  rcases hc with rfl|hc
  · simpa using credit_mono hR hq (Nat.le_succ k)
  cases k with
  | zero =>
    rw [hzero rfl] at ht ⊢
    simpa [credit,potential_zero hR] using potential_start hR hq ht hd hc
  | succ k =>
    have hs := potential_step hR hq ht hd hc
    simp only [credit,Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one]
    linarith
