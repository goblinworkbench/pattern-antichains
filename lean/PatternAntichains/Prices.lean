import PatternAntichains.Flow

namespace Patterns
open Finset
open scoped Classical
noncomputable section
variable {σ π β : Pattern} {k : ℕ}

def bin (n k : ℕ) : ℝ := n.choose k
def central (n : ℕ) := bin n (n/2)
def cap (n k : ℕ) := bin n (min k (n/2))
def price (n k : ℕ) := bin n k / cap n k
def cost (n k : ℕ) := bin n k / (k+1)
def error (n : ℕ) : ℝ := 2^(n+1) / (((n : ℝ)+1) * central n)

variable {n : ℕ}

theorem bin_pos (h : k ≤ n) : 0 < bin n k := by
  unfold bin
  exact_mod_cast Nat.choose_pos h

theorem central_pos (n : ℕ) : 0 < central n := bin_pos (Nat.div_le_self _ _)

theorem cap_pos (n k : ℕ) : 0 < cap n k :=
  bin_pos ((min_le_right _ _).trans (Nat.div_le_self _ _))

theorem cap_le (n k : ℕ) : cap n k ≤ central n := Nat.cast_le.mpr (Nat.choose_le_middle _ _)

theorem price_pos (h : k ≤ n) : 0 < price n k := div_pos (bin_pos h) (cap_pos _ _)

theorem price_le (n k : ℕ) : price n k ≤ 1 := by
  apply (div_le_one (cap_pos _ _)).mpr
  unfold cap
  rcases le_total k (n/2) with h|h
  · rw [min_eq_left h]
  · rw [min_eq_right h]
    exact Nat.cast_le.mpr (Nat.choose_le_middle _ _)

theorem cap_step (n k : ℕ) : cap n k ≤ cap n (k+1) := by
  unfold cap
  by_cases h : k < n/2
  · rw [min_eq_left h.le,min_eq_left h]
    exact Nat.cast_le.mpr (Nat.choose_le_succ_of_lt_half_left h)
  · rw [min_eq_right (by omega : n/2 ≤ k),min_eq_right (by omega : n/2 ≤ k+1)]

theorem bin_step (n k : ℕ) : bin n (k+1) * (k+1) = bin n k * ((n-k : ℕ) : ℝ) := by
  unfold bin
  exact_mod_cast Nat.choose_succ_right_eq n k

theorem price_step (hk : k+1 ≤ n) : price n (k+1) ≤ price n k := by
  by_cases h : k < n/2
  · have he : price n k = 1 := by
      unfold price cap
      rw [min_eq_left h.le,div_self (bin_pos (by omega)).ne']
    rw [he]
    exact price_le _ _
  unfold price cap
  rw [min_eq_right (by omega : n/2 ≤ k+1),min_eq_right (by omega : n/2 ≤ k)]
  apply div_le_div_of_nonneg_right _ (central_pos n).le
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (k : ℝ)+1)
  rw [bin_step]
  apply mul_le_mul_of_nonneg_left _ (bin_pos (by omega : k ≤ n)).le
  exact_mod_cast (by omega : n-k ≤ k+1)

theorem cost_sum (n : ℕ) :
    (∑ k ∈ range n, cost n k) / central n ≤ error n := by
  have eq (k : ℕ) : cost n k = bin (n+1) (k+1) / ((n : ℝ)+1) := by
    unfold cost
    rw [div_eq_div_iff (by positivity) (by positivity),mul_comm (bin n k)]
    unfold bin
    exact_mod_cast Nat.succ_mul_choose_eq n k
  have all : ∑ k ∈ range (n+1+1), bin (n+1) k = (2 : ℝ)^(n+1) := by
    unfold bin
    exact_mod_cast Nat.sum_range_choose (n+1)
  have h : ∑ k ∈ range n, bin (n+1) (k+1) ≤ (2 : ℝ)^(n+1) := by
    rw [sum_range_succ',sum_range_succ] at all
    have h0 := bin_pos (Nat.zero_le (n+1))
    have hn := bin_pos (le_refl (n+1))
    linarith
  simp_rw [eq,div_eq_mul_inv]
  rw [← sum_mul,← div_eq_mul_inv,← div_eq_mul_inv,div_div]
  exact div_le_div_of_nonneg_right h (mul_nonneg (by positivity) (central_pos _).le)

def volume (σ π : Pattern) (A : Finset Pattern) (k : ℕ) :=
  size (closureIn σ π A) k / price π.len k

theorem priced {A : Finset Pattern} (hk : k ≤ π.len) :
    price π.len k * volume σ π A k = size (closureIn σ π A) k :=
  mul_div_cancel₀ _ (price_pos hk).ne'

theorem volume_nonneg (σ π : Pattern) (A : Finset Pattern) (hk : k ≤ π.len) :
    0 ≤ volume σ π A k := div_nonneg (size_nonneg _ _) (price_pos hk).le

theorem volume_le (σ π : Pattern) (A : Finset Pattern) (hk : k ≤ π.len) :
    volume σ π A k ≤ central π.len := by
  apply le_trans _ (cap_le _ k)
  apply (div_le_iff₀ (price_pos hk)).mpr
  unfold price
  rw [mul_div_cancel₀ _ (cap_pos _ _).ne']
  exact (size_mono (closure_sub _ _ _) k).trans (Nat.cast_le.mpr (level_le_choose _ _ _))

theorem volume_price_le (σ π : Pattern) (A : Finset Pattern) (hk : k ≤ π.len) :
    price π.len k * volume σ π A k ≤ (largest σ π : ℝ) := by
  rw [priced hk]
  exact (size_mono (closure_sub _ _ _) k).trans (Nat.cast_le.mpr (level_le_largest _ _ _))


private theorem rescale {p q c d H K x s : ℝ} (hp : 0 < p) (_hq : 0 < q)
    (hc : 0 < c) (hd : c ≤ d) (hs : 0 < s) (hK : x ≤ K)
    (h : q * s * H + p * (s * x) ≤ p * (s * K + q))
    (hprice : q/d ≤ p/c) :
    q/d * (H/(p/c)) + x ≤ K + p/s := by
  have hd' := hc.trans_le hd
  have hcost := (div_le_div_iff₀ hd' hc).mp hprice
  have aux : c * (q * s * H - p * q) ≤ d * (p * s * (K-x)) := by
    apply le_trans _ (mul_le_mul_of_nonneg_right hd
      (mul_nonneg (mul_pos hp hs).le (sub_nonneg.mpr hK)))
    apply mul_le_mul_of_nonneg_left _ hc.le
    linarith
  have hcost' := mul_le_mul_of_nonneg_left hcost hp.le
  field_simp
  linarith

theorem move {A : Finset Pattern} (ha : A ⊆ interval σ π) (han : Anti A)
    (hk : k+1 ≤ π.len) :
    price π.len (k+1) * volume σ π A k + size A (k+1) ≤
      price π.len (k+1) * volume σ π A (k+1) + cost π.len k := by
  rw [priced hk]
  apply rescale (bin_pos (by omega : k ≤ π.len)) (bin_pos hk)
    (cap_pos _ _) (cap_step _ _) (by positivity) (size_mono (sub_closure ha) _)
    _ (price_step hk)
  rw [bin_step,mul_assoc,← mul_add]
  exact mul_le_mul_of_nonneg_left (adjacent ha han k) (bin_pos (by omega)).le
