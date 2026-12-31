import PatternAntichains.AsymptoticMoments

namespace Patterns.Trial
open Finset Matching Moment Sites Agreement
open Real (exp log)
open scoped Classical
noncomputable section

def phi (p : ℝ) (N k : ℕ) := (1/2/p)^k * (1/2/(1-p))^(N-k)
def inflation (p : ℝ) (N : ℕ) := (1/(4*p*(1-p)))^N
def logOdds (p : ℝ) := (log (1/2/p) - log (1/2/(1-p)))/2
def drift (p : ℝ) := (log (1/2/p) + log (1/2/(1-p)))/2

variable {p : ℝ} {N k : ℕ} (hp : 0 < p) (hl : p < 1)
include hp hl

theorem phi_pos (N k) : 0 < phi p N k := by
  have := sub_pos.mpr hl
  unfold phi
  positivity

/-- Exact affine score, with no normal or Taylor approximation. -/
theorem phi_eq (h : k ≤ N) :
    phi p N k = exp ((2*(k:ℝ)-N)*logOdds p + N*drift p) := by
  have a : 0 < 1/2/p := by positivity
  have b : 0 < 1/2/(1-p) := by have := sub_pos.mpr hl; positivity
  rw [show (2*(k:ℝ)-N)*logOdds p + N*drift p =
    k*log (1/2/p) + ((N-k:ℕ):ℝ)*log (1/2/(1-p)) by
      rw [Nat.cast_sub h,logOdds,drift]; ring]
  rw [Real.exp_add,Real.exp_nat_mul,Real.exp_nat_mul,Real.exp_log a,Real.exp_log b,phi]

variable {I : Type} [DecidableEq I] {s t : Finset I}

theorem change_coin (h : t ⊆ s) :
    mass s (fun _ => p) t * phi p s.card t.card = mass s (fun _ => (1/2:ℝ)) t := by
  simp only [mass,prod_const,card_sdiff_of_subset h,phi]
  rw [mul_mul_mul_comm,← mul_pow,← mul_pow,mul_div_cancel₀ _ hp.ne',
    mul_div_cancel₀ _ (sub_pos.mpr hl).ne']
  norm_num

theorem square_coin (h : t ⊆ s) :
    mass s (fun _ => p) t * phi p s.card t.card ^ 2 =
      inflation p s.card * mass s (fun _ => 1-p) t := by
  have a : p * (1/2/p)^2 = 1/(4*p*(1-p))*(1-p) := by
    have := (sub_pos.mpr hl).ne'
    field_simp
    norm_num
  have b : (1-p) * (1/2/(1-p))^2 = 1/(4*p*(1-p))*p := by
    have := (sub_pos.mpr hl).ne'
    field_simp
    norm_num
  simp only [mass,prod_const,card_sdiff_of_subset h,phi,sub_sub_cancel]
  rw [mul_pow,pow_right_comm _ t.card 2,pow_right_comm _ (s.card-t.card) 2,
    mul_mul_mul_comm,← mul_pow,← mul_pow,a,b,mul_pow,mul_pow,mul_mul_mul_comm,
    ← pow_add,Nat.add_sub_of_le (card_le_card h),inflation]

theorem square_phi (s : Finset I) :
    (∑ t ∈ s.powerset, mass s (fun _ => p) t * phi p s.card t.card ^ 2) =
      inflation p s.card := by
  refine (sum_congr rfl (fun t ht => square_coin hp hl (mem_powerset.mp ht))).trans ?_
  rw [← Finset.mul_sum,mass_sum,mul_one]

omit hp hl in
theorem fair_coin (h : t ⊆ s) :
    mass s (fun _ => (1/2:ℝ)) t = (1/2:ℝ)^s.card := by
  simp only [mass,prod_const,card_sdiff_of_subset h,show (1:ℝ)-1/2=1/2 by norm_num,
    ← pow_add,Nat.add_sub_of_le (card_le_card h)]

/- On either error event pay with the centered square or the count.
The integer gap above zero matters on the low side. -/
omit hp hl in
theorem wrong_charge {z m f r : ℝ} (hm : 0 < m) (hf : 0 < f) (hr : 0 ≤ r)
    (hz : z = 0 ∨ 1 ≤ z)
    (bad : (z = 0 ∧ 1 ≤ r*(m*f)) ∨ (0 < z ∧ m*f ≤ r)) :
    m*f ≤ r*((z-m*f)^2 + z) := by
  rcases bad with ⟨rfl,h⟩|⟨a,b⟩
  · have q := mul_le_mul_of_nonneg_left h (mul_pos hm hf).le
    nlinarith only [q]
  have q := hz.resolve_left a.ne'
  exact b.trans (le_mul_of_one_le_right hr (le_add_of_nonneg_of_le (sq_nonneg _) q))

end
end Patterns.Trial
