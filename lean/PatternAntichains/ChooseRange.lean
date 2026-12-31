import PatternAntichains.RangeControl

namespace Patterns.Array
open Finset Marked Encoding
open scoped Classical
noncomputable section

open Filter Topology Trial
open Real (log exp sqrt)
variable {n k m l : ℕ}

theorem rate_choice (l : ℕ) {d ε : ℝ} (p : 0 < d) (h : 0 < ε) :
    ∃ ζ : ℝ, 0 < ζ ∧ ∃ A : ℕ, 32 ≤ A ∧
      ∀ α : ℝ, A/32 ≤ α → l*log 2/sqrt α ≤ d ∧ rate l α d ζ < ε := by
  let ζ := ε/2/(2:ℝ)^l
  have g : Tendsto sqrt atTop atTop := tendsto_atTop.2 fun b =>
    (eventually_ge_atTop (b^2)).mono (fun _ e => Real.le_sqrt_of_sq_le e)
  have t := g.const_div_atTop (l*log 2)
  have s := Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (g.atTop_mul_const p))
  have r := (((s.const_mul 2).add_const ζ).const_mul ((2:ℝ)^l))
  rw [mul_zero,zero_add,show (2:ℝ)^l*ζ = ε/2 by unfold ζ; field_simp] at r
  obtain ⟨x,hx⟩ := eventually_atTop.1 ((t.eventually_lt_const p).and
    (r.eventually_lt_const (by linarith : ε/2 < ε)))
  obtain ⟨A,k⟩ := exists_nat_gt (max 32 (32*x))
  have j : (32:ℝ) < A := (le_max_left _ _).trans_lt k
  refine ⟨ζ,by unfold ζ; positivity,A,by exact_mod_cast j.le,fun α e => ?_⟩
  have a := hx α (by linarith [(le_max_right _ _).trans_lt k])
  exact ⟨a.1.le,by simpa [rate,neg_mul] using a.2⟩

variable {A N v : ℕ}

theorem reserve_fraction (l : ℕ) (h : 1 ≤ A) {ε : ℝ} (p : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, ∀ N : ℕ, A*(2^k)^4 ≤ N →
      2*reserveBound l A k (2^k) ≤ N ∧
      (reserveBound l A k (2^k):ℝ) ≤ ε*N := by
  filter_upwards [(reserve_small l A).eventually_lt_const
    (lt_min p (by norm_num : (0:ℝ)<1/2))] with k b N d
  have j : (2^k)^4 ≤ N := (Nat.le_mul_of_pos_left _ h).trans d
  have z : ((2:ℝ)^k)^4 ≤ N := by exact_mod_cast j
  obtain ⟨a,c⟩ := lt_min_iff.mp b
  rw [div_lt_iff₀ (by positivity)] at a c
  refine ⟨?_,a.le.trans (mul_le_mul_of_nonneg_left z p.le)⟩
  exact_mod_cast (by linarith : 2*(reserveBound l A k (2^k):ℝ) ≤ N)

theorem variance_small {R : ℕ} {ε : ℝ} (p : 0 < N) (a : v ≤ N)
    (b : N ≤ v+R) (c : (R:ℝ) ≤ ε*N) : variance N v ≤ 2*ε := by
  have e : 0 < (N:ℝ) := by positivity
  have s : (N:ℝ) ≤ v+R := by exact_mod_cast b
  have j : (v:ℝ)/N ≤ sqrt v/sqrt N := by
    rw [div_le_div_iff₀ e (by positivity)]
    have q := Real.sqrt_le_sqrt (Nat.cast_le (α := ℝ) |>.mpr a)
    have t := mul_le_mul_of_nonneg_left q (by positivity : 0 ≤ sqrt v * sqrt N)
    nlinarith [congrArg (· * sqrt (N:ℝ)) (Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) v)),
      congrArg (sqrt (v:ℝ) * ·) (Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) N))]
  have r : 1-ε ≤ v/(N:ℝ) := (le_div_iff₀ e).mpr (by linarith)
  unfold variance
  linarith


theorem strip_small (A : ℕ) {ε : ℝ} (p : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, ∀ N : ℕ, 0 < N → N < 16*A*(2^k)^4 →
      stripRate N (32*k) (2^k+1) ≤ ε := by
  have z := tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2)
  have t := (z.comp (show Tendsto (fun k : ℕ => 8*k) atTop atTop from
    tendsto_atTop.2 fun b => (eventually_ge_atTop b).mono (fun _ e => by omega))).const_div_atTop
      (8*(16*(A:ℝ))^2)
  filter_upwards [k_scaled 320,t.eventually_lt_const p] with k a v N n b
  have r : 320*k ≤ 2^k := by exact_mod_cast a
  have g : min (32*k/2) ((2^k+1)/20) = 16*k := by omega
  have h : sqrt (N:ℝ) ≤ N := by
    have h1 : (1:ℝ) ≤ N := by exact_mod_cast n
    nlinarith [Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) N)]
  have c : (N:ℝ) ≤ 16*A*((2:ℝ)^k)^4 := by exact_mod_cast b.le
  rw [stripRate,g]
  refine le_trans (b := 8*(16*A*((2:ℝ)^k)^4)*(16*A*((2:ℝ)^k)^4)/2^(16*k)) ?_
    (le_trans (le_of_eq ?_) v.le)
  · have := h.trans c
    gcongr
  change _ = 8*(16*(A:ℝ))^2 / 2^(8*k)
  rw [mul_comm 16 k,mul_comm 8 k,pow_mul,pow_mul]
  field_simp

end
end Patterns.Array
