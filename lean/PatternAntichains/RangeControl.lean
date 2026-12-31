import PatternAntichains.FillBudget

namespace Patterns.Array
open Finset Marked Encoding
open scoped Classical
noncomputable section

open Filter Topology Trial
open Real (log exp sqrt)
variable {n k m l : ℕ}

theorem continuous_bundle (t : Word l → ℝ) (A : Word l) :
    Continuous (fun α => bundle α t A) := by
  apply continuous_finset_sum
  intro a _
  exact ((continuous_id.div_const 2).sub
    (continuous_id.sqrt.mul continuous_const)).rexp

def loadBound (t : Word l → ℝ) (α : ℝ) :=
  let T := bundle α t univ
  let E := exp (-(3*α/8))
  1 + T + E/T + T/E + T/bundle α t ∅

theorem load_cont (t : Word l → ℝ) : Continuous (loadBound t) := by
  have h := continuous_bundle t univ
  have e : Continuous fun α : ℝ => exp (-(3*α/8)) :=
    ((continuous_const.mul continuous_id).div_const 8).neg.rexp
  exact (((continuous_const.add h).add
    (e.div h (fun _ => (bundle_pos _).ne'))).add
      (h.div e (fun _ => (Real.exp_pos _).ne'))).add
        (h.div (continuous_bundle t ∅) (fun _ => (bundle_pos _).ne'))

theorem load_control (t : Word l → ℝ) {U : Set ℝ} (u : IsCompact U) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ α ∈ U, loadBound t α ≤ M := by
  obtain ⟨M,h⟩ := (u.image (load_cont t)).bddAbove
  exact ⟨max 1 M,le_max_left _ _,fun a ha => (h ⟨a,ha,rfl⟩).trans (le_max_right _ _)⟩

variable {C V : Type} [Fintype C] [Fintype V]

theorem Board.in_range (P : Board C V n) {M η : ℝ} {t : Word l → ℝ}
    (p : 0 < P.a) (u : 1 ≤ M) (h : loadBound t P.a ≤ M)
    (s : 8*M*n ≤ P.slots) (b : 2*M ≤ (n:ℝ))
    (e : M*((2^l+7)*(1/(n:ℝ))) < η) : InRange P t (1/(2*M)) η := by
  let T := bundle P.a t univ
  let E := exp (-P.drift)
  let B := bundle P.a t ∅
  have pt : 0 < T := bundle_pos _
  have pe : 0 < E := Real.exp_pos _
  have pb : 0 < B := bundle_pos _
  have pm : 0 < M := by linarith
  have pn : 0 < (n:ℝ) := by linarith
  change 1 + T + E/T + T/E + T/B ≤ M at h
  have t1 : T ≤ M := by linarith [div_pos pe pt,div_pos pt pe,div_pos pt pb]
  have r : E/T ≤ M := by linarith [div_pos pt pe,div_pos pt pb]
  have v : T/E ≤ M := by linarith [div_pos pe pt,div_pos pt pb]
  have j : T/B ≤ M := by linarith [div_pos pe pt,div_pos pt pe]
  have w : M ≤ P.slots*(1/(n:ℝ)/8) := by field_simp; linarith
  have k : M ≤ P.slots*(1/(n:ℝ)/4) := by field_simp; linarith
  refine ⟨p,?_,?_,?_,(mul_le_mul_of_nonneg_right t1 (by positivity)).trans_lt e⟩
  · rw [div_le_iff₀ (by positivity),mul_comm]
    exact (div_le_iff₀ pt).mp (r.trans (by linarith))
  · exact (div_le_iff₀ pe).mp (v.trans (by linarith))
  have g : 1/M ≤ B/T := by
    rw [div_le_div_iff₀ pm pt,mul_comm B,one_mul]
    exact (div_le_iff₀ pb).mp j
  rw [mul_div_assoc]
  apply le_trans _ (mul_le_mul_of_nonneg_left g (by positivity : 0 ≤ (n:ℝ)+1))
  field_simp
  linarith


theorem Board.many (P : Board C V n) {M : ℝ} (u : 1 ≤ P.a) (p : 0 < P.k)
    (s : 16*M*P.k ≤ n) : 8*M*n ≤ P.slots := by
  have t : 0 < Fintype.card (C × V) := Fintype.card_pos_iff.mpr ⟨P.hub⟩
  have j : (Fintype.card (C × V):ℝ) ≤ P.slots :=
    Nat.cast_le.mpr (by unfold Board.slots; omega)
  rw [Board.a,le_div_iff₀ (by positivity),P.degree] at u
  push_cast at u
  apply le_trans _ j
  apply le_of_mul_le_mul_right _ (by positivity : 0 < 2*(P.k:ℝ))
  linarith [mul_le_mul_of_nonneg_right s (Nat.cast_nonneg (α := ℝ) n),
    Nat.cast_nonneg (α := ℝ) n]

theorem k_scaled (M : ℝ) :
    ∀ᶠ k : ℕ in atTop, M*k ≤ (2:ℝ)^k := by
  have h := (tendsto_pow_const_div_const_pow_of_one_lt 1
    (by norm_num : (1:ℝ) < 2)).const_mul M
  rw [mul_zero] at h
  filter_upwards [h.eventually_lt_const zero_lt_one] with k u
  rw [pow_one,← mul_div_assoc,div_lt_one (by positivity)] at u
  exact u.le

theorem range_scale (l : ℕ) {M η : ℝ} (p : 1 ≤ M) (h : 0 < η) :
    ∀ᶠ k : ℕ in atTop, ∀ {C V : Type} [Fintype C] [Fintype V]
      (P : Board C V (2^k)) (t : Word l → ℝ), P.k = k → 1 ≤ P.a →
      loadBound t P.a ≤ M → InRange P t (1/(2*M)) η := by
  have g := tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2)
  have e := ((g.const_div_atTop 1).const_mul (2^l+7)).const_mul M
  rw [mul_zero,mul_zero] at e
  filter_upwards [g.eventually (eventually_ge_atTop (2*M)),k_scaled (16*M),
    e.eventually_lt_const h,eventually_gt_atTop 0] with k a b c d C V fc fv P t r u w
  apply P.in_range (by linarith) p w (P.many u (by omega) _) <;> push_cast
  · exact a
  · exact c
  simpa [r] using b

end
end Patterns.Array
