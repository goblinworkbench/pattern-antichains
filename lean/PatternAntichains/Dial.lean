import PatternAntichains.LabelStep

namespace Patterns.Array
open Finset Marked Encoding
open scoped Classical
noncomputable section

open Filter Topology Trial
open Real (log exp sqrt)
variable {n k m l : ℕ}

def bulk (n m j : ℕ) (t : ℝ) :=
  factor (1/n) (n+1)^j * factor (1/n) n^(m-j) * exp (-t)

theorem bulk_step (h : 2 ≤ n) (t : ℝ) {j : ℕ} (r : j < m) :
    bulk n m (j+1) t ≤ (1+4*(1/(n:ℝ)))*bulk n m j t := by
  let y := 1/(n:ℝ)
  have e : 2 ≤ (n:ℝ) := by exact_mod_cast h
  have p : 0 < (n:ℝ) := by linarith
  have a : 0 < y := by unfold y; positivity
  have b : y ≤ 1/2 := by unfold y; rw [div_le_iff₀ p]; linarith
  obtain ⟨u,_,_,v⟩ := label_steps h
  have s : factor y (n+1) ≤ (1+4*y)*factor y n := by
    refine le_trans v (le_trans ?_ (mul_le_mul_of_nonneg_left u (by positivity)))
    change 1+y ≤ (1+4*y)*(1-y)
    nlinarith
  have f := (factor_basic a (by linarith) (n+1)).1
  have g := (factor_basic a (by linarith) n).1
  unfold bulk
  rw [show m-j=m-(j+1)+1 by omega,pow_succ,pow_succ]
  convert mul_le_mul_of_nonneg_right s
    (by positivity : 0 ≤ factor y (n+1)^j * factor y n^(m-(j+1)) * exp (-t)) using 1 <;>
    unfold y <;> ring

theorem cross_step (f : ℕ → ℝ) {T q : ℝ} (p : 0 < T) (u : 1 ≤ q)
    (h : f 0 ≤ T) (b : T ≤ f m) (s : ∀ i < m, f (i+1) ≤ q * f i) :
    ∃ j ≤ m, f j ≤ T ∧ T ≤ q * f j := by
  induction m with
  | zero =>
    have := le_antisymm h b
    exact ⟨0,le_rfl,h,by rw [this]; nlinarith⟩
  | succ m ih =>
    rcases le_total (f m) T with a|a
    · exact ⟨m,by omega,a,b.trans (s m (by omega))⟩
    obtain ⟨j,k,g⟩ := ih a (fun i r => s i (by omega))
    exact ⟨j,by omega,g⟩

theorem tune_bulk (h : 2 ≤ n) {T t : ℝ} (p : 0 < T)
    (a : bulk n m 0 t ≤ T) (b : T ≤ bulk n m m t) :
    ∃ j ≤ m, bulk n m j t ≤ T ∧ T ≤ (1+4*(1/(n:ℝ)))*bulk n m j t :=
  cross_step (fun j => bulk n m j t) p (le_add_of_nonneg_right (by positivity))
    a b (fun _ r => bulk_step h t r)

theorem multiplied_share {x T y f w d : ℝ} (p : 0 < T) (a : x ≤ T) (b : T ≤ (1+4*y)*x)
    (z : 0 < y) (hw : 0 ≤ w) (u : w ≤ T) (e : |f-w/T| ≤ (d+3)*y) :
    |x*f - w| ≤ T*((d+7)*y) := by
  have r : 0 ≤ x := nonneg_of_mul_nonneg_right (p.le.trans b) (by positivity)
  have k : 0 ≤ w/T := div_nonneg hw p.le
  have v : w/T ≤ 1 := (div_le_one p).mpr u
  have c := mul_le_mul_of_nonneg_left e r
  rw [← abs_of_nonneg r,← abs_mul,abs_of_nonneg r] at c
  have t := mul_le_mul_of_nonneg_right a ((abs_nonneg _).trans e)
  have q := mul_le_mul_of_nonneg_right (by linarith : T-x ≤ 4*y*x) k
  have g := mul_le_mul_of_nonneg_left v (show 0 ≤ 4*y*x by positivity)
  have m := mul_le_mul_of_nonneg_left a (show 0 ≤ 4*y by positivity)
  have j := mul_le_mul_of_nonneg_right a k
  have i : T*(w/T)=w := by field_simp
  rw [abs_le] at c ⊢
  constructor <;> linarith


theorem bulk_ends (h : 2 ≤ n) (m : ℕ) (t : ℝ) :
    let y := 1/(n:ℝ)
    bulk n m 0 t ≤ exp (-t)/(1+m*(y/8)) ∧
      (1+m*(y/4))*exp (-t) ≤ bulk n m m t := by
  let y := 1/(n:ℝ)
  have e : 2 ≤ (n:ℝ) := by exact_mod_cast h
  have p : 0 < (n:ℝ) := by linarith
  have a : 0 < y := by unfold y; positivity
  have b : y ≤ 1/2 := by unfold y; rw [div_le_iff₀ p]; linarith
  obtain ⟨u,v,z,_⟩ := label_steps h
  have s : 0 ≤ factor y n := (factor_basic a (by linarith) n).1
  have k : factor y n * (1+y/8) ≤ 1 := by
    refine (mul_le_mul_of_nonneg_right v (by positivity : 0 ≤ 1+y/8)).trans ?_
    change (1-y/8)*(1+y/8) ≤ 1
    nlinarith
  have c := pow_le_pow_left₀ (mul_nonneg s (by positivity)) k m
  rw [mul_pow,one_pow] at c
  have g := one_add_mul_le_pow (show -2 ≤ y/8 by linarith) m
  have j := one_add_mul_le_pow (show -2 ≤ y/4 by linarith) m
  simp only [bulk,pow_zero,Nat.sub_zero,one_mul,Nat.sub_self,mul_one]
  constructor
  · rw [le_div_iff₀ (by positivity),mul_right_comm]
    exact mul_le_of_le_one_left (by positivity)
      ((mul_le_mul_of_nonneg_left g (pow_nonneg s m)).trans c)
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact j.trans (pow_le_pow_left₀ (by positivity) z _)

end
end Patterns.Array
