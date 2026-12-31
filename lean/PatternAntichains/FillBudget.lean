import PatternAntichains.ScaleCost

namespace Patterns.Array
open Finset Marked Encoding
open scoped Classical
noncomputable section

open Filter Topology Trial
open Real (log exp sqrt)
variable {n k m l : ℕ}

variable {A N x v : ℕ}

theorem block_scale (h : 1 ≤ A) (e : A ≤ N) :
    ∃ k : ℕ, A*(2^k)^4 ≤ N ∧ N < 16*A*(2^k)^4 := by
  have p : 0 < A := h
  obtain ⟨k,a,b⟩ := exists_nat_pow_near
    (show 1 ≤ N/A by exact (Nat.le_div_iff_mul_le p).mpr (by simpa))
    (by norm_num : 1 < (16:ℕ))
  have w : (2^k)^4 = (16:ℕ)^k := by rw [← pow_mul,mul_comm k,pow_mul]; rfl
  refine ⟨k,?_,?_⟩
  · rw [w,mul_comm]
    exact (Nat.le_div_iff_mul_le p).mp a
  rw [w,show 16*A*16^k = 16^(k+1)*A by rw [pow_succ]; ring]
  exact (Nat.div_lt_iff_lt_mul p).mp b

theorem large_scale (h : 1 ≤ A) (s : ℕ) :
    ∀ᶠ N in atTop, ∃ k ≥ s, A*(2^k)^4 ≤ N ∧ N < 16*A*(2^k)^4 := by
  filter_upwards [eventually_ge_atTop A,eventually_ge_atTop (16*A*(2^s)^4)] with N p b
  obtain ⟨k,u,v⟩ := block_scale h p
  refine ⟨k,?_,u,v⟩
  by_contra! e
  apply v.not_ge
  apply le_trans _ b
  gcongr
  · norm_num

theorem pack_volume (h : 0 < k) (a : 2*reserveBound l A k x ≤ N) :
    ∃ v : ℕ, 0 < v ∧
      let size := Trial.volume (Fin (2*k)) (Fin v) (x+1)
      let budget := reserveCost (l + 16*A*x^2) (16*A*x^2) l (x+1) (32*k)
      size + budget + (x+1)^2 ≤ N ∧ N ≤ size + reserveBound l A k x := by
  let c := reserveCost (l+16*A*x^2) (16*A*x^2) l (x+1) (32*k) + (x+1)^2
  let w := (2*k)^2*(x+1)^2
  let v := (N-c)/w
  have t : 0 < w := by unfold w; positivity
  have r : reserveBound l A k x = c+w := rfl
  rw [r] at a
  have b : 0 < v := (Nat.le_div_iff_mul_le t).mpr (by omega)
  have e : Trial.volume (Fin (2*k)) (Fin v) (x+1) = w*v := by
    simp [Trial.volume,w]
    ring
  have z : w*v ≤ N-c := Nat.mul_div_le _ _
  have g : N-c < w*(v+1) := by
    have := Nat.mod_add_div (N-c) w
    have := Nat.mod_lt (N-c) t
    unfold v
    rw [mul_add,mul_one]
    omega
  refine ⟨v,b,?_⟩
  dsimp only
  rw [e,r]
  rw [mul_add,mul_one] at g
  unfold c at *
  omega


variable {C V : Type} [Fintype C] [Fintype V]

theorem grid_room (p : 0 < x) (f : 0 < Fintype.card C)
    (b : N < 16*A*x^4)
    (r : Trial.volume C V (x+1) + reserveCost (l + 16*A*x^2) (16*A*x^2) l
      (x+1) (32*k) + (x+1)^2 ≤ N) :
    2*(Trial.volume C V (x+1)+gridExpense C V l (x+1) (32*k))+(x+1)^2 ≤ 2*N := by
  have j : Fintype.card (C × V) * x^2 ≤ Trial.volume C V (x+1) := by
    unfold Trial.volume
    exact Nat.mul_le_mul (Nat.le_mul_of_pos_left _ f) (by gcongr; omega)
  have u : Fintype.card (C × V) ≤ 16*A*x^2 := by
    apply le_of_mul_le_mul_right _ (by positivity : 0 < x^2)
    rw [mul_assoc,← pow_add]
    exact j.trans ((by omega : Trial.volume C V (x+1) ≤ N).trans b.le)
  have c : gridExpense C V l (x+1) (32*k) ≤
      reserveCost (l+16*A*x^2) (16*A*x^2) l (x+1) (32*k) :=
    reserve_mono (by omega) u le_rfl le_rfl
  omega

theorem Board.volume (P : Board C V n) :
    (Trial.volume C V (n+1):ℝ) = P.a*((n:ℝ)+1)^4 := by
  unfold Trial.volume Board.a
  push_cast
  field_simp

theorem Board.compact (P : Board C V n) (p : 0 < n)
    (b : A*n^4 ≤ 2*Trial.volume C V (n+1)) (c : Trial.volume C V (n+1) ≤ 16*A*n^4) :
    P.a ∈ Set.Icc ((A:ℝ)/32) (16*A) := by
  have x : 1 ≤ (n:ℝ) := by exact_mod_cast p
  have r : 0 ≤ P.a := by unfold Board.a; positivity
  have a : (A:ℝ)*n^4 ≤ 2*(Trial.volume C V (n+1):ℝ) := by exact_mod_cast b
  have t : (Trial.volume C V (n+1):ℝ) ≤ 16*A*(n:ℝ)^4 := by exact_mod_cast c
  rw [P.volume] at a t
  have z : 0 < (n:ℝ)^4 := by positivity
  have g := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    (show (n:ℝ)+1 ≤ 2*n by linarith) 4) r
  have y := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    (show (n:ℝ) ≤ n+1 by linarith) 4) r
  constructor <;> apply le_of_mul_le_mul_right _ z <;> linarith

end
end Patterns.Array
