import PatternAntichains.WordOrder

namespace Patterns.Array
open Finset Marked Encoding
open scoped Classical
noncomputable section

open Filter Topology Trial
open Real (log exp sqrt)
variable {n k m l : ℕ}

variable {u v p q : ℝ}

def ordinate (p : ℝ) := sqrt (-2*log p)
def bell (z : ℝ) := exp (-(z^2)/2)

theorem ordinate_nonneg (p : ℝ) : 0 ≤ ordinate p := Real.sqrt_nonneg _

theorem bell_inverse (a : 0 < p) (b : p ≤ 1) : bell (ordinate p) = p := by
  have h := Real.log_nonpos a.le b
  rw [bell,ordinate,Real.sq_sqrt (by linarith),show -(-2*log p)/2=log p by ring,
    Real.exp_log a]

theorem ordinate_le (a : 0 < p) (b : p ≤ 1) (c : 0 < q) (d : q ≤ 1) :
    ordinate p ≤ ordinate q ↔ q ≤ p := by
  constructor
  · intro h
    have e : bell (ordinate q) ≤ bell (ordinate p) := by
      apply Real.exp_le_exp.mpr
      linarith [pow_le_pow_left₀ (ordinate_nonneg p) h 2]
    rwa [bell_inverse a b,bell_inverse c d] at e
  intro h
  exact Real.sqrt_le_sqrt (by linarith [Real.log_le_log c h])

def heightAt (u : ℝ) (a : Word l) := max u (quantile a)
def menuPrice (u : ℝ) (a : Word l) := u / heightAt u a
def prices (u : ℝ) (a : Word l) := ordinate (menuPrice u a)

theorem price_range (a : 0 < u) (i : Word l) :
    0 < menuPrice u i ∧ menuPrice u i ≤ 1 := by
  have e : 0 < heightAt u i := a.trans_le (le_max_left _ _)
  exact ⟨div_pos a e,(div_le_one e).mpr (le_max_left _ _)⟩

theorem price_order (a : 0 < u) (i j : Word l) :
    prices u i ≤ prices u j ↔ heightAt u i ≤ heightAt u j := by
  obtain ⟨p,q⟩ := price_range a i
  obtain ⟨r,s⟩ := price_range a j
  have v : 0 < heightAt u i := a.trans_le (le_max_left _ _)
  have w : 0 < heightAt u j := a.trans_le (le_max_left _ _)
  rw [prices,prices,ordinate_le p q r s,menuPrice,menuPrice,
    div_le_div_iff₀ w v,mul_le_mul_iff_right₀ a]

theorem prices_anti (a : 0 < u) : Antitone (prices (l := l) u) :=
  fun i j h => (price_order a j i).mpr (max_le_max le_rfl (quantile_anti h))

theorem prefix_count (a : 0 < u) (i : Word l) :
    prefixWords (prices u) i = bottomPart l (heightAt u i) := by
  ext j
  simp only [prefixWords,bottomPart,mem_filter,mem_univ,true_and,price_order a,
    heightAt,max_le_iff]
  exact and_iff_right (le_max_left _ _)

theorem level_price (a : 0 < u) (b : u ≤ 1) (i : Word l) :
    levelGroup (prices u) i ≤ u := by
  have g : heightAt u i ≤ 1 := max_le b (quantile_le_one _)
  have v : 0 < heightAt u i := a.trans_le (le_max_left _ _)
  have t := (bottom_weights l v.le g).2
  obtain ⟨p,q⟩ := price_range a i
  rw [levelGroup,profile,prefix_count a,max_eq_right (show 0 ≤ prices u i from ordinate_nonneg _),
    sum_const,nsmul_eq_mul,← mul_assoc]
  change _ * bell (ordinate (menuPrice u i)) ≤ u
  rw [bell_inverse p q]
  apply (mul_le_mul_of_nonneg_right t p.le).trans
  rw [menuPrice,mul_div_cancel₀ _ v.ne']

end
end Patterns.Array
