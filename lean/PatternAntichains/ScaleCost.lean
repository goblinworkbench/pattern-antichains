import PatternAntichains.Attainment

namespace Patterns.Array
open Finset Marked Encoding
open scoped Classical
noncomputable section

open Filter Topology Trial
open Real (log exp sqrt)
variable {n k m l : ℕ}

/-- A bound on the bidegree in κ and X = 2^κ. -/
def Scaled (f : ℕ → ℕ → ℕ) (a b : ℕ) :=
  ∀ k x : ℕ, 1 ≤ k → 1 ≤ x → f k x ≤ f 1 1 * k^a * x^b

variable {f g : ℕ → ℕ → ℕ} {a b c d : ℕ}

theorem Scaled.weaken (p : Scaled f a b) (u : a ≤ c) (v : b ≤ d) : Scaled f c d := by
  intro k x h j
  apply (p k x h j).trans
  gcongr <;> assumption

theorem Scaled.plus (p : Scaled f a b) (q : Scaled g c d) :
    Scaled (fun k x => f k x + g k x) (max a c) (max b d) := by
  intro k x h j
  simp only [add_mul]
  exact add_le_add ((p.weaken (le_max_left _ _) (le_max_left _ _)) k x h j)
    ((q.weaken (le_max_right _ _) (le_max_right _ _)) k x h j)

theorem Scaled.times (p : Scaled f a b) (q : Scaled g c d) :
    Scaled (fun k x => f k x * g k x) (a+c) (b+d) := by
  intro k x h j
  apply (Nat.mul_le_mul (p k x h j) (q k x h j)).trans
  rw [pow_add,pow_add]
  exact le_of_eq (by ring)

theorem Scaled.num (n : ℕ) : Scaled (fun _ _ => n) 0 0 := by
  intro k x _ _
  simp

theorem ScaleK : Scaled (fun k _ => k) 1 0 := by
  intro k x _ _
  simp

theorem ScaleX : Scaled (fun _ x => x) 0 1 := by
  intro k x _ _
  simp

theorem cost_scaled {M N L D l : ℕ → ℕ → ℕ} (m : Scaled M 0 2) (n : Scaled N 0 2)
    (r : Scaled l 0 0) (u : Scaled D 0 1) (v : Scaled L 1 0) :
    Scaled (fun k x => reserveCost (M k x) (N k x) (l k x) (D k x) (L k x)) 3 3 := by
  have c := Scaled.num
  have b := ((c 2).times (m.plus n)).plus (c 4)
  have a := ((((c 7).times v).plus ((c 4).times u)).plus ((m.plus n).times u)).plus ((c 2).times r)
  have o := (((c 2).times (m.plus n)).plus (c 1)).times
    ((((c 4).times v).times v).plus ((c 2).times (u.plus v)))
  have w := u.times ((((c 2).times v).plus (r.times v)).plus (c 1))
  have t := ((c 8).times v).times v
  have cols := ((((((c 2).times b).plus (c 1)).times (w.plus t)).plus (v.times a)).plus o).plus o
  have thick := (c 1).plus ((c 3).times t)
  have en := v.times ((c 1).plus ((c 3).times o))
  have anchors := ((((b.times (((c 8).times v).times thick)).plus (a.times thick)).plus en).plus en)
  have fill := (v.times cols).plus (o.times v)
  have side := (c 2).times v
  have ties := (m.times (u.times ((c 2).times side))).plus
    (n.times (u.times ((c 2).times (side.plus (c 1)))))
  have res := ((anchors.plus (fill.plus fill)).plus ties).plus (r.times (u.times ((c 4).times v)))
  have e (i : ℕ) : i+4-3=i+1 := by omega
  simp only [reserveCost,e]
  exact res

theorem reserve_mono {m' n' d' l' D L : ℕ} (a : m ≤ m') (b : n ≤ n') (c : D ≤ d') (d : L ≤ l') :
    reserveCost m n l D L ≤ reserveCost m' n' l d' l' := by
  unfold reserveCost
  dsimp
  gcongr


def reserveBound (l A k x : ℕ) :=
  reserveCost (l + 16*A*x^2) (16*A*x^2) l (x+1) (32*k) + (x+1)^2 +
    (2*k)^2*(x+1)^2

theorem reserve_scale (l A : ℕ) : Scaled (reserveBound l A) 3 3 := by
  have c := Scaled.num
  have d := ScaleX.plus (c 1)
  have b := ((c 16).times (c A)).times (ScaleX.times ScaleX)
  have s := cost_scaled ((c l).plus b) b (c l) d ((c 32).times ScaleK)
  have w := d.times d
  have t := (c 2).times ScaleK
  have e := (s.plus w).plus ((t.times t).times w)
  change Scaled (fun k x => reserveBound l A k x) 3 3
  simp only [reserveBound,pow_two]
  exact e

theorem reserve_small (l A : ℕ) :
    Tendsto (fun k : ℕ => (reserveBound l A k (2^k):ℝ)/(2^k:ℝ)^4) atTop (𝓝 0) := by
  have t := (tendsto_pow_const_div_const_pow_of_one_lt 3
    (by norm_num : (1:ℝ) < 2)).const_mul (reserveBound l A 1 1:ℝ)
  rw [mul_zero] at t
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds t
    (Eventually.of_forall (fun _ => by positivity)) ?_
  filter_upwards [eventually_ge_atTop 1] with k h
  have g : (reserveBound l A k (2^k):ℝ) ≤ (reserveBound l A 1 1:ℝ) * k^3 * ((2:ℝ)^k)^3 := by
    exact_mod_cast reserve_scale l A k (2^k) h (Nat.one_le_two_pow)
  apply (div_le_div_of_nonneg_right g (by positivity)).trans
  exact le_of_eq (by field_simp)

end
end Patterns.Array
