import PatternAntichains.ActualSize

namespace Patterns.Array
open Finset Marked Encoding
open scoped Classical
noncomputable section

open Filter Topology Trial
open Real (log exp sqrt)
variable {n k m l : ℕ}

/-- Attainment for every fixed separated menu, simultaneously for the
largest level and the antichain on at most r lengths, at every sufficiently
large top length. There are no hypotheses on any array or experiment. -/
theorem fixed_menu {F : Finset (Word l)} {x t z : Word l → ℝ}
    {b δ d Λ : ℝ} {r : ℕ}
    (width_goal : b < (1-δ)*profile F z)
    (level_goal : ∀ a, δ + levelGroup x a < Λ)
    (hp : 0 < d) (hd : 0 < δ)
    (ht : Antitone t) (sep : ∀ a ∈ F, ∀ a' ∈ F, z a < z a' → t a < t a')
    (few : (F.image z).card ≤ r)
    (lo : ∀ a, x a+4*d ≤ t a) (hi : ∀ a ∈ F, t a+3*d ≤ z a) :
    ∀ᶠ N in atTop, Meets N r b Λ := by
  obtain ⟨q,ρ,hq,p,h⟩ := dimension_bridge width_goal level_goal hp hd ht sep few lo hi
  let u := δ*q/3
  have hu : 0 < u := by unfold u; positivity
  obtain ⟨ζ,y,A,a,w⟩ := rate_choice l hp hu
  let U := Set.Icc ((A:ℝ)/32) (16*A)
  have ha : (32:ℝ) ≤ A := by exact_mod_cast a
  have g : U ⊆ Set.Ioi 0 := fun _ b => lt_of_lt_of_le (by linarith : (0:ℝ)< A/32) b.1
  have k : IsCompact U := isCompact_Icc
  obtain ⟨M,m,v⟩ := load_control t k
  have big : 0 < M := by linarith
  obtain ⟨k₀,η,e,f⟩ := h (by positivity : 0 < 1/(2*M)) k g y
  have ready := actual_size (k₀ := k₀) t a m v e (lt_min p hu)
    (by positivity : 0 < u*d^2/2)
  filter_upwards [ready,f] with N size use
  obtain ⟨k',v',P,i,j,b,room,r,noise⟩ := size
  obtain ⟨l1,l2⟩ := le_min_iff.mp r
  obtain ⟨s,c⟩ := w P.a b.1
  apply use P i j b s room l1
  have n : variance N (Trial.volume (Fin (2*k')) (Fin v') (2^k'+1))/d^2 ≤ u := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  linarith [show 3*u = δ*q by unfold u; ring]

end
end Patterns.Array
