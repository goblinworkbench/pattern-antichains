import PatternAntichains.MenuWindows

namespace Patterns.Array
open Finset Marked Encoding
open scoped Classical
noncomputable section

open Filter Topology Trial
open Real (log exp sqrt)
variable {n k m l : ℕ}

open Matching Moment Sites

/-- The scalar conclusion needed in the extremal theorem. -/
def Attains (N r : ℕ) (b : ℝ) :=
  ∃ σ π : Pattern, π.len = N ∧ σ ≤ π ∧ b * central N < (widthAtMost σ π r:ℝ)

theorem profile_lower {F : Finset (Word l)} {z : Word l → ℝ} {b δ : ℝ}
    (goal : b < (1-δ)*profile F z) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ᶠ N in atTop, ∀ L D, stripRate N L D ≤ ρ →
      b * central N + stripLoss N L D < (1-δ)*menuTotal N F (fun a => cut N (z a)) := by
  obtain ⟨r,p,q⟩ := exists_between goal
  refine ⟨r-b,sub_pos.mpr p,?_⟩
  filter_upwards [((cut_profile F z).const_mul (1-δ)).eventually_const_lt q,
    eventually_gt_atTop 0] with N h n L D e
  rw [← mul_div_assoc] at h
  have a := (lt_div_iff₀ (central_pos N)).mp h
  have d := (div_le_iff₀ (central_pos N)).mp ((strip_rate n).trans e)
  linarith

def rate (l : ℕ) (α γ ζ : ℝ) := 2^l*(2*exp (-sqrt α*γ)+ζ)

/-- The comparison windows and the level counts are now internal. Every
large enough input satisfying the scalar budget attains the given profile. -/
theorem profile_bridge {F : Finset (Word l)} {t z : Word l → ℝ} {b δ d : ℝ} {r : ℕ}
    (goal : b < (1-δ)*profile F z) (hp : 0 < d) (hd : 0 < δ)
    (ht : Antitone t) (sep : ∀ a ∈ F, ∀ a' ∈ F, z a < z a' → t a < t a')
    (few : (F.image z).card ≤ r) :
    ∃ q ρ : ℝ, 0 < q ∧ 0 < ρ ∧
    ∀ {c γ ζ ε : ℝ} {U T : Set ℝ}, 0 < c → IsCompact U → U ⊆ Set.Ioi 0 →
      IsCompact T → 0 < ζ → 0 < ε →
    ∃ k₀ : ℕ, ∃ η : ℝ, 0 < η ∧ ∀ᶠ N in atTop,
    ∀ {C V : Type} [Fintype C] [Fintype V] [DecidableEq C] [DecidableEq V]
      {D κ} (W : Circuit C V D l), Tuned W c κ → k₀ ≤ κ → W.alpha ∈ U →
      ∀ v : Word l → ℝ, (∀ a, v a ∈ T) → (∀ a ∈ F, v a+γ+ε ≤ z a-d) →
      (∀ a, |W.mass a - exp (W.alpha/2-sqrt W.alpha*v a)| < η) →
      2*(Trial.volume C V D + gridExpense C V l D W.L)+D^2 ≤ 2*N →
      stripRate N W.L D ≤ ρ →
      rate l W.alpha γ ζ + variance N (Trial.volume C V D)/ε^2 + stripRate N W.L D ≤ δ*q →
      Attains N r b := by
  obtain ⟨q,hq,w⟩ := menu_windows z hp
  obtain ⟨ρ,p,u⟩ := profile_lower goal
  refine ⟨q,ρ,hq,p,?_⟩
  intro c γ ζ ε U T hc hu hx ht' hz he
  obtain ⟨k₀,η,y,h⟩ := menu_bridge (γ := γ) hc hu hx ht' hz
  refine ⟨k₀,η,y,?_⟩
  filter_upwards [w,u,eventually_gt_atTop 0] with N win count n C V fc fv dc dv D κ W
    ready grow α v cmp gap tune room strip cost
  have order : ∀ a ∈ F, ∀ a' ∈ F, cut N (z a) < cut N (z a') → t a < t a' :=
    fun a e a' f g => sep a e a' f (lt_of_not_ge fun r => g.not_ge (cut_mono N r))
  have pass := h W ready grow α v cmp tune room F (fun a => cut N (z a)) t ε δ he ht
    order ((cut_count F z N).trans few) (fun a _ => (win a).1)
  suffices p : ∃ σ π : Pattern, π.len = N ∧ σ ≤ π ∧
      (1-δ)*menuTotal N F (fun a => cut N (z a)) ≤ (widthAtMost σ π r:ℝ) + stripLoss N W.L D by
    obtain ⟨σ,π,e,a,u⟩ := p
    exact ⟨σ,π,e,a,lt_of_add_lt_add_right ((count W.L D strip).trans_le u)⟩
  apply pass
  intro a ha
  obtain ⟨J,i,j,g⟩ := (win a).2
  refine ⟨J,i,fun k hk => (gap a ha).trans (j k hk),lt_of_lt_of_le (by positivity) g,?_⟩
  apply (transfer_rate n (l := l) (by positivity)).trans
  exact (mul_le_mul_of_nonneg_right cost (by positivity)).trans
    (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left g hd.le)

end
end Patterns.Array
