import PatternAntichains.BothWindows

namespace Patterns.Array
open Finset Marked Encoding
open scoped Classical
noncomputable section

open Filter Topology Trial
open Real (log exp sqrt)
variable {n k m l : ℕ}

open Matching Moment Sites

/-- Fixed-menu attainment from dimension inequalities. Both bounds are
for the very same interval. The only input data at length N are sizes. -/
theorem dimension_bridge {F : Finset (Word l)} {x t z : Word l → ℝ}
    {b δ d Λ : ℝ} {r : ℕ}
    (width_goal : b < (1-δ)*profile F z)
    (level_goal : ∀ a, δ + levelGroup x a < Λ)
    (hp : 0 < d) (hd : 0 < δ)
    (ht : Antitone t) (sep : ∀ a ∈ F, ∀ a' ∈ F, z a < z a' → t a < t a')
    (few : (F.image z).card ≤ r)
    (lo : ∀ a, x a+4*d ≤ t a) (hi : ∀ a ∈ F, t a+3*d ≤ z a) :
    ∃ q ρ : ℝ, 0 < q ∧ 0 < ρ ∧
    ∀ {c ζ : ℝ} {U : Set ℝ}, 0 < c → IsCompact U → U ⊆ Set.Ioi 0 → 0 < ζ →
    ∃ k₀ : ℕ, ∃ η : ℝ, 0 < η ∧ ∀ᶠ N : ℕ in atTop,
    ∀ {C V : Type} [Fintype C] [Fintype V] [DecidableEq C] [DecidableEq V]
      {n} (P : Board C V n), InRange P t c η → k₀ ≤ P.k → P.a ∈ U →
      l*log 2/sqrt P.a ≤ d →
      2*(Trial.volume C V (n+1) + gridExpense C V l (n+1) P.L)+(n+1)^2 ≤ 2*N →
      stripRate N P.L (n+1) ≤ ρ →
      rate l P.a d ζ + variance N (Trial.volume C V (n+1))/d^2 +
        stripRate N P.L (n+1) ≤ δ*q →
      Meets N r b Λ := by
  obtain ⟨q,hq,w⟩ := menu_windows z hp
  obtain ⟨q',hq',w'⟩ := low_windows x hp
  obtain ⟨ρ,p,u⟩ := profile_lower width_goal
  obtain ⟨a₀,_,minT⟩ := exists_min_image univ t univ_nonempty
  obtain ⟨a₁,_,maxT⟩ := exists_max_image univ t univ_nonempty
  have qpos := lt_min hq hq'
  refine ⟨_,ρ,qpos,p,?_⟩
  intro c ζ U hc hu hx hz
  obtain ⟨k₀,η,y,h⟩ := one_graph (γ := d) hc hu hx
    (isCompact_Icc (a := t a₀-d) (b := t a₁)) hz
  refine ⟨k₀,η,y,?_⟩
  filter_upwards [w,w',u,ceiling_limit x hd level_goal,eventually_gt_atTop 0]
    with N win low count levels pos C V fc fv dc dv n P ready grow α shift room strip cost
  obtain ⟨W,eq,aa,tuned,matched⟩ := P.choose_labels ready hc
  let v := target P.a t
  have bounds (a) : t a - d ≤ v a ∧ v a ≤ t a := by
    obtain ⟨r,s⟩ := target_bounds ready.pos ht a
    exact ⟨(sub_le_sub le_rfl shift).trans r,s⟩
  have mem (a) : v a ∈ Set.Icc (t a₀-d) (t a₁) :=
    ⟨(sub_le_sub (minT a (mem_univ a)) le_rfl).trans (bounds a).1,
      (bounds a).2.trans (maxT a (mem_univ a))⟩
  rw [← aa] at α
  obtain ⟨g,_,tails⟩ := h W tuned grow α v mem (by rw [aa]; exact matched)
  rw [aa] at tails
  rw [← eq] at room strip cost
  have order : ∀ a ∈ F, ∀ a' ∈ F, cut N (z a) < cut N (z a') → t a < t a' :=
    fun a e a' f g => sep a e a' f (lt_of_not_ge fun r => g.not_ge (cut_mono N r))
  have pay := W.two_sided g hp hd tails room F (fun a => cut N (z a)) (fun a => cut N (x a))
    t ht order ((cut_count F z N).trans few) (fun a _ => (win a).1)
  have hpos : 0 ≤ rate l P.a d ζ := by unfold rate; positivity
  have full := pay (by
    intro a ha
    obtain ⟨J,i,j,r⟩ := (win a).2
    exact ⟨J,i,fun k hk => le_trans (by linarith [(bounds a).2,hi a ha]) (j k hk),
      paid_window pos hpos hd qpos cost
        ((mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)).trans r)⟩) (by
    intro a
    obtain ⟨J,i,j,r⟩ := low a
    exact ⟨J,i,fun k hk => le_trans (j k hk) (by linarith [(bounds a).1,lo a]),
      paid_window pos hpos hd qpos cost
        ((mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)).trans r)⟩)
  obtain ⟨π,len,hπ,f,a⟩ := full
  exact ⟨_,π,len,hπ,largest_bound (fun i => (f i).trans_lt (levels i)),
    lt_of_add_lt_add_right ((count _ _ strip).trans_le a)⟩

end
end Patterns.Array
