import PatternAntichains.Together

namespace Patterns.Array
open Finset Marked Encoding
open scoped Classical
noncomputable section

open Filter Topology Trial
open Real (log exp sqrt)
variable {n k m l : ℕ}

/-- A single interval serves any finite family of groupings of the same
menu. Each grouping can use a different set of words and length budget. -/
theorem joint_menu {J : Type} [Fintype J] {x : Word l → ℝ} {Λ : ℝ} {R : J → Request l}
    (ht : Antitone x) (level : ∀ a, levelGroup x a < Λ)
    (legal : ∀ j, (R j).legal x) :
    ∀ᶠ N in atTop, Joint N Λ R := by
  obtain ⟨d,hp,cap,slack⟩ := joint_slack level legal
  obtain ⟨ρ,p,u⟩ := joint_counts R slack
  let t := baseLine x d
  have mono : Antitone t := fun _ _ h => add_le_add (ht h) le_rfl
  obtain ⟨q,hq,w⟩ := menu_windows (topLine x d) hp
  obtain ⟨q',hq',w'⟩ := low_windows x hp
  let Q := min q q'
  have qpos : 0 < Q := lt_min hq hq'
  let e := d*Q/3
  have he : 0 < e := by unfold e; positivity
  obtain ⟨ζ,y,A,a,rateBound⟩ := rate_choice l hp he
  let U := Set.Icc ((A:ℝ)/32) (16*A)
  have ha : (32:ℝ) ≤ A := by exact_mod_cast a
  have g : U ⊆ Set.Ioi 0 := fun _ b => lt_of_lt_of_le (by linarith : (0:ℝ)< A/32) b.1
  have k : IsCompact U := isCompact_Icc
  obtain ⟨M,m,v⟩ := load_control t k
  have big : 0 < M := by linarith
  obtain ⟨a₀,_,minT⟩ := exists_min_image univ t univ_nonempty
  obtain ⟨a₁,_,maxT⟩ := exists_max_image univ t univ_nonempty
  obtain ⟨k₀,η,ηp,h⟩ := one_graph (γ := d) (by positivity : 0 < 1/(2*M)) k g
    (isCompact_Icc (a := t a₀-d) (b := t a₁)) y
  have ready := actual_size (k₀ := k₀) t a m v ηp (lt_min p he)
    (by positivity : 0 < e*d^2/2)
  filter_upwards [ready,w,w',u,ceiling_limit x hp cap,eventually_gt_atTop 0]
    with N size win low count levels pos
  obtain ⟨i,j,P,ok,grow,α,room,r,noise⟩ := size
  obtain ⟨W,eq,aa,tuned,matched⟩ := P.choose_labels ok (by positivity)
  obtain ⟨shift,tail⟩ := rateBound P.a α.1
  let z := target P.a t
  have bounds (a) : t a - d ≤ z a ∧ z a ≤ t a := by
    obtain ⟨r,s⟩ := target_bounds ok.pos mono a
    exact ⟨(sub_le_sub le_rfl shift).trans r,s⟩
  have mem (a) : z a ∈ Set.Icc (t a₀-d) (t a₁) :=
    ⟨(sub_le_sub (minT a (mem_univ a)) le_rfl).trans (bounds a).1,
      (bounds a).2.trans (maxT a (mem_univ a))⟩
  rw [← aa] at α
  obtain ⟨G,_,tails⟩ := h W tuned grow α z mem (by rw [aa]; exact matched)
  rw [aa] at tails
  rw [← eq] at room r
  obtain ⟨r1,r2⟩ := le_min_iff.mp r
  have n : variance N (Trial.volume (Fin (2*i)) (Fin j) (2^i+1))/d^2 ≤ e := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  have cost : rate l P.a d ζ + variance N (Trial.volume (Fin (2*i)) (Fin j) (2^i+1))/d^2 +
      stripRate N W.L (2^i+1) ≤ d*Q := by linarith [show 3*e = d*Q by unfold e; ring]
  have rp : 0 ≤ rate l P.a d ζ := by unfold rate; positivity
  exact W.simultaneous G hp ht legal tails room levels
    (fun j => count j _ _ r1) (by
      intro a
      obtain ⟨J,u,b,g⟩ := (win a).2
      have s : z a+d+d ≤ topLine x d a-d := by
        change _ ≤ x a+7*d-d
        linarith [show z a ≤ x a+4*d from (bounds a).2]
      exact ⟨J,u,fun k hk => s.trans (b k hk),
        paid_window pos rp hp qpos cost
          ((mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)).trans g)⟩) (by
      intro a
      obtain ⟨J,u,b,g⟩ := low a
      have s : x a+d ≤ z a-d-d := by linarith [show x a+4*d-d ≤ z a from (bounds a).1]
      exact ⟨J,u,fun k hk => (b k hk).trans s,
        paid_window pos rp hp qpos cost
          ((mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)).trans g)⟩)

end
end Patterns.Array
