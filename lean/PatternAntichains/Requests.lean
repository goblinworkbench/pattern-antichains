import PatternAntichains.FixedMenu

namespace Patterns.Array
open Finset Marked Encoding
open scoped Classical
noncomputable section

open Filter Topology Trial
open Real (log exp sqrt)
variable {n k m l : ℕ}

structure Request (l : ℕ) where
  F : Finset (Word l)
  z : Word l → ℝ
  r : ℕ
  b : ℝ

def Request.legal (R : Request l) (x : Word l → ℝ) :=
  (∀ a ∈ R.F, x a ≤ R.z a) ∧
  (∀ a ∈ R.F, ∀ a' ∈ R.F, R.z a < R.z a' → x a < x a') ∧
  (R.F.image R.z).card ≤ R.r ∧ R.b < profile R.F R.z

def Request.move (R : Request l) (d : ℝ) (a : Word l) := R.z a + 7*d

def Request.hit (R : Request l) (N : ℕ) (σ π : Pattern) :=
  R.b * central N < (widthAtMost σ π R.r:ℝ)

variable {J : Type} [Fintype J] {x : Word l → ℝ} {Λ : ℝ} {R : J → Request l}

def Joint (N : ℕ) (Λ : ℝ) (R : J → Request l) :=
  ∃ σ π : Pattern, π.len = N ∧ σ ≤ π ∧
    (largest σ π:ℝ) < Λ*central N ∧ ∀ j, (R j).hit N σ π

theorem Request.cont (Q : Request l) : Continuous (fun d => profile Q.F (Q.move d)) := by
  apply continuous_finset_sum
  intro a _
  exact continuous_const.mul (((((continuous_const.add
    (continuous_const.mul continuous_id)).pow 2).neg).div_const 2).rexp)

theorem Request.count (Q : Request l) (d : ℝ) (N : ℕ) :
    (Q.F.image fun a => cut N (Q.move d a)).card ≤ (Q.F.image Q.z).card := by
  apply (cut_count Q.F (Q.move d) N).trans
  have h : Q.move d = (fun y => y + 7*d) ∘ Q.z := rfl
  rw [h,← image_image]
  exact card_image_le

theorem joint_slack (level : ∀ a, levelGroup x a < Λ) (legal : ∀ j, (R j).legal x) :
    ∃ d : ℝ, 0 < d ∧ (∀ a, d + levelGroup x a < Λ) ∧
      ∀ j, (R j).b < (1-d)*profile (R j).F ((R j).move d) := by
  have cap : ∀ᶠ d in 𝓝 (0:ℝ), ∀ a, d + levelGroup x a < Λ :=
    eventually_all.mpr fun a =>
      ((tendsto_id (α := ℝ) (x := 𝓝 0)).add_const _).eventually_lt_const (by simpa using level a)
  have widths : ∀ᶠ d in 𝓝 (0:ℝ), ∀ j, (R j).b < (1-d)*profile (R j).F ((R j).move d) := by
    apply eventually_all.mpr
    intro j
    have h := ((continuous_const.sub continuous_id).mul (R j).cont :
      Continuous (fun d => (1-d)*profile (R j).F ((R j).move d)))
    apply (h.tendsto 0).eventually_const_lt
    simpa [show (R j).move 0 = (R j).z by funext i; simp [Request.move]] using (legal j).2.2.2
  have e := (cap.and widths).filter_mono (nhdsWithin_le_nhds (s := Set.Ioi 0))
  have pos : ∀ᶠ d in 𝓝[>] (0:ℝ), 0 < d := self_mem_nhdsWithin
  exact (pos.and e).exists

theorem joint_counts (R : J → Request l) {d : ℝ}
    (good : ∀ j, (R j).b < (1-d)*profile (R j).F ((R j).move d)) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ᶠ N in atTop, ∀ j L D, stripRate N L D ≤ ρ →
      (R j).b * central N + stripLoss N L D <
        (1-d)*menuTotal N (R j).F (fun a => cut N ((R j).move d a)) := by
  choose u h w using fun j => profile_lower (good j)
  have e : ∃ ρ > (0:ℝ), ∀ j, ρ ≤ u j := by
    cases isEmpty_or_nonempty J with
    | inl v => exact ⟨1,one_pos,fun j => isEmptyElim j⟩
    | inr v =>
      obtain ⟨a,_,b⟩ := exists_min_image univ u univ_nonempty
      exact ⟨_,h a,fun j => b j (mem_univ _)⟩
  obtain ⟨ρ,p,g⟩ := e
  exact ⟨ρ,p,eventually_all.mpr fun j =>
    (w j).mono (fun _ f L D r => f L D (r.trans (g j)))⟩

end
end Patterns.Array
