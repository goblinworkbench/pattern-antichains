import PatternAntichains.ChooseRange

namespace Patterns.Array
open Finset Marked Encoding
open scoped Classical
noncomputable section

open Filter Topology Trial
open Real (log exp sqrt)
variable {n k m l : ℕ}

theorem actual_size (t : Word l → ℝ) {A k₀ : ℕ} {M η ρ ε : ℝ} (b : 32 ≤ A)
    (m : 1 ≤ M)
    (ctrl : ∀ α ∈ Set.Icc ((A:ℝ)/32) (16*A), loadBound t α ≤ M)
    (e : 0 < η) (r : 0 < ρ) (z : 0 < ε) :
    ∀ᶠ N in atTop, ∃ k v : ℕ, ∃ P : Board (Fin (2*k)) (Fin v) (2^k),
      InRange P t (1/(2*M)) η ∧ k₀ ≤ P.k ∧ P.a ∈ Set.Icc ((A:ℝ)/32) (16*A) ∧
      2*(Trial.volume (Fin (2*k)) (Fin v) (2^k+1) +
        gridExpense (Fin (2*k)) (Fin v) l (2^k+1) P.L)+(2^k+1)^2 ≤ 2*N ∧
      stripRate N P.L (2^k+1) ≤ ρ ∧
      variance N (Trial.volume (Fin (2*k)) (Fin v) (2^k+1)) ≤ 2*ε := by
  have a : 1 ≤ A := by omega
  have grow : Tendsto (fun k : ℕ => (2:ℕ)^k) atTop atTop :=
    tendsto_atTop.2 fun i => (eventually_ge_atTop i).mono
      (fun k h => h.trans (Nat.lt_two_pow_self (n := k)).le)
  obtain ⟨s,h⟩ := eventually_atTop.1 ((eventually_ge_atTop k₀).and
    ((eventually_gt_atTop 0).and ((grow.eventually (eventually_ge_atTop 20)).and
      ((reserve_fraction l a z).and ((strip_small A r).and (range_scale l m e))))))
  filter_upwards [large_scale a s,eventually_gt_atTop 0] with N u p
  obtain ⟨k,ks,g,y⟩ := u
  obtain ⟨k0,kp,x,cost,strips,fit⟩ := h k ks
  obtain ⟨j,f⟩ := cost N g
  obtain ⟨v,vp,vol,small⟩ := pack_volume kp j
  let P : Board (Fin (2*k)) (Fin v) (2^k) := {
    k := k
    L := 32*k
    size := rfl
    degree := Fintype.card_fin _
    big := by omega
    wide := by omega
    hub := (⟨0,by omega⟩,⟨0,vp⟩) }
  have pp : 0 < (2:ℕ)^k := by positivity
  have u : Trial.volume (Fin (2*k)) (Fin v) (2^k+1) ≤ N := by omega
  have w := P.compact pp (by omega) (u.trans y.le)
  have a32 : (32:ℝ) ≤ A := by exact_mod_cast b
  have hi : 1 ≤ P.a := le_trans (by linarith : (1:ℝ) ≤ A/32) w.1
  exact ⟨k,v,P,fit P t rfl hi (ctrl _ w),k0,w,
    grid_room pp (by rw [Fintype.card_fin]; omega) y vol,strips N p y,variance_small p u small f⟩

end
end Patterns.Array
