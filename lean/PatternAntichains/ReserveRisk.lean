import PatternAntichains.StripCount

namespace Patterns.Array
open Finset Marked Encoding
open scoped Classical
noncomputable section

variable {m n l : ℕ} (B : Blueprint m n l)

open Skew Reserve

theorem reserve_strips {D} {M : Finset Cell} {S : Positions (top M)} (big : 20 ≤ D)
    (outer : border D ⊆ M) (inner : M ⊆ square D) (H : Strips (D/20) M S) :
    Good D M S := by
  have start (i : ℕ) (_a : 0 ≤ i) (b : i < 0+D/20) : i ∈ rim D :=
    mem_union_left _ (mem_range.mpr (by omega))
  have finish (i : ℕ) (a : D-D/20 ≤ i) (b : i < D-D/20+D/20) : i ∈ rim D :=
    mem_union_right _ (mem_Ico.mpr (by omega))
  refine ⟨big,inner,?_,?_⟩
  · intro r hr
    have h {c} (k : c ∈ rim D) : (r,c) ∈ M := outer (mem_union_left (rim D ×ˢ range D)
      (mem_product.mpr ⟨mem_range.mpr hr,k⟩))
    obtain ⟨p,u,e,_,a⟩ := H.across r 0 le_rfl fun c l f => h (start c l f)
    obtain ⟨s,v,g,b,_⟩ := H.across r (D-D/20) le_rfl fun c l f => h (finish c l f)
    exact ⟨⟨p,u,e,by omega⟩,s,v,g,b⟩
  intro c hc
  have h {r} (k : r ∈ rim D) : (r,c) ∈ M := outer (mem_union_right (range D ×ˢ rim D)
    (mem_product.mpr ⟨k,mem_range.mpr hc⟩))
  obtain ⟨p,u,e,_,a⟩ := H.down c 0 le_rfl fun r l f => h (start r l f)
  obtain ⟨s,v,g,b,_⟩ := H.down c (D-D/20) le_rfl fun r l f => h (finish r l f)
  exact ⟨⟨p,u,e,by omega⟩,s,v,g,b⟩

theorem pull_join {π τ : Pattern} {N} (f : Fin (skew π τ).len → Fin N)
    (U : Finset (Fin N)) :
    pull f U = join π τ (pull (f ∘ front π τ) U) (pull (f ∘ back π τ) U) := by
  ext i
  simp only [pull,join,mem_union,mem_image,mem_filter,mem_univ,true_and,Function.comp_apply]
  constructor
  · intro h
    rcases Skew.split π τ i with ⟨a,rfl⟩|⟨b,rfl⟩
    · exact .inl ⟨a,h,rfl⟩
    exact .inr ⟨b,h,rfl⟩
  rintro (⟨a,h,rfl⟩|⟨b,h,rfl⟩) <;> exact h

def Clean {D : ℕ} {M : Finset Cell} {π} (p : Padding D (top M) π)
    (w : ℕ) (U : Positions π) :=
  ∃ S, p.Picks S U ∧ Strips w M S

theorem clean_risk {D N q w} {M : Finset Cell} {π} (p : Padding D (top M) π)
    (f : Fin π.len → Fin N) (hf : Function.Injective f)
    (big : 20 ≤ D) (hw : 0 < w) (a : q ≤ w) (b : q ≤ D/20) :
    Risk q (2*π.len) (fun U => Clean p w (pull f U)) := by
  induction p with
  | base =>
    exact (strips_risk f hf a hw).mono (fun _ g => ⟨_,rfl,g⟩)
  | @add τ p A lo hi _ ih =>
    have h := ih (f ∘ front τ (top A)) (hf.comp (front_matches τ (top A)).1.injective)
    have j := strips_risk (f ∘ back τ (top A)) (hf.comp (back_matches τ (top A)).1.injective)
      b (show 0 < D/20 by omega)
    change Risk q (2*(τ.len+A.card)) _
    rw [mul_add]
    apply (h.and j).mono
    rintro U ⟨⟨S,k,d⟩,r⟩
    exact ⟨S,⟨_,_,k,reserve_strips big lo hi r,pull_join f U⟩,d⟩

theorem bad_choices {D w} {M : Finset Cell} {π} (p : Padding D (top M) π)
    (big : 20 ≤ D) (hw : 0 < w) :
    2^min w (D/20) * (misses (Clean p w)).card ≤ 2*π.len*2^π.len := by
  have h := clean_risk p id Function.injective_id big hw (min_le_left w (D/20)) (min_le_right _ _)
  have e (U : Positions π) : pull id U = U := by ext; simp [pull]
  simpa only [e,Risk] using h

end
end Patterns.Array
