import PatternAntichains.ReserveLength

/-! Every main selection has an extension through each reserve sequence.
Its bits are read at the embedded positions of the original top. -/
namespace Patterns.Reserve
open Finset Marked Skew
noncomputable section

variable {D : ℕ} {M : Finset Cell} {π τ : Pattern}

theorem full_good (hd : 20 ≤ D) (lo : border D ⊆ M) (hi : M ⊆ square D) :
    Good D M univ := by
  have rim0 : 0 ∈ rim D := mem_union_left _ (mem_range.mpr (by omega))
  have rim1 : D-1 ∈ rim D := mem_union_right _ (mem_Ico.mpr (by omega))
  have mark {r c} (h : (r,c) ∈ border D) : ∃ i, row M i = r ∧ col M i = c := by
    obtain ⟨i,e⟩ := (cell_range M _).mpr (lo h)
    exact ⟨i,congrArg Prod.fst e,congrArg Prod.snd e⟩
  refine ⟨hd,hi,?_,?_⟩
  · intro r hr
    have r' := mem_range.mpr hr
    obtain ⟨i,a,b⟩ := mark (mem_union_left _ (mem_product.mpr ⟨r',rim0⟩))
    obtain ⟨j,c,d⟩ := mark (mem_union_left _ (mem_product.mpr ⟨r',rim1⟩))
    exact ⟨⟨i,mem_univ _,a,by omega⟩,j,mem_univ _,c,by omega⟩
  intro c hc
  have c' := mem_range.mpr hc
  obtain ⟨i,a,b⟩ := mark (mem_union_right _ (mem_product.mpr ⟨rim0,c'⟩))
  obtain ⟨j,d,e⟩ := mark (mem_union_right _ (mem_product.mpr ⟨rim1,c'⟩))
  exact ⟨⟨i,mem_univ _,b,by omega⟩,j,mem_univ _,e,by omega⟩

theorem Padding.extend (p : Padding D π τ) (hd : 20 ≤ D) (S : Positions π) :
    ∃ U, p.Picks S U := by
  induction p with
  | base => exact ⟨S,rfl⟩
  | add p M lo hi _ ih =>
    obtain ⟨U,h⟩ := ih
    exact ⟨_,U,univ,h,full_good hd lo hi,rfl⟩

def Padding.embed : {τ : Pattern} → Padding D π τ → Fin π.len → Fin τ.len
  | _, .base => id
  | _, .add (π := σ) p M _ _ _ => front σ (top M) ∘ p.embed

theorem Padding.matches (p : Padding D π τ) : Matches τ π p.embed := by
  induction p with
  | base => exact ⟨strictMono_id,fun _ _ => Iff.rfl⟩
  | add p M _ _ _ ih => exact (front_matches _ (top M)).comp ih

theorem Padding.selected (p : Padding D π τ) {S : Positions π} {U : Positions τ}
    (h : p.Picks S U) (i : Fin π.len) : p.embed i ∈ U ↔ i ∈ S := by
  induction p with
  | base =>
    rw [Padding.Picks] at h
    rw [h]
    exact Iff.rfl
  | @add σ p M _ _ _ ih =>
    rw [Padding.Picks] at h
    obtain ⟨X,Y,hx,_,rfl⟩ := h
    rw [← ih hx]
    change front σ (top M) (p.embed i) ∈ join σ (top M) X Y ↔ _
    have eq : front σ (top M) (p.embed i) ∈ join σ (top M) X Y \ suffix σ (top M) ↔
        front σ (top M) (p.embed i) ∈ join σ (top M) X Y := by
      rw [mem_sdiff,and_iff_left (front_out σ (top M) (p.embed i))]
    rw [← eq,join_front]
    simp [(front_matches σ (top M)).1.injective.eq_iff]

end
end Patterns.Reserve
