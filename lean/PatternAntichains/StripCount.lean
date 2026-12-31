import PatternAntichains.StripTest

namespace Patterns.Array
open Finset Marked Encoding
open scoped Classical
noncomputable section

variable {m n l : ℕ} (B : Blueprint m n l)

/-- Count exceptions among independent fair choices on a larger ambient
set. This form is stable under embeddings, including reserve embeddings. -/
def pull {d N : ℕ} (f : Fin d → Fin N) (U : Finset (Fin N)) :=
  univ.filter fun i => f i ∈ U

def misses {N : ℕ} (P : Finset (Fin N) → Prop) := univ.filter fun U => ¬P U
def Risk {N : ℕ} (q k : ℕ) (P : Finset (Fin N) → Prop) :=
  2^q * (misses P).card ≤ k * 2^N

variable {N q k j : ℕ} {P Q : Finset (Fin N) → Prop}

theorem Risk.mono (h : Risk q k P) (g : ∀ U, P U → Q U) : Risk q k Q := by
  have s : misses Q ⊆ misses P := by
    intro U hu
    exact mem_filter.mpr ⟨mem_univ _,mt (g U) (mem_filter.mp hu).2⟩
  exact (Nat.mul_le_mul_left _ (card_le_card s)).trans h

theorem Risk.and (h : Risk q k P) (g : Risk q j Q) :
    Risk q (k+j) (fun U => P U ∧ Q U) := by
  have s : misses (fun U => P U ∧ Q U) ⊆ misses P ∪ misses Q := by
    simp only [subset_iff,misses,mem_filter,mem_univ,true_and,mem_union]
    tauto
  apply (Nat.mul_le_mul_left _ ((card_le_card s).trans (card_union_le _ _))).trans
  rw [mul_add,add_mul]
  exact Nat.add_le_add h g

theorem Risk.all {I : Type} (s : Finset I) (p : I → Finset (Fin N) → Prop)
    (h : ∀ i ∈ s, Risk q k (p i)) : Risk q (s.card*k) (fun U => ∀ i ∈ s, p i U) := by
  have sub : misses (fun U => ∀ i ∈ s, p i U) ⊆ s.biUnion (fun i => misses (p i)) := by
    intro U hu
    simp only [misses,mem_filter,mem_univ,true_and] at hu
    push_neg at hu
    obtain ⟨i,a,b⟩ := hu
    exact mem_biUnion.mpr ⟨i,a,mem_filter.mpr ⟨mem_univ _,b⟩⟩
  apply (Nat.mul_le_mul_left _ ((card_le_card sub).trans card_biUnion_le)).trans
  rw [Finset.mul_sum]
  simpa [mul_assoc] using sum_le_sum (s := s) (f := fun i => 2^q*(misses (p i)).card)
    (g := fun _ => k*2^N) h

theorem Risk.hit (s : Finset (Fin N)) (h : q ≤ s.card) :
    Risk q 1 (fun U => ∃ i ∈ s, i ∈ U) := by
  have eq : misses (fun U => ∃ i ∈ s, i ∈ U) = (univ \ s).powerset := by
    ext U
    simp only [misses,mem_filter,mem_univ,true_and,mem_powerset,subset_iff,mem_sdiff]
    exact ⟨fun f i hi h => f ⟨i,h,hi⟩,fun f ⟨i,a,b⟩ => f b a⟩
  have t := card_le_univ s
  rw [Fintype.card_fin] at t
  rw [Risk,eq,card_powerset,card_sdiff_of_subset (subset_univ _),card_univ,
    Fintype.card_fin,← pow_add,one_mul]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem slide_inj (o z) : Function.Injective (slide o z) := by
  cases o <;> intro i j e <;> simp [slide] at e <;> exact e

theorem strip_risk {M : Finset Cell} (f : Fin (top M).len → Fin N)
    (hf : Function.Injective f) {w} (qw : q ≤ w) (o z) :
    Risk q 1 (fun U => (∀ i < w, slide o z i ∈ M) →
      ∃ p ∈ pull f U, ∃ i < w, cell M p = slide o z i) := by
  by_cases h : ∀ i < w, slide o z i ∈ M
  · have m (i : Fin w) := (cell_range M _).mpr (h i.val i.isLt)
    choose p hp using m
    have inj : Function.Injective p := by
      intro i j e
      exact Fin.ext (slide_inj o z ((hp i).symm.trans ((congrArg _ e).trans (hp j))))
    let s := univ.image (f ∘ p)
    have a : s.card = w := by
      rw [card_image_of_injective _ (hf.comp inj),card_univ,Fintype.card_fin]
    apply (Risk.hit s (qw.trans_eq a.symm)).mono
    rintro U ⟨t,ht,g⟩ _
    obtain ⟨i,_,rfl⟩ := mem_image.mp ht
    exact ⟨p i,mem_filter.mpr ⟨mem_univ _,g⟩,i.val,i.isLt,hp i⟩
  simp [Risk,misses,h]

theorem strips_risk {M : Finset Cell} (f : Fin (top M).len → Fin N)
    (hf : Function.Injective f) {w} (qw : q ≤ w) (hw : 0 < w) :
    Risk q (2*M.card) (fun U => Strips w M (pull f U)) := by
  have r (o : Bool) := Risk.all M (fun z U => (∀ i < w, slide o z i ∈ M) →
    ∃ p ∈ pull f U, ∃ i < w, cell M p = slide o z i) (fun z _ => strip_risk f hf qw o z)
  rw [two_mul]
  have g := (r true).and (r false)
  rw [mul_one] at g
  apply g.mono
  intro U h o z k
  have hz : z ∈ M := by simpa [slide] using k 0 hw
  cases o
  · exact h.2 z hz k
  exact h.1 z hz k

end
end Patterns.Array
