import PatternAntichains.ReserveRisk

namespace Patterns.Array
open Finset Marked Encoding
open scoped Classical
noncomputable section

variable {m n l : ℕ} (B : Blueprint m n l)

variable {I : Type} [Fintype I] {N : ℕ} (f : I → Fin N) (A : Finset I)

def seen (U : Finset (Fin N)) := univ.filter fun i => f i ∈ U
def fiber := univ.filter fun U => seen f U = A
def spare (f : I → Fin N) := univ \ univ.image f
def attachFree (S : Finset (Fin N)) := A.image f ∪ S
def slice (k : ℕ) := (fiber f A).filter fun U => U.card = k

theorem seen_mem (i) (U) : i ∈ seen f U ↔ f i ∈ U := by simp [seen]
theorem mem_fiber (U) : U ∈ fiber f A ↔ seen f U = A := by simp [fiber]
theorem mem_slice (U k) : U ∈ slice f A k ↔ seen f U = A ∧ U.card = k := by
  simp [slice,mem_fiber]

theorem spare_card (j : Function.Injective f) : (spare f).card = N-Fintype.card I := by
  rw [spare,card_sdiff_of_subset (subset_univ _),card_image_of_injective _ j,
    card_univ,card_univ,Fintype.card_fin]

theorem attach_inj : Set.InjOn (attachFree f A) ↑(spare f).powerset := by
  have back (S) (h : S ⊆ spare f) : attachFree f A S \ univ.image f = S := by
    ext i
    simp only [attachFree,mem_sdiff,mem_union]
    have sub : A.image f ⊆ univ.image f := image_mono f (subset_univ _)
    exact ⟨fun u => u.1.resolve_left (mt (@sub i) u.2),
      fun hi => ⟨.inr hi,(mem_sdiff.mp (h hi)).2⟩⟩
  intro S h T k e
  rw [← back S (mem_powerset.mp h),← back T (mem_powerset.mp k),e]

theorem attach_card (j : Function.Injective f) {S} (h : S ⊆ spare f) :
    (attachFree f A S).card = A.card + S.card := by
  have d : Disjoint (A.image f) S := disjoint_left.mpr fun _ a b =>
    (mem_sdiff.mp (h b)).2 (image_mono f (subset_univ A) a)
  rw [attachFree,card_union_of_disjoint d,card_image_of_injective _ j]

theorem fiber_decomp (j : Function.Injective f) :
    fiber f A = (spare f).powerset.image (attachFree f A) := by
  ext U
  rw [mem_fiber,mem_image]
  constructor
  · intro e
    refine ⟨U \ univ.image f,mem_powerset.mpr (sdiff_subset_sdiff (subset_univ U) Subset.rfl),?_⟩
    rw [← e]
    ext x
    simp only [attachFree,mem_union,mem_sdiff,mem_image,seen_mem,mem_univ,true_and]
    constructor
    · rintro (⟨i,h,rfl⟩|⟨h,_⟩) <;> exact h
    intro h
    by_cases p : ∃ i, f i = x
    · obtain ⟨i,rfl⟩ := p
      exact .inl ⟨i,h,rfl⟩
    exact .inr ⟨h,p⟩
  rintro ⟨S,h,rfl⟩
  ext i
  have out : f i ∉ S := fun m => (mem_sdiff.mp (mem_powerset.mp h m)).2
    (mem_image_of_mem f (mem_univ i))
  simp [seen_mem,attachFree,out,mem_image,j.eq_iff]

theorem fiber_size (j : Function.Injective f) :
    (fiber f A).card = 2^(N-Fintype.card I) := by
  rw [fiber_decomp f A j,card_image_of_injOn (attach_inj f A),card_powerset,spare_card f j]

theorem slice_decomp (j : Function.Injective f) {k} (hk : A.card ≤ k) :
    slice f A k = ((spare f).powersetCard (k-A.card)).image (attachFree f A) := by
  ext U
  rw [slice,mem_filter,fiber_decomp f A j,mem_image,mem_image]
  constructor
  · rintro ⟨⟨S,h,rfl⟩,e⟩
    rw [attach_card f A j (mem_powerset.mp h)] at e
    exact ⟨S,mem_powersetCard.mpr ⟨mem_powerset.mp h,by omega⟩,rfl⟩
  rintro ⟨S,h,rfl⟩
  obtain ⟨a,b⟩ := mem_powersetCard.mp h
  exact ⟨⟨S,mem_powerset.mpr a,rfl⟩,by rw [attach_card f A j a]; omega⟩

theorem slice_size (j : Function.Injective f) {k} (hk : A.card ≤ k) :
    (slice f A k).card = (N-Fintype.card I).choose (k-A.card) := by
  rw [slice_decomp f A j hk,card_image_of_injOn,card_powersetCard,spare_card f j]
  exact (attach_inj f A).mono (fun _ h => mem_powerset.mpr (mem_powersetCard.mp h).1)

variable {J : Type} [Fintype J] (g : J → Fin N)

def record (T : Finset J) : Finset (I ⊕ J) :=
  A.image Sum.inl ∪ T.image Sum.inr

theorem joint_fiber (T : Finset J) :
    ((fiber f A).filter fun U => seen g U = T) = fiber (Sum.elim f g) (record A T) := by
  ext U
  simp only [mem_filter,mem_fiber]
  constructor
  · rintro ⟨rfl,rfl⟩
    ext (i|j) <;> simp [seen_mem,record,mem_image]
  intro h
  constructor
  · ext i
    have := Finset.ext_iff.mp h (.inl i)
    simpa [seen_mem,record,mem_image] using this
  ext j
  have := Finset.ext_iff.mp h (.inr j)
  simpa [seen_mem,record,mem_image] using this

theorem joint_size (T : Finset J) (j : Function.Injective (Sum.elim f g)) :
    (((fiber f A).filter fun U => seen g U = T).card : ℝ) =
      (fiber f A).card * (1/2:ℝ)^(Fintype.card J) := by
  have i : Function.Injective f := fun x y h =>
    Sum.inl.inj (show (Sum.inl x : I ⊕ J) = .inl y from j h)
  have c := Fintype.card_le_of_injective _ j
  rw [Fintype.card_sum,Fintype.card_fin] at c
  rw [joint_fiber,fiber_size _ _ j,fiber_size _ _ i,Fintype.card_sum]
  push_cast
  rw [one_div,inv_pow,← div_eq_mul_inv,eq_div_iff (by positivity),← pow_add,
    show N-(Fintype.card I+Fintype.card J)+Fintype.card J = N-Fintype.card I by omega]

end
end Patterns.Array
