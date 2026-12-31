import PatternAntichains.Sites

/-! A finite avoidance probability with some sites forced open. The forbidden
sets may overlap arbitrarily. Local factorization will be used after both
single and paired line tests, even with extra prohibitions on distant moves. -/
namespace Patterns.Sites
open Finset Agreement
open scoped Classical
noncomputable section

variable {I : Type*} [DecidableEq I]

def sieve (s : Finset I) (p : ℝ) (F : Finset I) (B : Finset (Finset I)) :=
  ∑ t ∈ s.powerset with F ⊆ t ∧ ∀ b ∈ B, ¬b ⊆ t, mass s (fun _ => p) t

variable {s F R : Finset I} {B H : Finset (Finset I)} {p : ℝ}

theorem sieve_empty (p : ℝ) (hF : F ⊆ s) : sieve s p F ∅ = p^F.card := by
  simpa [sieve] using force_const p hF

theorem sieve_insert (s : Finset I) (p : ℝ) (F : Finset I) (B : Finset (Finset I))
    (b : Finset I) : sieve s p F (insert b B) =
    sieve s p F B - sieve s p (F ∪ b) B := by
  simp only [sieve,sum_filter,← sum_sub_distrib]
  apply sum_congr rfl
  intro t _
  by_cases f : F ⊆ t <;> by_cases u : b ⊆ t <;>
    by_cases v : ∀ a ∈ B, ¬a ⊆ t <;> simp [f,u,v,union_subset_iff]

theorem sieve_nonneg (hp : 0 ≤ p) (hp' : p ≤ 1) (s F : Finset I) (B : Finset (Finset I)) :
    0 ≤ sieve s p F B :=
  sum_nonneg fun _ ht => mass_nonneg (fun _ _ => ⟨hp,hp'⟩) (mem_filter.mp ht).1

theorem sieve_mono (hp : 0 ≤ p) (hp' : p ≤ 1) (s F : Finset I) (h : B ⊆ H) :
    sieve s p F H ≤ sieve s p F B := by
  apply sum_le_sum_of_subset_of_nonneg
  · intro t ht
    obtain ⟨m,f,u⟩ := mem_filter.mp ht
    exact mem_filter.mpr ⟨m,f,fun b hb => u b (h hb)⟩
  · exact fun _ ht _ => mass_nonneg (fun _ _ => ⟨hp,hp'⟩) (mem_filter.mp ht).1

/-- Forcing sites independent of every prohibition. -/
theorem sieve_free (p : ℝ) (hF : F ⊆ s) (hR : R ⊆ s) (off : Disjoint F R)
    (sub : ∀ b ∈ B, b ⊆ s) (free : ∀ b ∈ B, Disjoint b R) :
    sieve s p (F ∪ R) B = sieve s p F B * p^R.card := by
  induction B using Finset.induction_on generalizing F with
  | empty =>
    rw [sieve_empty p (union_subset hF hR),sieve_empty p hF,card_union_of_disjoint off,pow_add]
  | @insert b B _ ih =>
    have bs := sub b (mem_insert_self _ _)
    have bf := free b (mem_insert_self _ _)
    have ss := fun a (ha : a ∈ B) => sub a (mem_insert_of_mem ha)
    have ff := fun a (ha : a ∈ B) => free a (mem_insert_of_mem ha)
    rw [sieve_insert,sieve_insert,union_right_comm,ih hF off ss ff,
      ih (union_subset hF bs) (disjoint_union_left.mpr ⟨off,bf⟩) ss ff,sub_mul]

/-- Dropping the freshly opened coordinates from each forbidden set can
only make avoidance harder. This gives a joint upper bound even when
two changes use the same line or bridge. -/
theorem sieve_force_le (hp : 0 ≤ p) (hp' : p ≤ 1) (hF : F ⊆ s) (hR : R ⊆ s)
    (off : Disjoint F R) (sub : ∀ b ∈ B, b ⊆ s) :
    sieve s p (F ∪ R) B ≤ sieve s p F B * p^R.card := by
  let T := B.image fun b => b \ R
  have ss : ∀ a ∈ T, a ⊆ s := by
    intro a ha
    obtain ⟨b,hb,rfl⟩ := mem_image.mp ha
    exact sdiff_subset.trans (sub b hb)
  have ff : ∀ a ∈ T, Disjoint a R := by
    intro a ha
    obtain ⟨b,_,rfl⟩ := mem_image.mp ha
    exact sdiff_disjoint
  have eq : sieve s p (F ∪ R) B = sieve s p (F ∪ R) T := by
    apply sum_congr _ (fun _ _ => rfl)
    ext t
    simp only [mem_filter,T,forall_mem_image]
    refine and_congr_right fun _ => and_congr_right fun ht => ?_
    refine forall_congr' fun b => forall_congr' fun _ => not_congr ⟨?_,?_⟩
    · exact fun h => sdiff_subset.trans h
    · intro h i hi
      by_cases m : i ∈ R
      · exact (union_subset_iff.mp ht).2 m
      · exact h (mem_sdiff.mpr ⟨hi,m⟩)
  rw [eq,sieve_free p hF hR off ss ff]
  apply mul_le_mul_of_nonneg_right _ (pow_nonneg hp _)
  apply sum_le_sum_of_subset_of_nonneg
  · intro t ht
    obtain ⟨m,f,u⟩ := mem_filter.mp ht
    exact mem_filter.mpr ⟨m,f,fun b hb k =>
      u _ (mem_image_of_mem _ hb) (sdiff_subset.trans k)⟩
  · exact fun _ ht _ => mass_nonneg (fun _ _ => ⟨hp,hp'⟩) (mem_filter.mp ht).1

/-- Two groups of tests with disjoint supports. No independence within
either group is needed. -/
theorem sieve_split (p : ℝ) (hF : F ⊆ s) (hR : R ⊆ s) (off : Disjoint F R)
    (sub : ∀ b ∈ B, b ⊆ s) (free : ∀ b ∈ B, Disjoint b R)
    (small : ∀ a ∈ H, a ⊆ s) (fresh : ∀ a ∈ H, Disjoint F a)
    (sep : ∀ b ∈ B, ∀ a ∈ H, Disjoint b a) :
    sieve s p (F ∪ R) (B ∪ H) = sieve s p F B * sieve s p R H := by
  induction H using Finset.induction_on generalizing R with
  | empty => rw [union_empty,sieve_empty p hR,sieve_free p hF hR off sub free]
  | @insert a H _ ih =>
    have m := mem_insert_self a H
    have sm := fun b (hb : b ∈ H) => small b (mem_insert_of_mem hb)
    have fr := fun b (hb : b ∈ H) => fresh b (mem_insert_of_mem hb)
    have ss := fun b (hb : b ∈ B) c (hc : c ∈ H) => sep b hb c (mem_insert_of_mem hc)
    rw [union_insert,sieve_insert,sieve_insert,union_assoc,
      ih hR off free sm fr ss,
      ih (union_subset hR (small _ m)) (disjoint_union_right.mpr ⟨off,fresh _ m⟩)
        (fun b hb => disjoint_union_right.mpr ⟨free b hb,sep b hb a m⟩) sm fr ss,mul_sub]

/-- Transfer a local hit rate into a larger experiment. This includes
simultaneously excluding an arbitrary family of non-neighbor moves. -/
theorem sieve_isolate {U : Finset I} {r : ℝ}
    (hF : F ⊆ s) (hR : R ⊆ U) (hs : U ⊆ s) (off : Disjoint F U)
    (sub : ∀ b ∈ B, b ⊆ s) (hl : H ⊆ B) (small : ∀ a ∈ H, a ⊆ U)
    (away : ∀ b ∈ B, b ∉ H → Disjoint b U)
    (rate : sieve s p R H = sieve s p ∅ H * r) :
    sieve s p (F ∪ R) B = sieve s p F B * r := by
  have split (W : Finset I) (hw : W ⊆ U) :
      sieve s p (F ∪ W) B = sieve s p F (B \ H) * sieve s p W H := by
    conv_lhs => rw [← sdiff_union_of_subset hl]
    exact sieve_split p hF (hw.trans hs) (off.mono_right hw)
      (fun b hb => sub b (mem_sdiff.mp hb).1)
      (fun b hb => (away b (mem_sdiff.mp hb).1 (mem_sdiff.mp hb).2).mono_right hw)
      (fun a ha => sub a (hl ha)) (fun a ha => off.mono_right (small a ha))
      (fun b hb a ha => (away b (mem_sdiff.mp hb).1 (mem_sdiff.mp hb).2).mono_right (small a ha))
  have z := split ∅ (empty_subset _)
  rw [union_empty] at z
  rw [split R hR,z,rate,mul_assoc]

end
end Patterns.Sites
