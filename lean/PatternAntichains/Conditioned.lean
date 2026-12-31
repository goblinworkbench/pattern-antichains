import PatternAntichains.CoinFiber
import PatternAntichains.TunedGraph

namespace Patterns.Array
open Finset Marked Encoding
open scoped Classical
noncomputable section

variable {m n l : ℕ} (B : Blueprint m n l)

variable {X Y : Type} [DecidableEq Y]

theorem total_by (s : Finset X) (t : Finset Y) (f : X → Y) (h : ∀ x ∈ s, f x ∈ t) :
    (s.card : ℝ) = ∑ y ∈ t, ((s.filter fun x => f x = y).card : ℝ) := by
  simpa using (sum_fiberwise_of_maps_to h (fun _ => (1:ℝ))).symm

theorem event_by (s : Finset X) (t : Finset Y) (f : X → Y) (p : Y → Prop)
    (h : ∀ x ∈ s, f x ∈ t) :
    ((s.filter (fun x => p (f x))).card : ℝ) =
      ∑ y ∈ t with p y, ((s.filter fun x => f x = y).card : ℝ) := by
  rw [total_by _ (t.filter p) f
    (fun x hx => mem_filter.mpr ⟨h _ (mem_filter.mp hx).1,(mem_filter.mp hx).2⟩)]
  apply sum_congr rfl
  intro y hy
  have eq : ((s.filter fun x => p (f x)).filter fun x => f x = y) =
      s.filter fun x => f x = y := by
    ext x
    simp only [mem_filter]
    exact ⟨fun k => ⟨k.1.1,k.2⟩,fun k => ⟨⟨k.1,k.2.symm ▸ (mem_filter.mp hy).2⟩,k.2⟩⟩
  rw [eq]

theorem joined_image {I J : Type} [Fintype I] [Fintype J] {N}
    (a : I → Fin N) (b : J → Fin N) (e : J → Y) (inj : Function.Injective e)
    (A : Finset I) (T : Finset Y) (h : T ⊆ univ.image e)
    (j : Function.Injective (Sum.elim a b)) :
    (((fiber a A).filter fun U => (seen b U).image e = T).card : ℝ) =
      (fiber a A).card * (1/2:ℝ)^Fintype.card J := by
  let s := univ.filter fun w => e w ∈ T
  have g : s.image e = T := by
    ext z
    simp only [s,mem_image,mem_filter,mem_univ,true_and]
    constructor
    · rintro ⟨w,u,rfl⟩
      exact u
    intro m
    obtain ⟨w,_,rfl⟩ := mem_image.mp (h m)
    exact ⟨w,m,rfl⟩
  rw [← g]
  simp only [(image_injective inj).eq_iff]
  exact joint_size a A b s j

open Trial Matching Moment Sites

variable {C V : Type} [Fintype C] [Fintype V] [DecidableEq C] [DecidableEq V] {D : ℕ}
variable (W : Circuit C V D l) (g : Graph C V)
local notation "I" => C × V
local notation "d" => Fintype.card (C × V)

variable {π : Pattern} (p : Reserve.Padding D (top (W.grid g).M) π)

def Circuit.cylinder (A : Word l) := fiber ((W.grid g).keys p) A

theorem Circuit.key_inj : Function.Injective ((W.grid g).keys p) :=
  p.matches.1.injective.comp (W.grid g).distinct

theorem Circuit.cylinder_size (A : Word l) : (W.cylinder g p A).card = 2^(π.len-l) := by
  rw [cylinder,fiber_size _ _ (W.key_inj g p),Fintype.card_fin]

theorem Circuit.conditional (A : Word l) {T} (h : T ⊆ space (edgeSet g) D) :
    (((W.cylinder g p A).filter fun U => W.opened g p U = T).card : ℝ) =
      (W.cylinder g p A).card * (1/2:ℝ)^Trial.volume C V D := by
  have size : Fintype.card (W.grid g).Input = Trial.volume C V D := by
    rw [← uniform_sites g,← W.wire_range,card_image_of_injective _ (W.wire_inj g),card_univ]
  rw [← size]
  rw [← W.wire_range] at h
  exact joined_image ((W.grid g).keys p) ((W.grid g).inputs p) (W.wire g)
    (W.wire_inj g) A T h ((W.grid g).index_inj p)

theorem Circuit.conditioned (A : Word l) (t γ : ℝ) :
    (((W.cylinder g p A).filter fun U => (W.trial A).mistake g t γ (W.opened g p U)).card : ℝ) =
      (W.cylinder g p A).card * (W.trial A).tails g t γ := by
  rw [event_by _ (space (edgeSet g) D).powerset (W.opened g p)
    ((W.trial A).mistake g t γ) (fun U _ => mem_powerset.mpr (W.opened_sub g p U)),
    Model.tail_count,mul_left_comm,← nsmul_eq_mul,← sum_const]
  apply sum_congr rfl
  intro T h
  exact W.conditional g p A (mem_powerset.mp (mem_filter.mp h).1)

theorem Circuit.open_count (U : Positions π) :
    (W.opened g p U).card = (seen ((W.grid g).inputs p) U).card :=
  card_image_of_injective _ (W.wire_inj g)

end
end Patterns.Array
