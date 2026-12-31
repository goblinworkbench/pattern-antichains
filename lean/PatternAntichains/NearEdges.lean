import PatternAntichains.CanonicalSupport
import PatternAntichains.CenterBounds

/-! A joint canonical pair forces at least two internal edges for every
three differing vertices, without enumerating component types. -/
namespace Patterns.Trial
open Finset Matching Moment
open scoped Classical
noncomputable section

variable {I J : Type} [DecidableEq I]

def charge (E : Finset J) (f : J → I) (e : J) : ℕ :=
  if 2 ≤ (E.filter fun r => f r = f e).card then 1 else 2

theorem charge_total {E : Finset J} {S : Finset I} (f : J → I)
    (inside : ∀ e ∈ E, f e ∈ S) (hit : ∀ i ∈ S, ∃ e ∈ E, f e = i) :
    2*S.card ≤ ∑ e ∈ E, charge E f e := by
  rw [← sum_fiberwise_of_maps_to inside, mul_comm,← smul_eq_mul,← sum_const]
  apply sum_le_sum
  intro i hi
  obtain ⟨e,he,hf⟩ := hit i hi
  have h := card_pos.mpr (show (E.filter fun r => f r = i).Nonempty from
    ⟨e,mem_filter.mpr ⟨he,hf⟩⟩)
  rw [sum_congr rfl (show ∀ e ∈ E.filter (fun r => f r = i), charge E f e =
    if 2 ≤ (E.filter fun r => f r = i).card then 1 else 2 from
      fun e m => by rw [charge,(mem_filter.mp m).2]),sum_const,smul_eq_mul]
  split <;> omega

theorem charge_one [DecidableEq J] {E : Finset J} (f : J → I) {e r : J}
    (he : e ∈ E) (hr : r ∈ E) (hne : e ≠ r) (eq : f e = f r) :
    charge E f e = 1 := by
  apply if_pos
  have h : {e,r} ⊆ E.filter (fun t => f t = f e) := insert_subset_iff.mpr
    ⟨mem_filter.mpr ⟨he,rfl⟩,singleton_subset_iff.mpr (mem_filter.mpr ⟨hr,eq.symm⟩)⟩
  simpa only [card_pair hne] using card_le_card h

/-- A degree-one endpoint charges two and other endpoints charge one.
An edge cannot have two degree-one endpoints. -/
theorem dense_support (E : Finset (I × I)) (S T : Finset I)
    (inside : ∀ e ∈ E, e.1 ∈ S ∧ e.2 ∈ T)
    (left : ∀ i ∈ S, ∃ j, (i,j) ∈ E) (right : ∀ j ∈ T, ∃ i, (i,j) ∈ E)
    (extra : ∀ e ∈ E, ∃ r ∈ E, e ≠ r ∧ (e.1 = r.1 ∨ e.2 = r.2)) :
    2*(S.card+T.card) ≤ 3*E.card := by
  have L := charge_total (E := E) (S := S) Prod.fst (fun e he => (inside e he).1)
    (fun i hi => by obtain ⟨j,h⟩ := left i hi; exact ⟨(i,j),h,rfl⟩)
  have R := charge_total (E := E) (S := T) Prod.snd (fun e he => (inside e he).2)
    (fun j hj => by obtain ⟨i,h⟩ := right j hj; exact ⟨(i,j),h,rfl⟩)
  rw [mul_add]
  refine (Nat.add_le_add L R).trans ?_
  rw [← sum_add_distrib,mul_comm 3,← smul_eq_mul,← sum_const]
  apply sum_le_sum
  intro e he
  obtain ⟨r,hr,hne,h|h⟩ := extra e he
  · rw [charge_one Prod.fst he hr hne h,charge]
    split <;> decide
  · rw [charge_one Prod.snd he hr hne h,charge]
    split <;> decide

variable [Fintype I] {D : ℕ}

abbrev Parts (I : Type) := Finset I × Finset I
def diff (x u : Draw I D) : Parts I :=
  (univ.filter fun i => x.1 i ≠ u.1 i, univ.filter fun j => x.2 j ≠ u.2 j)
def distance (U : Parts I) := U.1.card + U.2.card
def block (E : Finset (I × I)) (U : Parts I) :=
  E.filter fun e => e.1 ∈ U.1 ∧ e.2 ∈ U.2

variable {C V : Type} [Fintype C] [Fintype V] [DecidableEq C] [DecidableEq V]
variable (g : Graph C V)

theorem card_block (U : Parts (C × V)) :
    (block (edgeSet g) U).card = edges U.1 U.2 g := by
  rw [block,card_filter,edgeSet,sum_image (edgeAt_injective g).injOn,Fintype.sum_prod_type,edges]
  apply sum_congr rfl
  intro ij _
  simp only [edgeAt,count,fiber,mem_filter,mem_univ,true_and,card_filter,sum_filter]
  apply sum_congr rfl
  intro a _
  split_ifs <;> simp_all

theorem Model.near_edges (A : Experiment C V D) {t} {x u : Draw (C × V) D}
    (hx : canon A.tables (edgeSet g) t (assignment x))
    (hu : canon A.tables (edgeSet g) t (assignment u)) :
    2*distance (diff x u) ≤ 3*edges (diff x u).1 (diff x u).2 g := by
  have h := TableSystem.no_small_components hx hu
  simp only [assignment, Function.comp_apply, ne_eq, Fin.val_inj] at h
  obtain ⟨l,r,e⟩ := h
  rw [← card_block g]
  apply dense_support
  · exact fun _ m => (mem_filter.mp m).2
  · intro i hi
    obtain ⟨j,ed,hj⟩ := l i (mem_filter.mp hi).2
    exact ⟨j,mem_filter.mpr ⟨ed,hi,mem_filter.mpr ⟨mem_univ _,hj⟩⟩⟩
  · intro j hj
    obtain ⟨i,ed,hi⟩ := r j (mem_filter.mp hj).2
    exact ⟨i,mem_filter.mpr ⟨ed,mem_filter.mpr ⟨mem_univ _,hi⟩,hj⟩⟩
  rintro ⟨i,j⟩ m
  obtain ⟨ed,hi,hj⟩ := mem_filter.mp m
  rcases e i j ed (mem_filter.mp hi).2 (mem_filter.mp hj).2 with
    ⟨b,hb,ne,h⟩|⟨a,ha,ne,h⟩
  · exact ⟨(i,b),mem_filter.mpr ⟨hb,hi,mem_filter.mpr ⟨mem_univ _,h⟩⟩,
      fun eq => ne (congrArg Prod.snd eq.symm),Or.inl rfl⟩
  · exact ⟨(a,j),mem_filter.mpr ⟨ha,mem_filter.mpr ⟨mem_univ _,h⟩,hj⟩,
      fun eq => ne (congrArg Prod.fst eq.symm),Or.inr rfl⟩

end
end Patterns.Trial
