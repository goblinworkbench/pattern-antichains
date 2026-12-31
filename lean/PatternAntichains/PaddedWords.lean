import PatternAntichains.ReserveOccurrence
import PatternAntichains.GateWords

/-! The full selection can have skew cuts. Keep the first mark of its
anchor chain and the marks strictly above it in both orders. This retains
the entire chain, both gate triples and every selected bit. -/
namespace Patterns
open Finset Skew Reserve
noncomputable section

variable {π τ : Pattern} {D : ℕ} {S T : Positions π} {U V : Positions τ}

theorem Reserve.Padding.main_le (p : Padding D π τ) (h : p.Picks S U) :
    pattern π S ≤ pattern τ U := by
  induction p with
  | base =>
    rw [Padding.Picks] at h
    exact h.symm ▸ le_rfl
  | add p M _ _ _ ih =>
    rw [Padding.Picks] at h
    obtain ⟨A,B,ha,_,rfl⟩ := h
    apply (ih ha).trans
    rw [← restrict_matches (front_matches _ (Marked.top M)) A]
    exact pattern_mono subset_union_left

namespace AnchorData.Gate
variable {G : AnchorData π} {B : G.Bands} (K : Gate B)

theorem linked_subselection (cov : K.Covered S) (chain : increasing (height G) ≤ pattern π S)
    (bit : K.bit ∈ S) :
    ∃ R ⊆ S, increasing (height G) ≤ pattern π R ∧ Linked (pattern π R) univ ∧
      K.Covered R ∧ K.bit ∈ R := by
  obtain ⟨f,hf⟩ := chain
  let g : Fin (height G) → Fin π.len := S.orderEmbOfFin rfl ∘ f
  have hg : Matches π (increasing (height G)) g := (matches_pattern π S).comp hf
  have mem (i) : g i ∈ S := orderEmbOfFin_mem _ _ _
  have blocks (i) : B.pos (g i) = 2 * B.block (G.rowAt i) ∧
      B.val (g i) = 2 * B.block (G.rowAt i) := by
    obtain ⟨ha,e⟩ := G.anchor_rows B.rows hg i
    rw [← e]
    exact B.anchor _ ha
  obtain ⟨r,hr,hr'⟩ := B.occupied 1 le_rfl (by have := K.last; omega)
  have ran : r ∈ Set.range G.rowAt := by rw [rowAt,range_orderEmbOfFin]; exact hr
  obtain ⟨i,rfl⟩ := ran
  let z : Fin (height G) := ⟨0,Nat.zero_lt_of_lt i.isLt⟩
  have least (j) : z ≤ j := Nat.zero_le _
  have x : B.pos (g z) ≤ 2 := (B.posMono (hg.1.monotone (least i))).trans_eq
    ((blocks i).1.trans (by rw [hr']))
  have y : B.val (g z) ≤ 2 := by rwa [(blocks z).2,← (blocks z).1]
  let R := S.filter (fun j => j = g z ∨ g z < j ∧ π.perm (g z) < π.perm j)
  have sub : univ.image g ⊆ R := by
    intro j hj
    obtain ⟨k,_,rfl⟩ := mem_image.mp hj
    refine mem_filter.mpr ⟨mem k,?_⟩
    rcases (least k).eq_or_lt with e|e
    · exact .inl (congrArg g e.symm)
    exact .inr ⟨hg.1 e,(hg.2 _ _).mp e⟩
  have ch := pattern_mono sub
  rw [image_pattern hg] at ch
  have a : g z ∈ R := sub (mem_image_of_mem _ (mem_univ _))
  have link : Linked (pattern π R) univ := by
    obtain ⟨t,et⟩ : ∃ t, R.orderEmbOfFin rfl t = g z := by
      rw [← Set.mem_range,range_orderEmbOfFin]
      exact a
    apply linked_minimum (a := t)
    intro j ne
    have l := (mem_filter.mp (show R.orderEmbOfFin rfl j ∈ R from orderEmbOfFin_mem _ _ _)).2
    rw [← et] at l
    have h := l.resolve_left ((R.orderEmbOfFin rfl).injective.ne ne)
    exact ⟨(R.orderEmbOfFin rfl).lt_iff_lt.mp h.1,((matches_pattern π R).2 _ _).mpr h.2⟩
  have val {j} (h : 2*K.u+1 ≤ B.val j) : π.perm (g z) < π.perm j := by
    have u := K.sep
    have d : B.val (g z) < B.val j := by omega
    rcases lt_trichotomy (π.perm (g z)) (π.perm j) with l|l|l
    · exact l
    · exact (d.ne (congrArg B.val (π.perm.injective l))).elim
    exact (d.not_ge (B.valMono _ _ l)).elim
  have tie {j} (h : K.Tie j) : g z < j :=
    B.posMono.reflect_lt (by rw [h.1]; have := K.first; omega)
  have keep {j} (m : j ∈ S) (h : K.Tie j) : j ∈ R :=
    mem_filter.mpr ⟨m,.inr ⟨tie h,val h.2.ge⟩⟩
  obtain ⟨p,hp,tp,rp⟩ := cov.high
  refine ⟨R,filter_subset _ _,ch,link,⟨⟨p,keep hp tp,tp,rp⟩,?_,?_⟩,
    keep bit ⟨K.bitPos,K.bitVal⟩⟩
  · intro b hb
    obtain ⟨q,hq,tq,rq⟩ := cov.low b hb
    exact ⟨q,keep hq tq,tq,rq⟩
  intro b hb
  obtain ⟨q,hq,vq,rq⟩ := cov.chunk b hb
  have l := (tie tp).trans (B.rows.reflect_lt (show G.row p < G.row q by omega))
  exact ⟨q,mem_filter.mpr ⟨hq,.inr ⟨l,val vq.le⟩⟩,vq,rq⟩

theorem padded_survives (p : Padding D π τ) (s : p.Picks S U) (t : p.Picks T V)
    (big : D < height G) (cov : K.Covered S) (chain : increasing (height G) ≤ pattern π S)
    (emb : pattern τ U ≤ pattern τ V) (bit : K.bit ∈ S) : K.bit ∈ T := by
  obtain ⟨R,sub,ch,link,c,b⟩ := K.linked_subselection cov chain bit
  have h := (pattern_mono sub).trans ((p.main_le s).trans emb)
  exact K.survives c ch ((p.occurrence t big ch link).mp h) b

theorem padded_word_mono {l : ℕ} (gates : Fin l → Gate B)
    (p : Padding D π τ) (s : p.Picks S U) (t : p.Picks T V)
    (big : D < height G) (cov : ∀ i, (gates i).Covered S)
    (chain : increasing (height G) ≤ pattern π S) (emb : pattern τ U ≤ pattern τ V) :
    bits gates S ⊆ bits gates T := by
  intro i hi
  exact mem_filter.mpr ⟨mem_univ _,(gates i).padded_survives p s t big (cov i) chain emb
    (mem_filter.mp hi).2⟩

end AnchorData.Gate
end
end Patterns
