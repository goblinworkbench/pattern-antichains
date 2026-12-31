import PatternAntichains.SlotOrder

/-! Both directions of the encoding on actual subsets of the common top.
Only geometric facts about the ambient bands are required. -/
namespace Patterns.Encoding
open Finset AnchorData Slot
noncomputable section

variable {π : Pattern} {G : AnchorData π} {B : G.Bands}
variable {L R : Type} {E : Finset (L × R)} {D : Layout B E}
variable {f : Pick G E} {S : Positions π}

theorem Reading.injective (h : Reading D f) : Function.Injective f := by
  intro x y e
  have r : D.rowBand x = D.rowBand y :=
    (h.bands x).1.symm.trans ((congrArg B.pos e).trans (h.bands y).1)
  have c : D.colBand x = D.colBand y :=
    (h.bands x).2.symm.trans ((congrArg B.val e).trans (h.bands y).2)
  have left (i j) : 2*D.ls i + 1 = 2*D.ls j + 1 ↔ i = j := by
    constructor
    · intro he
      exact D.lsInj (by omega)
    · exact fun he => by rw [he]
  have right (i j) : 2*D.rs i + 1 = 2*D.rs j + 1 ↔ i = j := by
    constructor
    · intro he
      exact D.rsInj (by omega)
    · exact fun he => by rw [he]
  have sep (i j) : 2*D.ls i + 1 ≠ 2*D.rs j + 1 := by have := D.rowSep i j; omega
  have sep' (i j) : 2*D.lu i + 1 ≠ 2*D.ru j + 1 := by have := D.colSep i j; omega
  have par (a b : ℕ) : 2*a ≠ 2*b + 1 := by omega
  cases x <;> cases y <;>
    simp only [Layout.rowBand, left, right, sep, Ne.symm (sep _ _), par, Ne.symm (par _ _)] at r <;>
    simp only [Layout.colBand, sep', Ne.symm (sep' _ _)] at c
  case anchor.anchor => exact congrArg anchor (h.chain.1.injective e)
  case lp.lp | lq.lq | rp.rp | rq.rq => rw [r]
  case lp.lq i j => subst j; exact False.elim ((h.ltie i).2.2.1.ne e)
  case lq.lp i j => subst j; exact False.elim ((h.ltie i).2.2.1.ne e.symm)
  case rp.rq i j => subst j; exact False.elim ((h.rtie i).2.2.1.ne e)
  case rq.rp i j => subst j; exact False.elim ((h.rtie i).2.2.1.ne e.symm)
  case site.site a b => exact congrArg site (Subtype.ext (Prod.ext r (D.ruInj (by omega))))

variable [Fintype L] [Fintype R]

def index (f : Pick G E) (t : Slot G E) : Fin (bottom f).len :=
  ((univ.image f).orderIsoOfFin rfl).symm ⟨f t, mem_image_of_mem f (mem_univ t)⟩

theorem index_spec (f : Pick G E) (t : Slot G E) :
    (univ.image f).orderEmbOfFin rfl (index f t) = f t := by
  rw [← coe_orderIsoOfFin_apply, index, OrderIso.apply_symm_apply]

theorem Reading.height_le (h : Reading D f) : increasing (height G) ≤ bottom f := by
  have m : Matches π (bottom f) ((univ.image f).orderEmbOfFin rfl) := matches_pattern _ _
  refine ⟨fun i => index f (anchor i),?_,?_⟩
  · intro i j hij
    apply m.1.lt_iff_lt.mp
    rw [index_spec,index_spec]
    exact h.chain.1 hij
  · intro i j
    rw [m.2,index_spec,index_spec]
    exact h.chain.2 i j

theorem Reading.length (h : Reading D f) :
    (bottom f).len = height G + 2 * (Fintype.card L + Fintype.card R) + E.card := by
  rw [bottom,pattern_len,card_image_of_injective _ h.injective,card_univ]
  let toSum : Slot G E → (Fin (height G) ⊕ L ⊕ L ⊕ R ⊕ R ⊕ ↥E)
    | anchor i => .inl i
    | lp i => .inr (.inl i)
    | lq i => .inr (.inr (.inl i))
    | rp j => .inr (.inr (.inr (.inl j)))
    | rq j => .inr (.inr (.inr (.inr (.inl j))))
    | site e => .inr (.inr (.inr (.inr (.inr e))))
  have bij : Function.Bijective toSum := by
    constructor
    · intro x y e
      cases x <;> cases y <;> simp_all only [toSum, Sum.inl.injEq, Sum.inr.injEq,
        reduceCtorEq]
    · rintro (i|i|i|j|j|e)
      · exact ⟨anchor i,rfl⟩
      · exact ⟨lp i,rfl⟩
      · exact ⟨lq i,rfl⟩
      · exact ⟨rp j,rfl⟩
      · exact ⟨rq j,rfl⟩
      · exact ⟨site e,rfl⟩
  rw [Fintype.card_congr (Equiv.ofBijective toSum bij)]
  simp only [Fintype.card_sum,Fintype.card_fin,Fintype.card_coe]
  omega

/-- An embedding need not preserve a chosen label or a chosen anchor
column. It must preserve all tie and site bands and their local orders. -/
theorem Reading.transport (h : Reading D f) (occ : bottom f ≤ pattern π S) :
    ∃ g : Pick G E, Reading D g ∧ ∀ t, g t ∈ S := by
  obtain ⟨u,hu⟩ := occ
  have m : Matches π (bottom f) ((univ.image f).orderEmbOfFin rfl) := matches_pattern _ _
  have n := (matches_pattern π S).comp hu
  let g : Pick G E := fun t => S.orderEmbOfFin rfl (u (index f t))
  have pos (x y) (l : f x < f y) : g x < g y := by
    apply n.1
    apply m.1.lt_iff_lt.mp
    rwa [index_spec,index_spec]
  have val (x y) (l : π.perm (f x) < π.perm (f y)) : π.perm (g x) < π.perm (g y) := by
    apply (n.2 _ _).mp
    apply (m.2 _ _).mpr
    rwa [index_spec,index_spec]
  have locate (t) (s v) (bounds : 2 ≤ s ∧ s+2 ≤ v ∧ v+2 ≤ B.last)
      (inbox : At B s v (f t)) : At B s v (g t) := by
    apply B.localize m n h.height_le bounds.1 bounds.2.1 bounds.2.2
    · rw [index_spec]; exact inbox.1
    · rw [index_spec]; exact inbox.2
  refine ⟨g, ⟨⟨?_,?_⟩,?_,?_,?_⟩, fun _ => orderEmbOfFin_mem _ _ _⟩
  · intro i j l
    exact pos _ _ (h.chain.1 l)
  · intro i j
    constructor
    · exact fun l => val _ _ ((h.chain.2 i j).mp l)
    · intro l
      by_contra! bad
      change j ≤ i at bad
      rcases bad.eq_or_lt with rfl|bad
      · exact (lt_irrefl _ l)
      · exact l.not_gt (val _ _ ((h.chain.2 j i).mp bad))
  · intro i
    obtain ⟨a,b,x,y⟩ := h.ltie i
    exact ⟨locate _ _ _ (D.leftGap i) a,locate _ _ _ (D.leftGap i) b,pos _ _ x,val _ _ y⟩
  · intro j
    obtain ⟨a,b,x,y⟩ := h.rtie j
    exact ⟨locate _ _ _ (D.rightGap j) a,locate _ _ _ (D.rightGap j) b,pos _ _ x,val _ _ y⟩
  · intro e
    obtain ⟨c,x,y,v,w⟩ := h.link e
    have l := D.leftGap e.val.1
    have r := D.rightGap e.val.2
    exact ⟨locate _ _ _ ⟨l.1,l.2.1.trans (D.colSep _ _).le,r.2.2⟩ c,
      pos _ _ x,pos _ _ y,val _ _ v,val _ _ w⟩

/-- The sites and available pairs in S are read from the actual positions.
The reverse implication only needs the anchor chain in S. -/
theorem encoding (h : Reading D f) (H : Geometry D) :
    bottom f ≤ pattern π S ↔ increasing (height G) ≤ pattern π S ∧
      ∃ x y, (D.table S).Solves x y := by
  constructor
  · intro occ
    obtain ⟨g,k,into⟩ := h.transport occ
    exact ⟨h.height_le.trans occ,_,_,k.solves H into⟩
  · rintro ⟨chain,x,y,sol⟩
    obtain ⟨g,k,into⟩ := H.read chain sol
    exact h.contains k H into

end
end Patterns.Encoding
