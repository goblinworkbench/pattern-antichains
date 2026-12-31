import PatternAntichains.GridSwitch

namespace Patterns.Array
open Finset Marked Encoding
open scoped Classical
noncomputable section

variable {m n l : ℕ} (B : Blueprint m n l)

/-- The indexing here keeps the edge proof in the index, so there
are exactly |G|D² physical inputs even for pools with missing labels. -/
abbrev Blueprint.Input := B.G × Fin B.D × Fin B.D
def Blueprint.coord (w : B.Input) : Cell :=
  (B.lr w.1.val.1 + 2*w.2.1.val+1,B.single w.1.val.2 w.2.2.val)

theorem Blueprint.coord_site (w : B.Input) :
    B.Site w.1.val.1 w.1.val.2 (B.coord w) :=
  ⟨_,w.2.1.isLt,_,w.2.2.isLt,rfl⟩

theorem Blueprint.coord_exists (w : B.Input) : ∃ p, cell B.M p = B.coord w :=
  (cell_range B.M _).mpr (B.mark.mpr
    (.inr (.inr (.inr (.inr (.inl ⟨_,w.1.property,B.coord_site w⟩))))))

def Blueprint.dot (w) := (B.coord_exists w).choose

theorem Blueprint.dot_eq (w) : cell B.M (B.dot w) = B.coord w :=
  (B.coord_exists w).choose_spec

theorem Blueprint.dot_core (w : B.Input) :
    B.plan.layout.core w.1.val.1 w.1.val.2 (B.dot w) := by
  change B.Zone _ _ (cell B.M (B.dot w))
  rw [B.dot_eq]
  exact B.site_zone (B.coord_site w)

theorem Blueprint.dot_site (w : B.Input) :
    B.plan.site w.1.val.1 w.1.val.2 w.2.1.val w.2.2.val (B.dot w) := by
  refine ⟨congrArg Prod.fst (B.dot_eq w),?_⟩
  rw [Plan.siteCol,if_neg (B.no_chunks (B.ord _ w.1.property) _)]
  exact congrArg Prod.snd (B.dot_eq w)

theorem Blueprint.dot_inj : Function.Injective B.dot := by
  rintro ⟨⟨⟨i,j⟩,h⟩,a,b⟩ ⟨⟨⟨k,s⟩,u⟩,x,y⟩ e
  have f := B.dot_core (⟨(i,j),h⟩,a,b)
  have g := B.dot_core (⟨(k,s),u⟩,x,y)
  rw [e] at f
  have r : i = k := B.plan.layout.lsInj (by
    have := f.1.symm.trans g.1
    simp only at this
    omega)
  have c : j = s := B.plan.layout.ruInj (by
    have := f.2.symm.trans g.2
    simp only at this
    omega)
  subst k s
  have p := Plan.site_label (B.dot_site (⟨(i,j),h⟩,a,b))
  have q := Plan.site_label (B.dot_site (⟨(i,j),u⟩,x,y))
  rw [e] at p
  exact Prod.ext rfl (Prod.ext (Fin.ext (p.1.symm.trans q.1)) (Fin.ext (p.2.symm.trans q.2)))

theorem Blueprint.dot_ne_key (w : B.Input) (k) : B.dot w ≠ B.key k := by
  intro h
  have a := B.dot_core w
  rw [h] at a
  have e := a.2.symm.trans (B.key_left k).2
  have := B.plan.layout.colSep (B.gate k) w.1.val.2
  omega

theorem Blueprint.dot_count : (univ.image B.dot).card = B.G.card * B.D^2 := by
  rw [card_image_of_injective _ B.dot_inj,card_univ]
  simp [Input,Fintype.card_prod,pow_two]

theorem Blueprint.dot_iff (S : Positions (top B.M)) (w : B.Input) :
    (B.plan.table S).site w.1.val.1 w.1.val.2 w.2.1.val w.2.2.val ↔ B.dot w ∈ S := by
  refine ⟨?_,fun h => ⟨_,h,B.dot_core w,B.dot_site w⟩⟩
  rintro ⟨p,hp,_,r,c⟩
  rw [Plan.siteCol,if_neg (B.no_chunks (B.ord _ w.1.property) _)] at c
  have eq : p = B.dot w := cell_injective _ (by rw [B.dot_eq]; exact Prod.ext r c)
  rwa [← eq]

theorem Blueprint.chunk_hit {S : Positions (top B.M)} (H : Strips (B.L/2) B.M S)
    {k a b} (v : B.ok k a b) (hb : b < B.D) :
    (B.plan.table S).site (B.gate k) B.hub a b := by
  have width : (k.val+1)*B.L = k.val*B.L+B.L := Nat.succ_mul _ _
  obtain ⟨p,hp,r,u,z⟩ := H.across (B.lr (B.gate k)+2*a+1) (B.mid B.hub b+k.val*B.L)
    (b := B.L) (by omega) fun c l h => B.mark.mpr
      (.inr (.inr (.inr (.inr (.inr ⟨k,a,b,v,hb,rfl,l,
        show c < B.mid B.hub b+(k.val+1)*B.L by omega⟩)))))
  have w : col B.M p < B.mid B.hub b+(k.val+1)*B.L := by omega
  have t : B.Chunk k (cell B.M p) := ⟨a,b,v,hb,r,u,w⟩
  refine ⟨p,hp,B.chunk_zone t,r,?_⟩
  rw [Plan.siteCol,if_pos (B.all_chunks k)]
  exact ⟨u,w⟩

theorem Blueprint.covered {S : Positions (top B.M)} (H : Strips (B.L/2) B.M S) (k) :
    (B.gates k).Covered S := by
  apply B.cells.cover_gate (B.switch k)
  · exact minus_hit H ((B.gate_label k).mpr (by decide)) (by simp [special])
  · exact fun _ h => plus_hit H ((B.gate_label k).mpr h)
  intro a ha
  obtain ⟨b,hb,e⟩ := B.free
  exact ⟨B.hub,b,B.chunk_hit H ⟨ha,.inr (by simp [e])⟩ hb⟩

end
end Patterns.Array
