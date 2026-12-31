import PatternAntichains.GlobalPieces

namespace Patterns.Array
open Finset Marked Encoding
open scoped Classical
noncomputable section

variable {m n l : ℕ} (B : Blueprint m n l)

theorem Blueprint.left_at {i p} (h : B.plan.layout.left i p) : B.Ltie i (cell B.M p) := by
  change B.Zone (B.ls i) (B.lu i) (cell B.M p) at h
  rcases B.work_at (marked _ _) h with ⟨k,t⟩|⟨j,t⟩|⟨e,_,t⟩|⟨j,t⟩
  · have g := B.left_zone t
    simp only [Zone,ls] at g h
    rwa [show i = k from Fin.ext (by omega)]
  · have g := B.right_zone t
    simp only [Zone,ls,rs] at g h
    omega
  · have g := B.site_zone t
    simp only [Zone,lu,ru] at g h
    omega
  have g := B.chunk_zone t
  simp only [Zone,lu,ru] at g h
  omega

theorem Blueprint.right_at {j p} (h : B.plan.layout.right j p) : B.Rtie j (cell B.M p) := by
  change B.Zone (B.rs j) (B.ru j) (cell B.M p) at h
  rcases B.work_at (marked _ _) h with ⟨k,t⟩|⟨i,t⟩|⟨e,_,t⟩|⟨k,t⟩
  · have g := B.left_zone t
    simp only [Zone,ls,rs] at g h
    omega
  · have g := B.right_zone t
    simp only [Zone,ru] at g h
    rwa [show j = i from Fin.ext (by omega)]
  · have g := B.site_zone t
    simp only [Zone,ls,rs] at g h
    omega
  have g := B.chunk_zone t
  simp only [Zone,ls,rs] at g h
  omega

theorem Blueprint.core_at {i j p} (h : B.plan.layout.core i j p) :
    ((i,j) ∈ B.G ∧ B.Site i j (cell B.M p)) ∨
      ∃ k, i = B.gate k ∧ j = B.hub ∧ B.Chunk k (cell B.M p) := by
  change B.Zone (B.ls i) (B.ru j) (cell B.M p) at h
  rcases B.work_at (marked _ _) h with ⟨k,t⟩|⟨v,t⟩|⟨⟨u,v⟩,e,t⟩|⟨k,t⟩
  · have g := B.left_zone t
    simp only [Zone,lu,ru] at g h
    omega
  · have g := B.right_zone t
    simp only [Zone,ls,rs] at g h
    omega
  · have g := B.site_zone t
    simp only [Zone,ls,ru] at g h
    rw [show i = u from Fin.ext (by omega),show j = v from Fin.ext (by omega)]
    exact .inl ⟨e,t⟩
  have g := B.chunk_zone t
  simp only [Zone,ls,ru] at g h
  exact .inr ⟨k,Fin.ext (by omega),Fin.ext (by omega),t⟩

theorem Blueprint.no_chunks {i : Fin m} (h : l ≤ i.val) (j) :
    ¬ i.val < B.plan.chunks j := by
  change ¬ i.val < B.chunks j
  unfold chunks
  split <;> omega

theorem Blueprint.all_chunks (k : Fin l) :
    (B.gate k).val < B.plan.chunks B.hub := by
  change k.val < B.chunks B.hub
  rw [chunks,if_pos rfl]
  exact k.isLt

theorem Blueprint.left_data {i p} (h : B.plan.layout.left i p) :
    ∃ a, B.allowed i a ∧
      ((B.plan.minus i a p ∧ (B.special i a → col B.M p = B.lcol i a+B.L)) ∨
        B.plan.plus i a p) := by
  obtain ⟨a,u,y|y⟩ := B.left_at h
  · exact ⟨a,u,.inl ⟨⟨y.1,y.2.1,y.2.2.1⟩,y.2.2.2⟩⟩
  exact ⟨a,u,.inr y⟩

theorem Blueprint.right_data {j p} (h : B.plan.layout.right j p) :
    ∃ b < B.D, b ∈ B.right j ∧ (B.plan.low j b p ∨ B.plan.high j b p) :=
  B.right_at h

theorem Blueprint.core_data {i j p} (h : B.plan.layout.core i j p) :
    ∃ a b, B.plan.site i j a b p ∧
      ((i,j) ∈ B.G ∨ ∃ k, i = B.gate k ∧ j = B.hub ∧ B.ok k a b) := by
  rcases B.core_at h with ⟨e,a,_,b,_,z⟩|⟨k,rfl,rfl,a,b,o,_,r,c⟩
  · refine ⟨a,b,⟨congrArg Prod.fst z,?_⟩,.inl e⟩
    rw [Plan.siteCol,if_neg (B.no_chunks (B.ord _ e) j)]
    exact congrArg Prod.snd z
  refine ⟨a,b,⟨r,?_⟩,.inr ⟨k,rfl,rfl,o⟩⟩
  rw [Plan.siteCol,if_pos (B.all_chunks k)]
  exact c

theorem Blueprint.cells : Cells B.plan where
  left _ _ h := by
    obtain ⟨a,_,p⟩ := B.left_data h
    exact ⟨a,p.imp_left And.left⟩
  right _ _ h := by
    obtain ⟨b,hb,_,p⟩ := B.right_data h
    exact ⟨b,hb,p⟩
  core _ _ _ h := by
    obtain ⟨a,b,c,_⟩ := B.core_data h
    exact ⟨a,b,c⟩

theorem Blueprint.named_left {i p} (h : B.plan.layout.left i p) :
    B.allowed i (B.plan.layout.name i p) := by
  obtain ⟨a,v,t⟩ := B.left_data h
  rwa [Plan.left_name (t.imp_left And.left)]

theorem Blueprint.named_right {j p} (h : B.plan.layout.right j p) :
    B.plan.layout.label j p < B.D ∧ B.plan.layout.label j p ∈ B.right j := by
  obtain ⟨b,u,v,t⟩ := B.right_data h
  rw [Plan.right_label t]
  exact ⟨u,v⟩

theorem Blueprint.named_core {i j p} (h : B.plan.layout.core (B.gate i) j p)
    {a b} (t : B.plan.site (B.gate i) j a b p) :
    j = B.hub ∧ B.ok i a b := by
  obtain ⟨u,v,w,d⟩ := B.core_data h
  obtain ⟨r,s⟩ := Plan.site_label t
  rw [← r,← s,(Plan.site_label w).1,(Plan.site_label w).2]
  rcases d with d|⟨k,e,rfl,o⟩
  · exact (i.isLt.not_ge (B.ord _ d)).elim
  have eq : i = k := Fin.ext (congrArg (@Fin.val m) e)
  exact ⟨rfl,eq.symm ▸ o⟩

end
end Patterns.Array
