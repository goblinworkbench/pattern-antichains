import PatternAntichains.GridTiles

namespace Patterns.Array
open Finset Marked Encoding
open scoped Classical
noncomputable section

variable {m n l : ℕ} (B : Blueprint m n l)

theorem Blueprint.end_valid {b} (e : B.End b) : b ∈ Icc 1 B.last := by
  have := B.early
  have := B.late
  unfold End at e
  exact mem_Icc.mpr (by omega)

theorem Blueprint.end_dim {b} (e : B.End b) : B.height b = B.L ∧ B.width b = B.Ω := by
  obtain ⟨i,j,k⟩ := B.size_end e
  simp [height,width,i,j,k]

theorem Blueprint.x_order {s t} (a : 2 ≤ s) (b : s+2 ≤ B.last) (h : s < t) :
    B.x s + B.R ≤ B.x t := by
  have k := B.X.apart (show 2*s+1 < 2*t+1 by omega)
  rw [X,B.odd a b] at k
  exact k

theorem Blueprint.y_order {s t} (a : 2 ≤ s) (b : s+2 ≤ B.last) (h : s < t) :
    B.y s + B.W ≤ B.y t := by
  have k := B.Y.apart (show 2*s+1 < 2*t+1 by omega)
  rw [Y,B.odd a b] at k
  exact k

def Blueprint.box (b s k : ℕ) : Rect :=
  ⟨B.x s+k*B.L,B.c b+(B.last-2-s)*B.R+(B.groups-1-k)*B.L,B.L,B.L⟩
def Blueprint.boxes (b : ℕ) : Finset Rect :=
  (Icc 2 (B.last-2)).biUnion fun s => (range B.groups).image (B.box b s)

theorem Blueprint.box_mem {t b} :
    t ∈ B.boxes b ↔ ∃ s, 2 ≤ s ∧ s+2 ≤ B.last ∧ ∃ k < B.groups, B.box b s k = t := by
  have := B.late
  have := B.early
  simp only [boxes,mem_biUnion,mem_Icc,mem_image,mem_range,← and_assoc,
    show ∀ s, s ≤ B.last-2 ↔ s+2 ≤ B.last from fun _ => by omega]

theorem Blueprint.box_order {b s t k j} (a : 2 ≤ s) (d : s+2 ≤ B.last) (g : t+2 ≤ B.last)
    (hk : k < B.groups) (hj : j < B.groups) (h : s < t ∨ (s = t ∧ k < j)) :
    (B.box b s k).before (B.box b t j) := by
  simp only [box,Rect.before]
  have rk : k*B.L+B.L ≤ B.R := Ruler.offset hk
  have rj : (B.groups-1-j)*B.L+B.L ≤ B.R := Ruler.offset (by omega)
  rcases h with h|⟨rfl,h⟩
  · have := B.x_order a d h
    have := Ruler.offset (u := B.R) (show B.last-2-t < B.last-2-s by omega)
    omega
  have := Ruler.offset (u := B.L) h
  have := Ruler.offset (u := B.L) (show B.groups-1-j < B.groups-1-k by omega)
  omega

theorem Blueprint.box_codes {b t} (e : B.End b) (ht : t ∈ B.boxes b) :
    t.height = B.L ∧ t.width = B.L ∧
    (∀ r, t.onRow r → Band B.last (B.X.code r)) ∧
    (∀ c, t.onCol c → B.Y.code c = 2*b) := by
  obtain ⟨s,a,d,k,hk,rfl⟩ := B.box_mem.mp ht
  refine ⟨rfl,rfl,?_,?_⟩
  · intro r hr
    refine ⟨s,a,d,(B.xlevel a d r).mpr ?_⟩
    simp only [Rect.onRow,box] at hr
    have z : k*B.L+B.L ≤ B.R := Ruler.offset hk
    omega
  intro c hc
  apply (B.clevel (B.end_valid e) c).mpr
  rw [(B.end_dim e).2,Ω]
  simp only [Rect.onCol,box] at hc
  have z : (B.groups-1-k)*B.L+B.L ≤ B.R := Ruler.offset (by omega)
  have := Ruler.offset (u := B.R) (show B.last-2-s < B.last-3 by omega)
  omega

theorem Blueprint.box_row {r} (hr : Band B.last (B.X.code r)) (b) :
    ∃ t ∈ B.boxes b, t.onRow r := by
  obtain ⟨s,a,d,e⟩ := hr
  obtain ⟨p,q⟩ := (B.xlevel a d _).mp e
  obtain ⟨k,hk,t⟩ := Ruler.split (n := B.groups) B.pos p q
  exact ⟨_,B.box_mem.mpr ⟨s,a,d,k,hk,rfl⟩,t⟩

theorem Blueprint.box_col {b c} (e : B.End b) (hc : B.Y.code c = 2*b) :
    ∃ t ∈ B.boxes b, t.onCol c := by
  obtain ⟨p,q⟩ := (B.clevel (B.end_valid e) c).mp hc
  rw [(B.end_dim e).2,Ω] at q
  have rp : 0 < B.R := by have := B.row_room; have := B.big; omega
  obtain ⟨j,hj,d,f⟩ := Ruler.split rp p q
  obtain ⟨i,hi,a,z⟩ := Ruler.split (n := B.groups) B.pos d f
  refine ⟨_,B.box_mem.mpr ⟨B.last-2-j,by omega,by omega,B.groups-1-i,by omega,rfl⟩,?_⟩
  simp only [Rect.onCol,box,show B.last-2-(B.last-2-j) = j by omega,
    show B.groups-1-(B.groups-1-i) = i by omega]
  exact ⟨a,z⟩

def Blueprint.fillCover {b} (e : B.End b) {M} {S : Positions (top M)}
    (h : ∀ i ∈ S, ∃ t ∈ B.boxes b, t.inside (cell M i)) :
    ReverseCover M S (2*B.L) where
  boxes := B.boxes b
  cover := h
  small _ ht := by rw [(B.box_codes e ht).1]; omega
  order t ht u hu ne := by
    obtain ⟨s,a,d,k,hk,rfl⟩ := B.box_mem.mp ht
    obtain ⟨r,f,g,j,hj,rfl⟩ := B.box_mem.mp hu
    have : s ≠ r ∨ k ≠ j := by
      by_contra! eq
      exact ne (by rw [eq.1,eq.2])
    by_cases l : s < r ∨ s = r ∧ k < j
    · exact .inl (B.box_order a d g hk hj l)
    exact .inr (B.box_order f g d hj hk (by omega))

end
end Patterns.Array
