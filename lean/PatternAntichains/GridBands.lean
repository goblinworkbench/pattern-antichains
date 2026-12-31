import PatternAntichains.Blueprint

namespace Patterns.Array
open Finset Marked Encoding
open scoped Classical
noncomputable section

variable {m n l : ℕ} (B : Blueprint m n l)

def Blueprint.ls (_ : Blueprint m n l) (i : Fin m) := 2+i.val
def Blueprint.rs (_ : Blueprint m n l) (j : Fin n) := 2+m+(n-1-j.val)
def Blueprint.lu (_ : Blueprint m n l) (i : Fin m) := 3+m+n+(m-1-i.val)
def Blueprint.ru (_ : Blueprint m n l) (j : Fin n) := 3+2*m+n+j.val

def Blueprint.Front (s : ℕ) := 2 ≤ s ∧ s < B.peak
def Blueprint.Back (s : ℕ) := B.peak < s ∧ s+2 ≤ B.last
theorem Blueprint.ls_ok (i) : B.Front (B.ls i) := by unfold Front ls peak; omega
theorem Blueprint.rs_ok (j) : B.Front (B.rs j) := by unfold Front rs peak; omega
theorem Blueprint.lu_ok (i) : B.Back (B.lu i) := by unfold Back lu last peak; omega
theorem Blueprint.ru_ok (j) : B.Back (B.ru j) := by unfold Back ru last peak; omega

def Blueprint.lr (i) := B.x (B.ls i)
def Blueprint.rr (j) := B.x (B.rs j)
def Blueprint.lc (i) := B.y (B.lu i)
def Blueprint.rc (j) := B.y (B.ru j)
def Blueprint.chunks (j) := if j = B.hub then l else 0
def Blueprint.stride (j) := 2*B.L+B.chunks j*B.L+1
def Blueprint.lcol (i) (a : ℕ) := B.lc i + a*(2*B.L)
def Blueprint.rcol (j) (b : ℕ) := B.rc j + b*B.stride j
def Blueprint.rrow (j) (b : ℕ) := B.rr j + 2*(B.D-1-b)
def Blueprint.mid (j) (b : ℕ) := B.rcol j b + B.L
def Blueprint.single (j) (b : ℕ) := B.mid j b + B.chunks j*B.L

def Blueprint.Zone (s u : ℕ) (z : Cell) :=
  B.X.code z.1 = 2*s+1 ∧ B.Y.code z.2 = 2*u+1

theorem Blueprint.zone {s u} (a : B.Front s) (b : B.Back u) {r c}
    (hr : B.x s ≤ r ∧ r < B.x s + 2*B.D)
    (hc : B.y u ≤ c ∧ c < B.y u + B.W) : B.Zone s u (r,c) := by
  have := B.early
  have := B.late
  unfold Front at a
  unfold Back at b
  have := B.row_room
  exact ⟨(B.xlevel a.1 (by omega) _).mpr (by omega),(B.ylevel (by omega) b.2 _).mpr hc⟩

theorem Blueprint.lzone {i a r c} (ha : a < B.D)
    (hr : r = B.lr i + 2*a ∨ r = B.lr i + 2*a+1)
    (hc : B.lcol i a ≤ c ∧ c < B.lcol i a + 2*B.L) :
    B.Zone (B.ls i) (B.lu i) (r,c) := by
  apply B.zone (B.ls_ok _) (B.lu_ok _)
  · unfold lr at hr
    omega
  have := Ruler.offset (u := 2*B.L) ha
  have k : B.D*(2*B.L) ≤ B.W := Nat.mul_le_mul_left _ (by omega)
  unfold lcol lc at hc
  omega

theorem Blueprint.rslot {j b c} (hb : b < B.D)
    (hc : B.rcol j b ≤ c ∧ c ≤ B.single j b + B.L) :
    B.rc j ≤ c ∧ c < B.rc j + B.W := by
  have a := Ruler.offset (u := B.stride j) hb
  have g : B.chunks j ≤ l := by unfold chunks; split <;> omega
  have z := Nat.mul_le_mul_right B.L g
  have k : B.D * B.stride j ≤ B.W := Nat.mul_le_mul_left _ (by unfold stride; omega)
  unfold single mid rcol at hc
  have s : B.stride j = 2*B.L+B.chunks j*B.L+1 := rfl
  omega

theorem Blueprint.rzone {j b r c} (hb : b < B.D)
    (hr : r = B.rrow j b ∨ r = B.rrow j b + 1)
    (hc : B.rcol j b ≤ c ∧ c ≤ B.single j b + B.L) :
    B.Zone (B.rs j) (B.ru j) (r,c) := by
  apply B.zone (B.rs_ok _) (B.ru_ok _) _ (B.rslot hb hc)
  unfold rrow rr at hr
  omega

def Blueprint.gate (i : Fin l) : Fin m := i.castLE B.bits
def Blueprint.E := B.G ∪ univ.image fun i => (B.gate i,B.hub)

theorem Blueprint.gate_edge (i) : (B.gate i,B.hub) ∈ B.E :=
  mem_union_right _ (mem_image_of_mem (fun i => (B.gate i,B.hub)) (mem_univ i))

theorem Blueprint.adj (i) : ∃ j, (i,j) ∈ B.E := by
  by_cases h : i.val < l
  · exact ⟨B.hub,B.gate_edge ⟨i.val,h⟩⟩
  obtain ⟨j,k⟩ := B.neighbor i (le_of_not_gt h)
  exact ⟨j,mem_union_left _ k⟩

def Blueprint.allowed (i : Fin m) (a : ℕ) :=
  a < B.D ∧ (if i.val < l then a < 2 else a ∈ B.left i)
def Blueprint.special (_ : Blueprint m n l) (i : Fin m) (a : ℕ) := i.val < l ∧ a = 1
def Blueprint.ok (i : Fin l) (a b : ℕ) := a < 2 ∧ (a = 1 ∨ i ∉ B.need b)

/-- All long ties and the truncated high tie. -/
def Blueprint.Ltie (i) (z : Cell) :=
  ∃ a, B.allowed i a ∧
   ((z.1 = B.lr i + 2*a ∧ B.lcol i a+B.L ≤ z.2 ∧ z.2 < B.lcol i a+2*B.L ∧
     (B.special i a → z.2 = B.lcol i a+B.L)) ∨
    (z.1 = B.lr i + 2*a+1 ∧ B.lcol i a ≤ z.2 ∧ z.2 < B.lcol i a+B.L))

def Blueprint.Rtie (j) (z : Cell) :=
  ∃ b < B.D, b ∈ B.right j ∧
   ((z.1 = B.rrow j b ∧ B.rcol j b ≤ z.2 ∧ z.2 < B.mid j b) ∨
    (z.1 = B.rrow j b+1 ∧ B.single j b < z.2 ∧ z.2 ≤ B.single j b+B.L))

def Blueprint.Site (i j) (z : Cell) :=
  ∃ a < B.D, ∃ b < B.D, z = (B.lr i + 2*a+1, B.single j b)

def Blueprint.Chunk (i) (z : Cell) :=
  ∃ a b, B.ok i a b ∧ b < B.D ∧ z.1 = B.lr (B.gate i)+2*a+1 ∧
    B.mid B.hub b + i.val*B.L ≤ z.2 ∧ z.2 < B.mid B.hub b + (i.val+1)*B.L

def Blueprint.Left (z : Cell) := ∃ i, B.Ltie i z
def Blueprint.Right (z : Cell) := ∃ j, B.Rtie j z
def Blueprint.Ordinary (z : Cell) := ∃ e ∈ B.G, B.Site e.1 e.2 z
def Blueprint.Gates (z : Cell) := ∃ i, B.Chunk i z
def Blueprint.Work (z : Cell) := B.Left z ∨ B.Right z ∨ B.Ordinary z ∨ B.Gates z

theorem Blueprint.left_zone {i z} (h : B.Ltie i z) :
    B.Zone (B.ls i) (B.lu i) z := by
  obtain ⟨a,ha,t⟩ := h
  exact B.lzone ha.1 (by rcases t with t|t <;> omega) (by rcases t with t|t <;> omega)

theorem Blueprint.right_zone {j z} (h : B.Rtie j z) :
    B.Zone (B.rs j) (B.ru j) z := by
  obtain ⟨b,hb,_,t⟩ := h
  unfold single mid at t
  apply B.rzone hb
  · rcases t with t|t <;> omega
  unfold single mid
  rcases t with t|t <;> omega

theorem Blueprint.site_zone {i j z} (h : B.Site i j z) :
    B.Zone (B.ls i) (B.ru j) z := by
  obtain ⟨a,ha,b,hb,rfl⟩ := h
  apply B.zone (B.ls_ok i) (B.ru_ok j)
  · unfold lr
    omega
  apply B.rslot hb
  unfold single mid
  omega

theorem Blueprint.chunk_zone {i z} (h : B.Chunk i z) :
    B.Zone (B.ls (B.gate i)) (B.ru B.hub) z := by
  obtain ⟨a,b,ha,hb,r,u,v⟩ := h
  apply B.zone (B.ls_ok _) (B.ru_ok _)
  · have := B.big
    have := ha.1
    unfold lr at r
    omega
  apply B.rslot hb
  unfold single chunks
  rw [if_pos rfl]
  unfold mid at *
  have := Nat.mul_le_mul_right B.L (show i.val+1 ≤ l from i.isLt)
  omega

end
end Patterns.Array
