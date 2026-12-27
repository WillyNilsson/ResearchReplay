import LpO.Labels
import LpO.Hat
import LpO.Grid

/-!
# Slots in the expanded rows
The shift inserts unused labels but preserves their order, including
the order between different rows.
-/
open Set
namespace LpO

variable {k m i j t : ℕ}

theorem wpos (hm : 0 < m) : 0 < width m := by unfold width; positivity

theorem index_lt {r l w : ℕ} (hr : r < k) (hl : l < w) :
    w*r + l < k*w := by
  calc w*r + l < w*r + w := Nat.add_lt_add_left hl _
       _ = (r+1)*w := by ring
       _ ≤ k*w := Nat.mul_le_mul_right _ hr

def slot (m : ℕ) (x : Site k) (r : ℕ) : ℕ :=
  let i := r / width m
  let t := if h : i < k then x ⟨i,h⟩ else 0
  (2*width m)*i + (t*m + r%width m)

def Inside (m : ℕ) (x : Site k) := ∀ i, x i ≤ 3*m

theorem slot_eq (hm : 0 < m) (x : Site k) (i : Fin k) (hj : j < width m) :
    slot m x (width m*i+j) = (2*width m)*i + (x i*m+j) := by
  simp [slot,Nat.mul_add_div (wpos hm),Nat.div_eq_of_lt hj,
    Nat.mod_eq_of_lt hj]

theorem slot_between (hm : 0 < m) {x : Site k} (hx : Inside m x)
    {r : ℕ} (hr : r < k*width m) :
    (2*width m)*(r/width m) ≤ slot m x r ∧
      slot m x r < (r/width m+1)*(2*width m) := by
  have hh := (Nat.div_lt_iff_lt_mul (wpos hm)).mpr hr
  have ht := offset_bound (hx ⟨r/width m,hh⟩)
  have he : x ⟨r/width m,hh⟩ * m + r%width m < 2*width m := by
    have := Nat.mod_lt r (wpos hm)
    omega
  simp only [slot,dif_pos hh]
  exact ⟨Nat.le_add_right _ _,index_lt (Nat.lt_succ_self _) he⟩

theorem slot_ok (hm : 0 < m) {x : Site k} (hx : Inside m x) :
    Slots (k*width m) (k*(2*width m)) (slot m x) := by
  constructor
  · intro r hr
    apply (slot_between hm hx hr).2.trans_le
    exact Nat.mul_le_mul_right _ ((Nat.div_lt_iff_lt_mul (wpos hm)).mpr hr)
  · intro a b hab hb
    rcases (Nat.div_le_div_right (c := width m) hab.le).eq_or_lt with he|hl
    · have h₀ := Nat.div_add_mod a (width m)
      rw [he] at h₀
      have hh := Nat.div_add_mod b (width m)
      have hmod : a % width m < b % width m := by omega
      unfold slot
      simp only [he]
      exact Nat.add_lt_add_left (Nat.add_lt_add_left hmod _) _
    · apply (slot_between hm hx (hab.trans hb)).2.trans_le
      apply le_trans _ (slot_between hm hx hb).1
      rw [Nat.mul_comm (2*width m)]
      exact Nat.mul_le_mul_right _ hl

def color (m : ℕ) (hm : 0 < m) (r : ℕ) : Fin (width m) :=
  ⟨r%width m,Nat.mod_lt _ (wpos hm)⟩

theorem color_eq (hm : 0 < m) (i : Fin k) (hj : j < width m) :
    color m hm (width m*i+j) = ⟨j,hj⟩ := by
  ext
  simp [color,Nat.mod_eq_of_lt hj]

theorem inc_row {u : Labels} {w : ℕ}
    (hu : ∀ i j, i < j → j < k*w → u i < u j) (i : Fin k) :
    InjOn (fun j ↦ u (w*i+j)) (↑(Finset.range w)) := by
  intro a ha b hb he
  rw [Finset.mem_coe, Finset.mem_range] at ha hb
  rcases lt_trichotomy a b with hl|hl|hl
  · exact ((hu _ _ (Nat.add_lt_add_left hl (w*i)) (index_lt i.isLt hb)).ne he).elim
  · exact hl
  · exact ((hu _ _ (Nat.add_lt_add_left hl (w*i)) (index_lt i.isLt ha)).ne (Eq.symm he)).elim

end LpO
