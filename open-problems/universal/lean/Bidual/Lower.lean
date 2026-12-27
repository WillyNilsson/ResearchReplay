import Bidual.Control

/-!
# Separating a pair

For entries of the same sign we place a threshold just above the smaller
entry. For opposite signs use two first crossings, possibly at different
times and different scales. No rounding is needed on the integer grid.
-/
noncomputable section
namespace Bidual

lemma hidden_at (y : X) (p : Site) (h : signed p.1.pos y p.1.i ≤ p.1.r) :
    frame y 0 p = 0 := by
  apply le_antisymm _ (frame_nonneg _ _ _)
  by_contra! h'
  linarith [frame_limit (le_refl 0) h',tau_nonneg y (time p.1.m p.2)]

lemma hit (x y : X) (i : ℕ) (b : Bool) (r : ℕ) (h : signed b y i ≤ r) :
    ∃ p : Site, p.1.i = i ∧ p.1.pos = b ∧
      signed b x i - r ≤ 3 * (frame x 0 p - frame y 0 p) := by
  let s := (signed b x i - r) / 3
  by_cases hs : 0 < s
  · have hr := Nat.cast_nonneg (α := ℝ) r
    have hu := signed_le b x i
    have hl : s < |x i| := by unfold s at *; linarith
    obtain ⟨k,_,hk,hk'⟩ := cross x hs hl
    obtain ⟨m,hm⟩ := at_scale x
    let j : Label := ⟨m,i,r,b⟩
    let p : Site := (j,k+1+delay m)
    have hh : s ≤ sample x j (k+1) := by
      change s ≤ min (window x m) (min (tau x (k+1-1)) ((signed b x i - r - tau x (k+1)) / 2))
      rw [Nat.add_sub_cancel]
      have hq : s ≤ ‖x‖ / 2 := by unfold s; linarith [site_le x i,norm_nonneg x]
      exact le_min (hq.trans hm) (le_min hk.le (by unfold s at *; linarith))
    refine ⟨p,rfl,rfl,?_⟩
    rw [hidden_at y p h,sub_zero]
    have he : s ≤ frame x 0 p := by
      apply le_trans _ (le_max_right _ _)
      change s ≤ sample x j (time m (k+1+delay m)) - 0
      rw [time_at,sub_zero]
      exact hh
    unfold s at he
    linarith
  · let p : Site := (⟨0,i,r,b⟩,0)
    refine ⟨p,rfl,rfl,?_⟩
    rw [hidden_at y p h,sub_zero]
    unfold s at hs
    linarith [frame_nonneg x 0 p]

lemma eval_point (x y : X) (p : Site) : frame x 0 p - frame y 0 p ≤ dist (embed x) (embed y) := by
  rw [dist_eq_norm]
  have h := read_le (embed x - embed y) (.point p)
  rw [vals_sub,embed_vals,embed_vals,read,Pi.sub_apply] at h
  exact (le_abs_self _).trans h

lemma eval_pair (x y : X) (p q : Site) (hi : p.1.i = q.1.i)
    (hs : p.1.pos ≠ q.1.pos) :
    (frame x 0 p - frame y 0 p) - (frame x 0 q - frame y 0 q) ≤ dist (embed x) (embed y) := by
  rw [dist_eq_norm]
  have h := read_le (embed x - embed y) (.pair p q hi hs)
  rw [vals_sub,embed_vals,embed_vals,read,Pi.sub_apply,Pi.sub_apply] at h
  exact (le_abs_self _).trans h

lemma opposite (x y : X) (i : ℕ) (hx : 0 ≤ x i) (hy : y i ≤ 0) :
    x i - y i ≤ 3 * dist (embed x) (embed y) := by
  obtain ⟨p,hp,hb,h⟩ := hit x y i true 0 (by simpa [signed] using hy)
  obtain ⟨q,hq,hb',h'⟩ := hit y x i false 0 (by simpa [signed] using hx)
  have he := eval_pair x y p q (hp.trans hq.symm) (by simp [hb,hb'])
  simp [signed] at h h'
  linarith

def Mesh (x : X) (ε : ℝ) :=
  ∀ i, ∃ r : ℕ, |x i| ≤ r ∧ (r : ℝ) ≤ |x i| + ε

lemma lower_coord (x y : X) {ε : ℝ} (he : 0 ≤ ε) (hx : Mesh x ε) (hy : Mesh y ε) (i : ℕ) :
    x i - y i ≤ 3 * dist (embed x) (embed y) + ε := by
  rcases le_total 0 (y i) with h|h
  · obtain ⟨r,h1,h2⟩ := hy i
    rw [abs_of_nonneg h] at h1 h2
    obtain ⟨p,_,_,hp⟩ := hit x y i true r h1
    change x i - r ≤ _ at hp
    linarith [eval_point x y p]
  rcases le_total 0 (x i) with h'|h'
  · exact (opposite x y i h' h).trans (le_add_of_nonneg_right he)
  · obtain ⟨r,h1,h2⟩ := hx i
    rw [abs_of_nonpos h'] at h1 h2
    obtain ⟨p,_,_,hp⟩ := hit y x i false r h1
    change -y i - r ≤ _ at hp
    have h3 := eval_point y x p
    rw [dist_comm] at h3
    linarith

lemma lower_mesh (x y : X) {ε : ℝ} (he : 0 ≤ ε) (hx : Mesh x ε) (hy : Mesh y ε) :
    dist x y ≤ 3 * dist (embed x) (embed y) + ε := by
  apply dist_le (by positivity)
  intro i
  have hh := lower_coord y x he hy hx i
  rw [dist_comm] at hh
  exact abs_sub_le_iff.mpr ⟨lower_coord x y he hx hy i,hh⟩

lemma mesh_one (x : X) : Mesh x 1 := fun i =>
  ⟨⌈|x i|⌉₊,Nat.le_ceil _,(Nat.ceil_lt_add_one (abs_nonneg _)).le⟩

theorem lower (x y : X) : dist x y ≤ 3 * dist (embed x) (embed y) + 1 :=
  lower_mesh x y zero_le_one (mesh_one x) (mesh_one y)

end Bidual

