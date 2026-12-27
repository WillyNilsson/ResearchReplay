import Layers.Schedule
import Kalton.Commutation
import Kalton.Restriction

/-!
# Quantitative obstruction to coarse embedding

A stable kernel bounded on bounded sets cannot separate all pairs at
distance k by more than it separates pairs at distance one. For maps to
arbitrary reflexive spaces, countable restriction gives a factor of three.
-/
noncomputable section
open Set Filter
namespace Layers

open scoped Classical in
def clip (k : ℕ) (x : ArrayOfWords) : Vertex :=
  if h : Block k 0 x then ⟨x,h.valid⟩ else default

theorem clip_eq {k : ℕ} {x : ArrayOfWords} (h : Block k 0 x) : (clip k x).val = x := by
  simp [clip,h]

theorem clip_length (k : ℕ) (x : ArrayOfWords) : (clip k x).val.length ≤ k := by
  unfold clip
  split
  · next h => exact h.len.le
  · exact Nat.zero_le _

theorem clip_dist (k : ℕ) (x y : ArrayOfWords) :
    dist (clip k x) (clip k y) ≤ ((2*k+1 : ℕ) : ℝ) := by
  rw [dist_eq, Nat.cast_le]
  have := clip_length k x
  have := clip_length k y
  exact gap_le.mpr (fits_big (by omega) (by omega) (by omega) (by omega))

def BoundedOnBalls (D : Vertex → Vertex → ℝ) : Prop :=
  ∀ R : ℝ, ∃ M : ℝ, ∀ x y, dist x y ≤ R → D x y ≤ M

theorem small_far {D : Vertex → Vertex → ℝ} (hd : Kalton.StableU D)
    (hc : ∀ i j, D i j = D j i) (hp : ∀ i j, 0 ≤ D i j) (hb : BoundedOnBalls D)
    {r : ℝ} (hr : ∀ x y, dist x y ≤ 1 → D x y ≤ r) (k : ℕ) :
    ∀ s > r, ∃ x y, dist x y = (k : ℝ) ∧ D x y < s := by
  obtain ⟨M, hM⟩ := hb ((2*k+1 : ℕ) : ℝ)
  let f := clip k
  have hB (x y) : D (f x) (f y) ∈ Icc 0 M := ⟨hp _ _,hM _ _ (clip_dist k x y)⟩
  have hs : Switch (fun x y ↦ D (f x) (f y)) := by
    intro F G c h s he
    obtain ⟨t, ht, ht'⟩ := exists_between he
    have hh := hd.swap_countable (u := f) (v := f) hB (h t ht) ht'
    exact hh.mono fun y hy ↦ hy.mono fun x hx ↦ (hc (f y) (f x)).trans_lt hx
  have h1 (x y) (hx : Block k 0 x) (hy : Block k 0 y) (h : gap x y ≤ 1) :
      D (f x) (f y) ≤ r := by
    apply hr
    rw [dist_eq, clip_eq hx, clip_eq hy]
    exact_mod_cast h
  intro s ht
  obtain ⟨x,y,hx,hy,hg,hd'⟩ := dichotomy k hs h1 s ht
  refine ⟨f x, f y, ?_,hd'⟩
  rw [dist_eq, clip_eq hx, clip_eq hy,hg]

variable {Y : Type*} [MetricSpace Y]

def Bornologous (f : Vertex → Y) : Prop :=
  BoundedOnBalls (fun x y ↦ dist (f x) (f y))

def Expanding (f : Vertex → Y) : Prop :=
  ∀ R : ℝ, ∃ S : ℝ, ∀ x y, S ≤ dist x y → R ≤ dist (f x) (f y)

def CoarseEmbedding (f : Vertex → Y) : Prop := Bornologous f ∧ Expanding f

theorem no_stable (hd : Kalton.StableU (dist : Y → Y → ℝ)) (f : Vertex → Y) :
    ¬CoarseEmbedding f := by
  rintro ⟨hb,he⟩
  let D := fun x y ↦ dist (f x) (f y)
  have hh : Kalton.StableU D := fun X Z ↦ hd (f ∘ X) (f ∘ Z)
  obtain ⟨r, hr⟩ := hb 1
  obtain ⟨s, hs⟩ := he (r+1)
  obtain ⟨k, hk⟩ := exists_nat_gt s
  obtain ⟨x,y,hk',hxy⟩ := small_far hh (fun _ _ ↦ dist_comm _ _)
    (fun _ _ ↦ dist_nonneg) hb hr k (r+1) (by linarith)
  exact hxy.not_ge (hs x y (hk'.symm ▸ hk.le))

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem reflexive_bound (hr : Kalton.ReflexiveSpace E) (f : Vertex → E)
    (hb : Bornologous f) {L : ℝ} (hL : ∀ x y, dist x y ≤ 1 → dist (f x) (f y) ≤ L)
    (k : ℕ) {s : ℝ} (hs : 3*L < s) :
    ∃ x y, dist x y = (k : ℝ) ∧ dist (f x) (f y) < s := by
  obtain ⟨D,hd,hc,he⟩ := Kalton.countable_restriction hr f
  have hp (x y) : 0 ≤ D x y := (by positivity : 0 ≤ ‖f x - f y‖ / 3).trans (he x y).1
  have hD (x y) : D x y ≤ dist (f x) (f y) := by
    rw [dist_eq_norm]
    exact (he x y).2
  have hB : BoundedOnBalls D := by
    intro R
    obtain ⟨M,hM⟩ := hb R
    exact ⟨M, fun x y h ↦ (hD x y).trans (hM x y h)⟩
  have h₁ (x y) (h : dist x y ≤ 1) := (hD x y).trans (hL x y h)
  obtain ⟨x,y,hk,hxy⟩ := small_far hd hc hp hB h₁ k (s/3) (by linarith)
  refine ⟨x,y,hk,?_⟩
  rw [dist_eq_norm]
  linarith [(he x y).1]

theorem no_reflexive (hr : Kalton.ReflexiveSpace E) (f : Vertex → E) :
    ¬CoarseEmbedding f := by
  rintro ⟨hb,he⟩
  obtain ⟨L,hL⟩ := hb 1
  obtain ⟨s,hs⟩ := he (3*L+1)
  obtain ⟨k,hk⟩ := exists_nat_gt s
  obtain ⟨x,y,hk',hxy⟩ := reflexive_bound hr f hb hL k (s := 3*L+1) (by linarith)
  exact hxy.not_ge (hs x y (hk'.symm ▸ hk.le))

end Layers
