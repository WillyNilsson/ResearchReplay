import Layers.Obstruction
import Kalton.Diagonal

/-!
Sharp estimates for a single bounded level. Both independent marginals
are the same, which improves the reflexive constant from three to two.
-/
noncomputable section
open Set Filter
namespace Layers

abbrev Level (k : ℕ) := {v : Vertex // v.val.length = k}

variable {k : ℕ}

theorem level_nonempty (k : ℕ) : Nonempty (Level k) := by
  obtain ⟨x,hx⟩ := (typical k 0).exists
  exact ⟨⟨⟨x,hx.valid⟩,hx.len⟩⟩

theorem level_le (x y : Level k) : dist x y ≤ (k : ℝ) :=
  Nat.cast_le.mpr (gap_same x.property y.property)

theorem level_sep {x y : Level k} (hn : x ≠ y) : (1 : ℝ) ≤ dist x y := by
  change 1 ≤ (gap x.val.val y.val.val : ℝ)
  have he : gap x.val.val y.val.val ≠ 0 :=
    fun h => hn (Subtype.ext (Subtype.ext ((fits_gap _ _).zero h)))
  exact_mod_cast (show 1 ≤ gap x.val.val y.val.val by omega)

open scoped Classical in
def sample (k : ℕ) (x : ArrayOfWords) : Level k :=
  if h : Block k 0 x then ⟨⟨x,h.valid⟩,h.len⟩ else (level_nonempty k).some

theorem sample_eq {x : ArrayOfWords} (hx : Block k 0 x) : (sample k x).val.val = x := by
  simp [sample,hx]

theorem sample_dist {x y : ArrayOfWords} (hx : Block k 0 x) (hy : Block k 0 y) :
    dist (sample k x) (sample k y) = (gap x y : ℝ) := by
  change (gap (sample k x).val.val (sample k y).val.val : ℝ) = _
  rw [sample_eq hx,sample_eq hy]

theorem samples_far (k : ℕ) :
    ∀ᶠ x in levels k, ∀ᶠ y in levels k, dist (sample k x) (sample k y) = (k : ℝ) :=
  (separated k).mono fun _ hx => hx.mono fun _ hy => by
    rw [sample_dist hy.1 hy.2.1,hy.2.2]

theorem sample_bound (D : Kernel) (hs : Kalton.StableU D)
    (hc : ∀ i j, D i j = D j i) {M : ℝ} (hb : ∀ i j, D i j ∈ Icc 0 M)
    {r : ℝ} (hr : ∀ x y, dist (sample k x) (sample k y) ≤ 1 → D x y ≤ r) :
    Below D (levels k) (levels k) r := by
  have hw : Switch D := by
    intro F G c h s he
    obtain ⟨t, ht, ht'⟩ := exists_between he
    have hh := hs.swap_countable (u := id) (v := id) hb (h t ht) ht'
    exact hh.mono fun y hy => hy.mono fun x hx => (hc y x).trans_lt hx
  apply (aligned k 0).bound hw
  intro x y he
  apply hr
  rw [sample_dist he.block1 he.block2]
  exact_mod_cast he.near

theorem stable_level {Y : Type*} [MetricSpace Y]
    (hd : Kalton.StableU (dist : Y → Y → ℝ)) (f : Level k → Y)
    {M L : ℝ} (hb : ∀ x y, dist (f x) (f y) ≤ M)
    (hL : ∀ x y, dist x y ≤ 1 → dist (f x) (f y) ≤ L)
    {s : ℝ} (hs : L < s) : ∃ x y, dist x y = (k : ℝ) ∧ dist (f x) (f y) < s := by
  let g := f ∘ sample k
  let D : Kernel := fun x y => dist (g x) (g y)
  have hD : Kalton.StableU D := fun X Z => hd (g ∘ X) (g ∘ Z)
  have bl := sample_bound (k := k) D hD (fun _ _ => dist_comm _ _)
    (M := M) (fun _ _ => ⟨dist_nonneg,hb _ _⟩)
    (r := L) (fun _ _ h => hL _ _ h)
  obtain ⟨x,hx,he⟩ := ((bl s hs).and (samples_far k)).exists
  obtain ⟨y,hxy,hy⟩ := (hx.and he).exists
  exact ⟨sample k x,sample k y,hy,hxy⟩

theorem reflexive_level {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hr : Kalton.ReflexiveSpace E) (f : Level k → E)
    {M L : ℝ} (hb : ∀ x y, dist (f x) (f y) ≤ M)
    (hL : ∀ x y, dist x y ≤ 1 → dist (f x) (f y) ≤ L)
    {s : ℝ} (hs : 2*L < s) : ∃ x y, dist x y = (k : ℝ) ∧ dist (f x) (f y) < s := by
  let g := f ∘ sample k
  have hg : Kalton.NormBounded g := by
    have hm := (dist_nonneg.trans (hb (sample k []) (sample k [])))
    refine ⟨M + ‖g []‖ + 1, by positivity, fun i => ?_⟩
    have hi : dist (g i) (g []) ≤ M := hb _ _
    have h := dist_triangle (g i) (g []) 0
    rw [dist_zero_right,dist_zero_right] at h
    linarith
  obtain ⟨D,hd,hc,he,ha⟩ := Kalton.diagonal_restriction hr g hg
  have hdg (i j) : D i j ≤ dist (g i) (g j) := by
    rw [dist_eq_norm]
    exact (he i j).2
  have bl := sample_bound (k := k) D hd hc (M := M)
    (fun i j => ⟨(by positivity : 0 ≤ ‖g i - g j‖ / 3).trans (he i j).1,
      (hdg i j).trans (hb _ _)⟩)
    (r := L) (fun i j h => (hdg i j).trans (hL _ _ h))
  have small := ha (levels k) ((s+2*L)/4) s (bl _ (by linarith)) (by linarith)
  obtain ⟨x,hx,he'⟩ := (small.and (samples_far k)).exists
  obtain ⟨y,hxy,hy⟩ := (hx.and he').exists
  exact ⟨sample k x,sample k y,hy,hxy⟩

end Layers
