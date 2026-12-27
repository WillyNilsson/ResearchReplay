import Cube.Chamber

/-! Maximal tie sets and rays of a pointed chamber. -/

namespace Cube

open Finset Submodule
open scoped Classical

noncomputable section

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [DecidableEq E]

/-- A ray normal to a hyperplane spanned by the arrangement. -/
structure Ray (V B : Finset E) (h : Form E) : Prop where
  tie : B = ties V h
  outside : ∃ x ∈ V, x ∉ B
  span_insert : ∀ x ∈ V, x ∉ B → span ℝ (↑(insert x B) : Set E) = ⊤

variable {V S B : Finset E} {h g : Form E}

theorem Ray.subset (hh : Ray V B h) : B ⊆ V := by
  rw [hh.tie]
  exact filter_subset _ _

theorem Ray.of_mem (hh : Ray V B h) {x : E} (hx : x ∈ B) : h x = 0 :=
  (mem_ties.mp (hh.tie ▸ hx)).2

theorem Ray.of_outside (hh : Ray V B h) {x : E} (hx : x ∈ V) (hn : x ∉ B) : h x ≠ 0 :=
  fun hz => hn (hh.tie.symm ▸ mem_ties.mpr ⟨hx, hz⟩)

/-- Perturbing inside the existing face until an additional inequality is tight. -/
theorem grow_ties (hh : touches V S h) (hg : ∀ x ∈ ties V h, g x = 0)
    (hp : ∃ x ∈ V, h x ≠ 0 ∧ g x = 0)
    (hn : ∃ y ∈ V, side S g y < 0) :
    ∃ k : Form E, k ≠ 0 ∧ touches V S k ∧ ties V h ⊂ ties V k := by
  let D := V.filter (fun y => side S g y < 0)
  have hd : D.Nonempty := by
    obtain ⟨y, hy, hyp⟩ := hn
    exact ⟨y, mem_filter.mpr ⟨hy, hyp⟩⟩
  let r (y : E) := side S h y / -side S g y
  obtain ⟨y, hy, hm⟩ := D.exists_min_image r hd
  obtain ⟨hyv, hyn⟩ := mem_filter.mp hy
  have hr : 0 ≤ r y := div_nonneg (hh y hyv) (neg_nonneg.mpr hyn.le)
  let k := h + r y • g
  have hk : k ≠ 0 := by
    obtain ⟨x, _, hxh, hxg⟩ := hp
    intro he
    have := DFunLike.congr_fun he x
    simp [k, hxh, hxg] at this
  have htk : touches V S k := by
    intro z hz
    rw [show k = _ from rfl, side_comb]
    by_cases hz' : side S g z < 0
    · have hle : r y * -side S g z ≤ side S h z :=
        (le_div_iff₀ (neg_pos.mpr hz')).mp (hm z (mem_filter.mpr ⟨hz, hz'⟩))
      linarith
    · exact add_nonneg (hh z hz) (mul_nonneg hr (not_lt.mp hz'))
  refine ⟨k, hk, htk, ?_, ?_⟩
  · intro x hx
    obtain ⟨hxv, hxh⟩ := mem_ties.mp hx
    exact mem_ties.mpr ⟨hxv, by simp [k, hg x hx, hxh]⟩
  · have hyk : y ∈ ties V k := by
      refine mem_ties.mpr ⟨hyv, (side_zero (S := S)).mp ?_⟩
      change side S (h + r y • g) y = 0
      rw [side_comb]
      have he : r y * -side S g y = side S h y :=
        div_mul_cancel₀ _ (neg_ne_zero.mpr hyn.ne)
      linarith
    intro hsub
    exact hyn.ne (side_zero.mpr (hg y (hsub hyk)))

theorem maximal_is_ray (hV : span ℝ (V : Set E) = ⊤)
    (hh : h ≠ 0) (ht : touches V S h)
    (hm : ∀ k : Form E, k ≠ 0 → touches V S k → (ties V k).card ≤ (ties V h).card) :
    Ray V (ties V h) h := by
  refine ⟨rfl, ?_, ?_⟩
  · obtain ⟨x, hx, hn⟩ := detects hV hh
    exact ⟨x, hx, fun he => hn (mem_ties.mp he).2⟩
  intro x hx hxn
  by_contra he
  let A := insert x (ties V h)
  obtain ⟨g, hg, hk⟩ := (span ℝ (A : Set E)).exists_le_ker_of_lt_top (lt_top_iff_ne_top.mpr he)
  have hv (z : E) (hz : z ∈ A) : g z = 0 := hk (subset_span (show z ∈ (A : Set E) from hz))
  have hgx : g x = 0 := hv x (mem_insert_self _ _)
  have hhx : h x ≠ 0 := fun hzero => hxn (mem_ties.mpr ⟨hx, hzero⟩)
  have hgt (z : E) (hz : z ∈ ties V h) : g z = 0 := hv z (mem_insert_of_mem hz)
  obtain ⟨y, hy, hyn⟩ := detects hV hg
  have hy' : side S g y ≠ 0 := mt side_zero.mp hyn
  rcases hy'.lt_or_gt with hneg | hpos
  · obtain ⟨k, hk', htk, hlt⟩ :=
      grow_ties ht hgt ⟨x, hx, hhx, hgx⟩ ⟨y, hy, hneg⟩
    exact (card_lt_card hlt).not_ge (hm k hk' htk)
  · obtain ⟨k, hk', htk, hlt⟩ := grow_ties (g := -g) ht
      (fun z hz => by simp [hgt z hz]) ⟨x, hx, hhx, by simp [hgx]⟩
      ⟨y, hy, by rw [side_neg]; exact neg_neg_of_pos hpos⟩
    exact (card_lt_card hlt).not_ge (hm k hk' htk)

/-- Every nonzero compatible form can be replaced by an extreme ray
meeting at least as many arrangement hyperplanes. -/
theorem more_ties (hV : span ℝ (V : Set E) = ⊤) (hh : h ≠ 0) (ht : touches V S h) :
    ∃ k : Form E, Ray V (ties V k) k ∧ touches V S k ∧
      (ties V h).card ≤ (ties V k).card := by
  let C := V.powerset.filter (fun B => ∃ k : Form E, k ≠ 0 ∧ touches V S k ∧ ties V k = B)
  have hm (k : Form E) (hk : k ≠ 0) (htk : touches V S k) : ties V k ∈ C :=
    mem_filter.mpr ⟨mem_powerset.mpr (filter_subset _ V), k, hk, htk, rfl⟩
  obtain ⟨B, hB, hmax⟩ := C.exists_max_image card ⟨_, hm h hh ht⟩
  obtain ⟨k, hk, htk, rfl⟩ := (mem_filter.mp hB).2
  exact ⟨k, maximal_is_ray hV hk htk (fun g hg htg => hmax _ (hm g hg htg)),
    htk, hmax _ (hm h hh ht)⟩

theorem Ray.proportional (hh : Ray V B h) (hg : Ray V B g) :
    ∃ c : ℝ, c ≠ 0 ∧ g = c • h := by
  obtain ⟨x, hx, hn⟩ := hh.outside
  have hhx := hh.of_outside hx hn
  have hgx := hg.of_outside hx hn
  let c := g x / h x
  refine ⟨c, div_ne_zero hgx hhx, sub_eq_zero.mp ?_⟩
  apply vanishes (hh.span_insert x hx hn)
  intro z hz
  rcases mem_insert.mp hz with rfl | hz
  · simp [c, div_mul_cancel₀ _ hhx]
  · simp [hh.of_mem hz, hg.of_mem hz]

theorem Ray.orientation (hh : Ray V B h) (hg : Ray V B g) (ht : touches V S g) :
    touches V S h ∨ touches V S (-h) := by
  obtain ⟨c, hc, rfl⟩ := hh.proportional hg
  have hpos (x : E) (hx : x ∈ V) : 0 ≤ c * side S h x := by
    simpa [side, mul_ite] using ht x hx
  rcases hc.lt_or_gt with hn | hp
  · right
    intro x hx
    rw [side_neg, neg_nonneg]
    exact nonpos_of_mul_nonneg_right (hpos x hx) hn
  · left
    exact fun x hx => nonneg_of_mul_nonneg_right (hpos x hx) hp

def incident (V B : Finset E) : Finset (Finset E) :=
  (chambers V).filter fun S => ∃ k : Form E, Ray V B k ∧ touches V S k

theorem Ray.incidence (hh : Ray V B h) :
    (incident V B).card ≤ 2 * (chambers B).card := by
  have hsub : incident V B ⊆ touching V h ∪ touching V (-h) := by
    intro S hs
    obtain ⟨hs, k, hk, ht⟩ := mem_filter.mp hs
    rcases hh.orientation hk ht with ht | ht
    · exact mem_union_left _ (mem_touching.mpr ⟨hs, ht⟩)
    · exact mem_union_right _ (mem_touching.mpr ⟨hs, ht⟩)
  have he : ties V (-h) = ties V h := by ext x; simp
  refine (card_le_card hsub).trans ((card_union_le _ _).trans ?_)
  rw [two_mul, hh.tie]
  exact Nat.add_le_add (touching_count V h) (he ▸ touching_count V (-h))

end
end Cube
