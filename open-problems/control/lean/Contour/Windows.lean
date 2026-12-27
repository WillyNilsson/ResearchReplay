import Contour.Ordering

/-!
# Finite prefixes and commuting tails

In a finite prefix, all the possible differences between a switch word
and its ordered form have bounded representatives. The representatives
are themselves differences of this kind. Thus they vanish on a tail
with a sufficiently long commuting window.
-/

noncomputable section
open Classical

namespace Contour
variable {G P H : Type} [Group G] [Group P] [Group H]
variable {T W : G} {b : ℕ}

theorem finite_window (p : G →* P) [Finite P] (f : G →* H)
    (hj : ∀ x y, p x = p y → f x = f y → x = y)
    (h4 : W^4 = 1) (hc : commuteIn (f T) (f W) b) :
    Finite (window T W b) := by
  have ha (x : window T W b) :
      ∃ y : ↥(ball T W (10*b+3)), f x.val = f y.val := by
    obtain ⟨w, hw, hx⟩ := window_word T W h4 x.property
    obtain ⟨e, he, hn⟩ := order_word hw
    refine ⟨⟨sorted T W b e,sorted_cost T W b he⟩, ?_⟩
    change f x.val = f (sorted T W b e)
    rw [←hx,map_eval,map_sorted]
    exact hn _ _ (by rw [← map_pow,h4,map_one]) hc
  choose g hg using ha
  apply Finite.of_injective (fun x : window T W b ↦ (p x.val, g x))
  intro x y he
  obtain ⟨hp,hg'⟩ := Prod.mk.inj he
  exact Subtype.ext (hj _ _ hp (by rw [hg x,hg y,hg']))

/-- The data for a word divided by its universal ordered representative. -/
structure Difference where
  width : ℕ
  word : List ℤ
  powers : ℤ → ℕ
  short : atMost width word
  small : ∀ i, powers i ≤ 3
  normal : normalForm width word powers

namespace Difference

def cost (d : Difference) :=
  d.word.length * (2*d.width+1) + (10*d.width+3)

def value (d : Difference) (T W : G) :=
  eval T W d.word * (sorted T W d.width d.powers)⁻¹

theorem mem (d : Difference) (T W : G) :
    d.value T W ∈ ball T W d.cost :=
  mem_product (eval_cost _ _ d.short) (mem_inverse (sorted_cost _ _ _ d.small))

@[simp] theorem map (d : Difference) (f : G →* H) :
    f (d.value T W) = d.value (f T) (f W) := by
  simp only [value,map_mul,map_inv,map_eval,map_sorted]

theorem vanish (d : Difference) (h4 : W^4 = 1) (hc : commuteIn T W b)
    (h : d.width ≤ b) : d.value T W = 1 := by
  have hc' : commuteIn T W d.width :=
    fun i j hi hj ↦ hc i j (hi.trans h) (hj.trans h)
  rw [value, d.normal _ _ h4 hc', mul_inv_cancel]

/-- Every residual value for any two elements of the finite prefix group
admits a representative with uniformly bounded support and cost. -/
theorem prefix_bound (P : Type) [Group P] [Finite P] :
    ∃ B : ℕ, ∀ T W : P, ∀ d : Difference,
      ∃ d' : Difference, d'.value T W = d.value T W ∧ d'.cost ≤ B ∧ d'.width ≤ B := by
  let S := {t : P × P × P // ∃ d : Difference, d.value t.1 t.2.1 = t.2.2}
  letI := Fintype.ofFinite S
  let rep (x : S) := x.property.choose
  let cost' (x : S) := (rep x).cost + (rep x).width
  refine ⟨Finset.univ.sup cost', ?_⟩
  intro T W d
  let x : S := ⟨(T,W,d.value T W),d,rfl⟩
  have hb : (rep x).cost + (rep x).width ≤ Finset.univ.sup cost' :=
    Finset.le_sup (f := cost') (Finset.mem_univ x)
  exact ⟨rep x,x.property.choose_spec,by omega,by omega⟩

def threshold (P : Type) [Group P] [Finite P] : ℕ := (prefix_bound P).choose

end Difference

theorem window_linear (p : G →* P) [Finite P] (f : G →* H)
    (hj : ∀ x y, p x = p y → f x = f y → x = y)
    (h4 : W^4 = 1) {r : ℕ} (hc : commuteIn (f T) (f W) (2*r))
    (hr : Difference.threshold P ≤ r) (hr' : 2 ≤ r)
    {x : G} (hx : x ∈ window T W (2*r)) : x ∈ ball T W (23*r) := by
  obtain ⟨w,hw,rfl⟩ := window_word T W h4 hx
  obtain ⟨e,he,hn⟩ := order_word hw
  let d : Difference := ⟨2*r,w,e,hw,he,hn⟩
  obtain ⟨d',hd',hs',hb'⟩ := (Difference.prefix_bound P).choose_spec (p T) (p W) d
  have eq : d'.value T W = d.value T W := by
    apply hj
    · simpa only [Difference.map] using hd'
    have h4' : (f W)^4 = 1 := by rw [← map_pow, h4, map_one]
    rw [Difference.map,Difference.map,d.vanish h4' hc le_rfl]
    exact d'.vanish h4' hc (hb'.trans (hr.trans (by omega)))
  have hds := enlarge (hs'.trans hr) (d'.mem T W)
  rw [eq] at hds
  have h := mem_product hds (sorted_cost T W (2*r) he)
  change eval T W w * (sorted T W (2*r) e)⁻¹ * sorted T W (2*r) e ∈ _ at h
  rw [inv_mul_cancel_right] at h
  exact enlarge (by omega) h

end Contour
