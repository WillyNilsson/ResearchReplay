import Contour.Windows
import Contour.Witness
import Contour.Counting

/-!
# The diagonal group

The set Y specifies retained dyadic levels. At omitted levels both
generators are the identity. An integer coordinate records height.
-/

noncomputable section
open Classical

namespace Contour
open scoped Pointwise in
def enlargeSet {G : Type} [Group G] (T W : G) (A : Finset G) (r : ℕ) :=
  A * ball T W r

namespace Diagonal
open Device

def width (j : ℕ) := 2^(j+1)

theorem width_pos (j : ℕ) : 0 < width j := by unfold width; positivity

theorem width_gt (j : ℕ) : j < width j := by
  induction j with
  | zero => decide +revert
  | succ j ih =>
    have : width (j+1) = width j * 2 := pow_succ _ _
    omega

variable (Y : Set ℕ) (M : ℕ → ℕ)

abbrev Block (j : ℕ) := Level (width j) (M j)
abbrev Ambient := Multiplicative ℤ × ((j : ℕ) → Block M j)
abbrev Prefix (J : ℕ) := (j : Fin (J+1)) → Block M j.val
abbrev Tail (J : ℕ) := Multiplicative ℤ × ((j : {j : ℕ // J < j}) → Block M j.val)

instance width_ne (j : ℕ) : NeZero (width j) := ⟨(width_pos j).ne'⟩

def shift : Ambient M :=
  (Multiplicative.ofAdd 1, fun j ↦ if j ∈ Y then T (width j) (M j) else 1)

def toggle : Ambient M :=
  (1, fun j ↦ if j ∈ Y then W (width j) (M j) else 1)

def subgroup : Subgroup (Ambient M) :=
  Subgroup.closure {shift Y M,toggle Y M}

abbrev Carrier := ↥(subgroup Y M)

def a : Carrier Y M := ⟨shift Y M,Subgroup.subset_closure (by simp)⟩
def b : Carrier Y M := ⟨toggle Y M,Subgroup.subset_closure (by simp)⟩

theorem generated : Subgroup.closure ({a Y M,b Y M} : Set (Carrier Y M)) = ⊤ := by
  apply top_unique
  intro g _
  let f := (subgroup Y M).subtype
  have hx : g.val ∈ (Subgroup.closure ({a Y M,b Y M} : Set (Carrier Y M))).map f := by
    rw [MonoidHom.map_closure, Set.image_insert_eq, Set.image_singleton]
    exact g.property
  obtain ⟨x,hx,hx'⟩ := hx
  have he : x = g := Subtype.ext hx'
  exact he ▸ hx

def height : Height (a Y M) (b Y M) where
  hom := (MonoidHom.fst _ _).comp (subgroup Y M).subtype
  shift := rfl
  lamp := rfl

def proj (j : ℕ) : Carrier Y M →* Block M j where
  toFun x := x.val.2 j
  map_one' := rfl
  map_mul' _ _ := rfl

def beginMap (J : ℕ) : Carrier Y M →* Prefix M J where
  toFun x j := x.val.2 j.val
  map_one' := rfl
  map_mul' _ _ := rfl

def endMap (J : ℕ) : Carrier Y M →* Tail M J where
  toFun x := (x.val.1,fun j ↦ x.val.2 j.val)
  map_one' := rfl
  map_mul' _ _ := rfl

theorem joint (J : ℕ) (x y : Carrier Y M)
    (hp : beginMap Y M J x = beginMap Y M J y)
    (hf : endMap Y M J x = endMap Y M J y) : x = y := by
  apply Subtype.ext
  apply Prod.ext
  · have h := congrArg Prod.fst hf
    exact h
  funext j
  by_cases hj : J < j
  · exact congrFun (congrArg Prod.snd hf) ⟨j,hj⟩
  exact congrFun hp ⟨j,by omega⟩

theorem proj_a {j : ℕ} (hj : j ∈ Y) : proj Y M j (a Y M) = T (width j) (M j) :=
  if_pos hj

theorem proj_b {j : ℕ} (hj : j ∈ Y) : proj Y M j (b Y M) = W (width j) (M j) :=
  if_pos hj

theorem proj_a_off {j : ℕ} (hj : j ∉ Y) : proj Y M j (a Y M) = 1 :=
  if_neg hj

theorem proj_b_off {j : ℕ} (hj : j ∉ Y) : proj Y M j (b Y M) = 1 :=
  if_neg hj

theorem four : (b Y M)^4 = 1 := by
  apply Subtype.ext
  apply Prod.ext
  · change (1 : Multiplicative ℤ)^4 = 1
    rw [one_pow]
  funext j
  change proj Y M j (b Y M ^ 4) = 1
  rw [map_pow]
  by_cases hj : j ∈ Y
  · rw [proj_b Y M hj,W_four]
  rw [proj_b_off Y M hj,one_pow]

private theorem commutes_at (j R : ℕ) (hn : j ∈ Y → 2*R < width j) :
    commuteIn (proj Y M j (a Y M)) (proj Y M j (b Y M)) R := by
  by_cases hj : j ∈ Y
  · rw [proj_a Y M hj,proj_b Y M hj]
    exact Device.commutes _ _ (hn hj)
  rw [proj_a_off Y M hj,proj_b_off Y M hj]
  intro i l _ _
  simp [sw,Commute]

theorem commutes_tail (J R : ℕ) (hn : ∀ j ∈ Y, J < j → 2*R < width j) :
    commuteIn (endMap Y M J (a Y M)) (endMap Y M J (b Y M)) R := by
  intro i l hi hl
  change _ * _ = _ * _
  simp only [←map_sw,←map_mul]
  let u := sw (a Y M) (b Y M) i
  let v := sw (a Y M) (b Y M) l
  apply Prod.ext
  · change (height Y M).hom (u*v) = (height Y M).hom (v*u)
    rw [map_mul,map_mul,mul_comm]
  funext j
  change proj Y M j.val (u*v) = proj Y M j.val (v*u)
  dsimp only [u,v]
  rw [map_mul,map_mul,map_sw,map_sw]
  exact commutes_at Y M j.val R (fun hj ↦ hn _ hj j.property) i l hi hl

theorem finite (R : ℕ) : Finite (window (a Y M) (b Y M) R) := by
  let J := 2*R
  apply finite_window (beginMap Y M J) (endMap Y M J) (joint Y M J) (four Y M)
  exact commutes_tail Y M J R (fun j _ hj ↦ hj.trans (width_gt j))

theorem dimension_one (r : ℕ) (hr : 0 < r) :
    (∃ D, Colors (a Y M) (b Y M) 2 r D) ∧ (∀ D, ¬Colors (a Y M) (b Y M) 1 r D) := by
  have hf : (window (a Y M) (b Y M) (2*r) : Set (Carrier Y M)).Finite :=
    Set.finite_coe_iff.mp (finite Y M (2*r))
  obtain ⟨s,hs⟩ := finite_bound (generated Y M) hf
  exact ⟨⟨_,(height Y M).two_colors hr hs⟩, (height Y M).unbounded hr⟩

theorem good {r J : ℕ} (hr : 2 ≤ r) (hb : Difference.threshold (Prefix M J) ≤ r)
    (hn : ∀ j ∈ Y, J < j → 4*r < width j) :
    Colors (a Y M) (b Y M) 2 r (24*r) := by
  rw [show 24*r = 23*r+r by omega]
  apply (height Y M).two_colors (by omega)
  intro x hx
  exact window_linear (beginMap Y M J) (endMap Y M J) (joint Y M J) (four Y M)
    (commutes_tail Y M J (2*r) (by intro j hj hj'; have := hn _ hj hj'; omega)) hb hr hx

theorem girth {j : ℕ} (hj : j ∈ Y) :
    Girth (fun p : Word (width j) ↦ key (a Y M) (b Y M) p) (M j) :=
  key_girth _ _ (proj Y M j) (proj_a Y M hj) (proj_b Y M hj)

theorem card_word (n : ℕ) : Fintype.card (Word n) = 2^n := by
  simp [Word]

theorem lower {r q D j : ℕ} (hj : j ∈ Y)
    (hr : 20 * width j ≤ r) (hm : (2^(width j)+1)*5^D ≤ M j)
    (hc : Colors (a Y M) (b Y M) q r D) : 2^(width j) ≤ q := by
  letI := finite Y M (2*width j)
  rw [← card_word]
  refine (girth Y M hj).lower (fun p ↦ key_double _ _ p (four Y M))
    (fun p ↦ key_cost _ _ p (width_pos j)) (by omega)
    (window (a Y M) (b Y M) (2*width j)) (fun p ↦ key_mem _ _ p) ?_ hc
  rwa [card_word]

open scoped Pointwise in
theorem growth {s j : ℕ} (hj : j ∈ Y)
    (hs : 10 * width j ≤ s) (A : Finset (Carrier Y M)) (ha : A.Nonempty)
    (hm : (2^(width j)+1)*A.card ≤ M j) :
    (2^(width j)-1)*A.card < (enlargeSet (a Y M) (b Y M) A s).card := by
  rw [← card_word]
  refine (girth Y M hj).growth (fun p ↦ key_double _ _ p (four Y M))
    (fun p ↦ enlarge hs (key_cost _ _ p (width_pos j))) ha ?_
  rwa [card_word]

end Diagonal
end Contour
