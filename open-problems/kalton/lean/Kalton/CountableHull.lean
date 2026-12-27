import Kalton.Bands

/-!
# Hulls under one binary and countably many unary operations

The closure used here is algebraic. Each term involves only finitely
many parameters, including when the initial set is uncountable.
-/
noncomputable section
open Set Cardinal
namespace Kalton.Terms

universe u

variable {W : Type u} [Add W] (T : ℕ → W → W)

def stage (s : Set W) : ℕ → Set W
  | 0 => s
  | n+1 => stage s n ∪ image2 (· + ·) (stage s n) (stage s n) ∪
      ⋃ k, (T k) '' stage s n

def hull (s : Set W) : Set W := ⋃ n, stage T s n

variable {T} {s t : Set W}

theorem mem_hull {x : W} (hx : x ∈ s) : x ∈ hull T s := mem_iUnion.mpr ⟨0,hx⟩

theorem stage_mono {n m : ℕ} (h : n ≤ m) : stage T s n ⊆ stage T s m := by
  apply monotone_nat_of_le_succ (f := stage T s) _ h
  intro i x hx
  rw [stage]
  exact Or.inl (Or.inl hx)

theorem hull_add {x y : W} (hx : x ∈ hull T s) (hy : y ∈ hull T s) :
    x + y ∈ hull T s := by
  obtain ⟨n,hn⟩ := mem_iUnion.mp hx
  obtain ⟨m,hm⟩ := mem_iUnion.mp hy
  refine mem_iUnion.mpr ⟨max n m + 1,?_⟩
  rw [stage]
  exact Or.inl (Or.inr (mem_image2.mpr ⟨x,stage_mono (le_max_left n m) hn,
    y,stage_mono (le_max_right n m) hm,rfl⟩))

theorem hull_app {x : W} (hx : x ∈ hull T s) (k : ℕ) : T k x ∈ hull T s := by
  obtain ⟨n,hn⟩ := mem_iUnion.mp hx
  refine mem_iUnion.mpr ⟨n+1,?_⟩
  rw [stage]
  exact Or.inr (mem_iUnion.mpr ⟨k,mem_image_of_mem _ hn⟩)

theorem hull_induct {q : W → Prop} (seed : ∀ x ∈ s, q x)
    (plus : ∀ x y, q x → q y → q (x+y)) (un : ∀ k x, q x → q (T k x)) :
    ∀ x ∈ hull T s, q x := by
  intro x hx
  obtain ⟨n,hn⟩ := mem_iUnion.mp hx
  clear hx
  induction n generalizing x with
  | zero => exact seed x hn
  | succ n ih =>
    rw [stage] at hn
    rcases hn with (h|h)|h
    · exact ih x h
    · obtain ⟨a,ha,b,hb,rfl⟩ := mem_image2.mp h
      exact plus a b (ih _ ha) (ih _ hb)
    · obtain ⟨k,a,ha,rfl⟩ := mem_iUnion.mp h
      exact un k a (ih _ ha)

theorem hull_mono (h : s ⊆ t) : hull T s ⊆ hull T t :=
  fun _ hx ↦ hull_induct (q := fun x ↦ x ∈ hull T t) (fun _ ha ↦ mem_hull (h ha))
    (fun _ _ ↦ hull_add) (fun k _ ha ↦ hull_app ha k) _ hx

theorem earlier {I : Type*} [LinearOrder I] (v : I → W) (i : I) :
    ∀ x ∈ hull T (v '' Iio i), ∃ j < i, x ∈ hull T (v '' Iic j) := by
  apply hull_induct
  · rintro _ ⟨j,hj,rfl⟩
    exact ⟨j,hj,mem_hull (mem_image_of_mem v (mem_Iic.mpr le_rfl))⟩
  · rintro x y ⟨j,hj,hx⟩ ⟨k,hk,hy⟩
    exact ⟨max j k,max_lt hj hk,hull_add
      (hull_mono (image_mono (Iic_subset_Iic.mpr (le_max_left j k))) hx)
      (hull_mono (image_mono (Iic_subset_Iic.mpr (le_max_right j k))) hy)⟩
  · rintro k x ⟨j,hj,hx⟩
    exact ⟨j,hj,hull_app hx k⟩

theorem countable_union {A : Type u} (f : ℕ → Set A) {c : Cardinal.{u}} (hc : ℵ₀ ≤ c)
    (h : ∀ n, #(f n) ≤ c) : #(⋃ n, f n) ≤ c := by
  have hh := mk_iUnion_le_lift f
  simp only [lift_uzero, mk_nat,lift_aleph0] at hh
  exact hh.trans ((mul_le_mul' hc (ciSup_le h)).trans (mul_eq_self hc).le)

theorem add_small {a b c : Cardinal.{u}} (hc : ℵ₀ ≤ c) (ha : a ≤ c) (hb : b ≤ c) : a+b ≤ c :=
  (add_le_add ha hb).trans (add_eq_self hc).le

theorem hull_card {c : Cardinal.{u}} (hc : ℵ₀ ≤ c) (hs : #s ≤ c) : #(hull T s) ≤ c := by
  apply countable_union _ hc
  intro n
  induction n with
  | zero => exact hs
  | succ n ih =>
    rw [stage]
    apply (mk_union_le _ _).trans
    apply add_small hc
    · apply (mk_union_le _ _).trans
      apply add_small hc ih
      exact mk_image2_le.trans ((mul_le_mul' ih ih).trans (mul_eq_self hc).le)
    · exact countable_union _ hc (fun k ↦ mk_image_le.trans ih)

end Kalton.Terms
