module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Ring

/-! Primitive string induction, also relative to a stable family of subspaces.
The grading convention follows tropical-hodge/bridge.tex, Lemma lem:abstract. -/
@[expose] public section
noncomputable section
namespace Nilsson.Wave
open Module LinearMap

abbrev Pairing (V : Type*) [AddCommGroup V] [Module ℝ V] := V →ₗ[ℝ] V →ₗ[ℝ] ℝ

/-- One coordinate of a finite Lefschetz grading. -/
structure Axis (V : Type*) [AddCommGroup V] [Module ℝ V] where
  G : ℤ → Submodule ℝ V
  E : End ℝ V
  total : ⨆ k, G k = ⊤
  bounded : ∃ N : ℕ, ∀ n : ℕ, N ≤ n → G n = ⊥
  lower : ∀ (k : ℤ) x, x ∈ G k → E x ∈ G (k-2)
  hard : ∀ n : ℕ, Set.BijOn (⇑(E^n)) (G n : Set V) (G (-(n:ℤ)) : Set V)

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

lemma step_pow (E : End ℝ V) (i : ℕ) (x : V) : (E^(i+1)) x = E ((E^i) x) := by
  rw [pow_succ', mul_apply_eq_comp]

lemma advance (E : End ℝ V) (i : ℕ) (x : V) : (E^i) (E x) = (E^(i+1)) x := by
  rw [pow_succ, mul_apply_eq_comp]

lemma past (E : End ℝ V) {n : ℕ} {x : V} (hx : (E^n) x = 0)
    {r : ℕ} (h : n ≤ r) : (E^r) x = 0 := by
  rw [← Nat.sub_add_cancel h, pow_add, mul_apply_eq_comp, hx, map_zero]

lemma inter (E D : End ℝ V) (h : Commute D E) (i : ℕ) (x : V) :
    D ((E^i) x) = (E^i) (D x) :=
  DFunLike.congr_fun (h.pow_right i).eq x

namespace Axis
variable (X : Axis V)

def prim (m : ℕ) : Submodule ℝ V := X.G m ⊓ ker (X.E^(m+1))

theorem grade_pow {k : ℤ} {x : V} (hx : x ∈ X.G k) (i : ℕ) :
    (X.E^i) x ∈ X.G (k - 2*i) := by
  induction i with
  | zero => simpa
  | succ i ih =>
    rw [step_pow, show k - 2*↑(i+1:ℕ) = k - 2*i - 2 by omega]
    exact X.lower _ _ ih

theorem grade_induction {P : V → Prop} (x : V) (zero : P 0)
    (add : ∀ x y, P x → P y → P (x+y)) (h : ∀ k x, x ∈ X.G k → P x) : P x := by
  refine Submodule.iSup_induction (motive := P) X.G (x := x) ?_ h zero add
  rw [X.total]
  trivial

structure Stable (S : Submodule ℝ V) : Prop where
  down : ∀ x ∈ S, X.E x ∈ S
  up : ∀ n : ℕ, ∀ x ∈ S, x ∈ X.G (-(n:ℤ)) →
    ∃ z ∈ S, z ∈ X.G n ∧ (X.E^n) z = x

theorem stable_top : X.Stable ⊤ where
  down := fun _ _ => trivial
  up n x _ hx := by
    obtain ⟨z,hz,h⟩ := (X.hard n).surjOn hx
    exact ⟨z,trivial,hz,h⟩

variable {X} {S : Submodule ℝ V}

lemma Stable.down_pow (h : X.Stable S) {x : V} (hx : x ∈ S) (i : ℕ) :
    (X.E^i) x ∈ S := by
  induction i with
  | zero => simpa
  | succ i ih => rw [step_pow]; exact h.down _ ih

theorem Stable.split (h : X.Stable S) {m : ℕ} {x : V} (hx : x ∈ S) (hm : x ∈ X.G m) :
    ∃ y ∈ S, y ∈ X.prim m ∧ ∃ z ∈ S, z ∈ X.G (↑(m+2:ℕ)) ∧ x = y + X.E z := by
  have he := X.grade_pow hm (m+1)
  rw [show (m:ℤ) - 2*↑(m+1:ℕ) = -↑(m+2:ℕ) by omega] at he
  obtain ⟨z,hz,hg,hzx⟩ := h.up (m+2) _ (h.down_pow hx _) he
  have hz' := X.lower _ _ hg
  rw [show (↑(m+2:ℕ):ℤ) - 2 = m by omega] at hz'
  refine ⟨x - X.E z, S.sub_mem hx (h.down _ hz), ⟨(X.G m).sub_mem hm hz', ?_⟩,
    z,hz,hg,(sub_add_cancel x _).symm⟩
  change (X.E^(m+1)) (x - X.E z) = 0
  rw [map_sub, advance, hzx, sub_self]

theorem Stable.strings (h : X.Stable S) (P : ℤ → V → Prop)
    (zero : ∀ k, P k 0) (add : ∀ k x y, P k x → P k y → P k (x+y))
    (base : ∀ (m i : ℕ), i ≤ m → ∀ x ∈ S, x ∈ X.prim m → P (m - 2*(i:ℤ)) ((X.E^i) x))
    {k : ℤ} {x : V} (hx : x ∈ S) (hk : x ∈ X.G k) : P k x := by
  obtain ⟨N,hN⟩ := X.bounded
  have aux (b : ℕ) : ∀ m : ℕ, N ≤ m + b → ∀ x ∈ S, x ∈ X.G m →
      ∀ i : ℕ, i ≤ m → P (m - 2*(i:ℤ)) ((X.E^i) x) := by
    induction b with
    | zero =>
      intro m hm y _ hy i _
      rw [hN m (by omega), Submodule.mem_bot] at hy
      rw [hy, map_zero]
      exact zero _
    | succ b ih =>
      intro m hm y hs hy i hi
      obtain ⟨u,hu,hip,z,hz,hg,huz⟩ := h.split hs hy
      rw [huz, map_add, advance]
      apply add _ _ _ (base m i hi u hu hip)
      have hh := ih (m+2) (by omega) z hz hg (i+1) (by omega)
      rwa [show ((m+2:ℕ):ℤ) - 2*↑(i+1:ℕ) = m - 2*(i:ℤ) by omega] at hh
  by_cases hk' : 0 ≤ k
  · obtain ⟨m,rfl⟩ : ∃ m : ℕ, k = m := ⟨k.toNat,by omega⟩
    simpa using aux N m (by omega) x hx hk 0 (Nat.zero_le _)
  · obtain ⟨m,rfl⟩ : ∃ m : ℕ, k = -↑m := ⟨(-k).toNat,by omega⟩
    obtain ⟨z,hz,hg,hzx⟩ := h.up m x hx hk
    have hh := aux N m (by omega) z hz hg m le_rfl
    rwa [show (m:ℤ) - 2*m = -m by omega,hzx] at hh

theorem strings (X : Axis V) (P : V → Prop) (zero : P 0)
    (add : ∀ x y, P x → P y → P (x+y))
    (base : ∀ (m i : ℕ), i ≤ m → ∀ x ∈ X.prim m, P ((X.E^i) x)) (x : V) : P x := by
  refine X.grade_induction x zero add (fun k y hy => ?_)
  exact X.stable_top.strings (fun _ => P) (fun _ => zero) (fun _ => add)
    (fun m i hi u _ => base m i hi u) (Submodule.mem_top) hy

end Axis
end Nilsson.Wave

