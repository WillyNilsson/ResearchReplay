module

public import Nilsson.WaveKahler
import Mathlib.Algebra.Module.Rat
import Mathlib.Tactic.Ring

/-! A rational diagonal string decomposition. The wave operator need only
be real. No rational basis is assumed for its real kernel. -/
@[expose] public section
noncomputable section
namespace Nilsson.Wave
open Module LinearMap
variable {V : Type*} [AddCommGroup V] [Module ℝ V] [Module ℚ V] [IsScalarTower ℚ ℝ V]

/-- The diagonal rational groups, indexed by d−2p. -/
structure Diagonal (X : Axis V) where
  G : ℤ → Submodule ℚ V
  finite : ∀ b, FiniteDimensional ℚ (G b)
  wave : ∀ b x, x ∈ G b → x ∈ X.G 0

variable {X Y : Axis V} {D : Diagonal X}

def Diagonal.closed (D : Diagonal X) (b : ℤ) : Submodule ℚ V :=
  D.G b ⊓ ker (X.E.restrictScalars ℚ)

theorem Diagonal.mem_closed (D : Diagonal X) {b : ℤ} {x : V} :
    x ∈ D.closed b ↔ x ∈ D.G b ∧ X.E x = 0 := Iff.rfl

instance Diagonal.closed_finite (D : Diagonal X) (b : ℤ) :
    FiniteDimensional ℚ (D.closed b) := by
  let := D.finite b
  exact Submodule.finiteDimensional_of_le (show D.closed b ≤ D.G b from inf_le_left)

/-- Rationality of the cup action and rational dimension symmetry.
Reflected surjectivity on this rational subspace is a consequence. -/
structure RationalCup (D : Diagonal X) (Y : Axis V) : Prop where
  place : ∀ b x, x ∈ D.G b → x ∈ Y.G b
  lower : ∀ b x, x ∈ D.G b → Y.E x ∈ D.G (b-2)
  dims : ∀ n : ℕ, finrank ℚ (D.G n) = finrank ℚ (D.G (-(n:ℤ)))

namespace RationalCup
variable (h : RationalCup D Y)
include h

omit [IsScalarTower ℚ ℝ V] in
theorem lower_pow (i : ℕ) {b : ℤ} {x : V} (hx : x ∈ D.G b) :
    (Y.E^i) x ∈ D.G (b-2*i) := by
  induction i with
  | zero => simpa
  | succ i ih =>
    rw [step_pow,show b - 2*↑(i+1:ℕ) = b - 2*i - 2 by omega]
    exact h.lower _ _ ih

theorem lift (n : ℕ) {x : V} (hx : x ∈ D.G (-(n:ℤ))) :
    ∃ z ∈ D.G n, (Y.E^n) z = x := by
  let := D.finite n
  let := D.finite (-(n:ℤ))
  let f : D.G n →ₗ[ℚ] D.G (-(n:ℤ)) :=
    (((Y.E^n).restrictScalars ℚ) ∘ₗ (D.G n).subtype).codRestrict _ (fun u => by
      have hu := h.lower_pow n u.2
      rw [show (n:ℤ)-2*n = -(n:ℤ) by omega] at hu
      exact hu)
  have hi : Function.Injective f := by
    intro u v e
    exact Subtype.ext ((Y.hard n).injOn (h.place _ _ u.2) (h.place _ _ v.2)
      (congrArg Subtype.val e))
  obtain ⟨z,hz⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (h.dims n)).mp
    hi ⟨x,hx⟩
  exact ⟨z,z.2,congrArg Subtype.val hz⟩

theorem split (m : ℕ) {x : V} (hx : x ∈ D.G m) :
    ∃ y ∈ D.G m, y ∈ Y.prim m ∧ ∃ z ∈ D.G (↑(m+2:ℕ)), x = y + Y.E z := by
  have he := h.lower_pow (m+1) hx
  rw [show (m:ℤ) - 2*↑(m+1:ℕ) = -↑(m+2:ℕ) by omega] at he
  obtain ⟨z,hz,hzx⟩ := h.lift (m+2) he
  have hz' := h.lower _ _ hz
  rw [show (↑(m+2:ℕ):ℤ) - 2 = m by omega] at hz'
  have hy := (D.G m).sub_mem hx hz'
  refine ⟨_,hy,⟨h.place _ _ hy,mem_ker.mpr ?_⟩,z,hz,(sub_add_cancel x _).symm⟩
  rw [map_sub,advance,hzx,sub_self]

theorem strings (P : ℤ → V → Prop)
    (zero : ∀ k, P k 0) (add : ∀ k x y, P k x → P k y → P k (x+y))
    (base : ∀ (m i : ℕ), i ≤ m → ∀ x ∈ D.G m, x ∈ Y.prim m → P (m - 2*(i:ℤ)) ((Y.E^i) x))
    {k : ℤ} {x : V} (hx : x ∈ D.G k) : P k x := by
  obtain ⟨N,hN⟩ := Y.bounded
  have aux (b : ℕ) : ∀ m : ℕ, N ≤ m + b → ∀ x ∈ D.G m,
      ∀ i : ℕ, i ≤ m → P (m - 2*(i:ℤ)) ((Y.E^i) x) := by
    induction b with
    | zero =>
      intro m hm y h0 i _
      have hy := h.place _ _ h0
      rw [hN m (by omega), Submodule.mem_bot] at hy
      rw [hy, map_zero]
      exact zero _
    | succ b ih =>
      intro m hm y hy i hi
      obtain ⟨u,hu,hip,z,hz,huz⟩ := h.split m hy
      rw [huz, map_add, advance]
      apply add _ _ _ (base m i hi u hu hip)
      have hh := ih (m+2) (by omega) z hz (i+1) (by omega)
      rwa [show ((m+2:ℕ):ℤ) - 2*↑(i+1:ℕ) = m - 2*(i:ℤ) by omega] at hh
  by_cases hk' : 0 ≤ k
  · obtain ⟨m,rfl⟩ : ∃ m : ℕ, k = m := ⟨k.toNat,by omega⟩
    simpa using aux N m (by omega) x hx 0 (Nat.zero_le _)
  · obtain ⟨m,rfl⟩ : ∃ m : ℕ, k = -↑m := ⟨(-k).toNat,by omega⟩
    obtain ⟨z,hz,hzx⟩ := h.lift m hx
    have hh := aux N m (by omega) z hz m le_rfl
    rwa [show (m:ℤ) - 2*m = -m by omega,hzx] at hh

omit h in
theorem rational_coeff (m i : ℕ) (u : V) :
    coeff m i • u = ((-1:ℚ)^i * i.factorial / (m-i).factorial) • u := by
  rw [← Rat.cast_smul_eq_qsmul ℝ]
  unfold coeff
  push_cast
  rfl

theorem turn (S : Rotation Y) {k : ℤ} {x : V} (hx : x ∈ D.G k) :
    S.w x ∈ D.G (-k) := by
  refine h.strings (fun j u => S.w u ∈ D.G (-j)) (by simp)
    (fun j u v hu hv => by rw [map_add]; exact add_mem hu hv) ?_ hx
  intro m i hi u hu hp
  rw [S.rule m i hi u hp,rational_coeff]
  apply Submodule.smul_mem
  have hh := h.lower_pow (m-i) hu
  rwa [show (m:ℤ)-2*↑(m-i:ℕ) = -(m-2*(i:ℤ)) by omega] at hh

end RationalCup
end Nilsson.Wave
