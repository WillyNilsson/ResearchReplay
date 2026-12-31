module

public import Nilsson.RealTensor
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Alternating tensors for Proposition clearing

Coordinates of the tensor in U^⊗b ⊗ U^⊗b have two words of length b.
Alternation is the actual signed sum in each list. This file computes
the determinant tensor, including the normalization by b!.
-/

@[expose] public section
noncomputable section
namespace Nilsson.RealDet

open Equiv Finset

variable {I K : Type*} [Fintype I] [DecidableEq I] [Field K] [CharZero K]

abbrev Word (I : Type*) := I → I
abbrev Double (I K : Type*) := Word I → Word I → K

def ε (K : Type*) [Field K] (σ : Perm I) : K := ((σ.sign : ℤ) : K)

omit [CharZero K] in
theorem ε_mul (σ τ : Perm I) : ε K (σ*τ) = ε K σ * ε K τ := by
  simp [ε, Perm.sign_mul]

omit [CharZero K] in
theorem ε_square (σ : Perm I) : ε K σ * ε K σ = 1 := by
  have he : ε K σ⁻¹ = ε K σ := by simp [ε, Perm.sign_inv]
  have hx : ε K (σ⁻¹*σ) = 1 := by simp [ε]
  rwa [ε_mul, he] at hx

open scoped Classical in
def orient (K : Type*) [Field K] (a : Word I) : K :=
  if h : Function.Bijective a then ε K (Equiv.ofBijective a h) else 0

omit [CharZero K] in
theorem orient_perm (σ : Perm I) : orient K σ = ε K σ := by
  rw [orient, dite_eq_left σ.bijective]
  exact congrArg (ε K) (Equiv.ext fun _ => rfl)

omit [CharZero K] in
theorem orient_id : orient K (id : Word I) = 1 := by
  rw [show (id : Word I) = (⇑(1 : Perm I)) from rfl, orient_perm]
  simp [ε]

def alt (f : Word I → K) (a : Word I) := ∑ σ : Perm I, ε K σ * f (a ∘ σ)

omit [CharZero K] in
theorem alt_permute (f : Word I → K) (a : Word I) (τ : Perm I) :
    alt f (a ∘ τ) = ε K τ * alt f a := by
  unfold alt
  rw [← Equiv.sum_comp (Equiv.mulLeft τ) (fun σ : Perm I => ε K σ * f (a ∘ σ)), mul_sum]
  apply sum_congr rfl
  intro σ _
  change _ = ε K τ * (ε K (τ*σ) * f (a ∘ (τ*σ)))
  rw [ε_mul, ← mul_assoc, ← mul_assoc, ε_square, one_mul]
  rfl

theorem alt_factor (f : Word I → K) (a : Word I) :
    alt f a = orient K a * alt f id := by
  by_cases ha : Function.Bijective a
  · rw [orient, dite_eq_left ha]
    exact alt_permute f id (Equiv.ofBijective a ha)
  rw [orient, dite_eq_right ha, zero_mul]
  obtain ⟨i,j,hij,hne⟩ := Function.not_injective_iff.mp
    (fun h => ha h.bijective_of_finite)
  have he : a ∘ swap i j = a := by
    funext k
    by_cases hk : k = i
    · simp [hk,hij]
    by_cases hk' : k = j
    · simp [hk',hij]
    simp [swap_apply_of_ne_of_ne hk hk']
  have hs := alt_permute f a (swap i j)
  rw [he, show ε K (swap i j) = -1 by simp [ε, Perm.sign_swap hne], neg_one_mul] at hs
  have h2 : (2:K) * alt f a = 0 := by rw [two_mul]; exact eq_neg_iff_add_eq_zero.mp hs
  exact (mul_eq_zero.mp h2).resolve_left two_ne_zero

def alternate (f : Double I K) (a b : Word I) : K :=
  alt (fun v => alt (fun u => f u v) a) b

theorem alternate_factor (f : Double I K) (a b : Word I) :
    alternate f a b = orient K a * orient K b * alternate f id id := by
  rw [alternate, alt_factor _ b]
  simp_rw [alt_factor (fun u => f u _) a]
  simp only [alternate, alt]
  rw [mul_sum, mul_sum]
  apply sum_congr rfl
  intro σ _
  ring

def copies (M : Matrix I I K) : Double I K := fun a b => ∏ i, M (a i) (b i)

omit [CharZero K] in
theorem row_alt (M : Matrix I I K) (b : Word I) :
    alt (fun a => copies M a b) id = (M.submatrix id b).det := by
  rw [Matrix.det_apply']
  rfl

omit [CharZero K] in
theorem alternate_copies (M : Matrix I I K) :
    alternate (copies M) id id = (Nat.factorial (Fintype.card I) : K) * M.det := by
  rw [alternate, alt]
  simp_rw [Function.id_comp, row_alt, Matrix.det_permute']
  have hs (σ : Perm I) : ε K σ * (((σ.sign : ℤ) : K) * M.det) = M.det := by
    rw [← mul_assoc, show ((σ.sign : ℤ) : K) = ε K σ from rfl, ε_square, one_mul]
  simp_rw [hs]
  rw [sum_const, card_univ, Fintype.card_perm, nsmul_eq_mul]

/-- Divide the two unnormalized alternations by a single b!. -/
def determinantTensor (M : Matrix I I K) : Double I K :=
  fun a b => ((Nat.factorial (Fintype.card I) : K))⁻¹ * alternate (copies M) a b

theorem determinantTensor_apply (M : Matrix I I K) (a b : Word I) :
    determinantTensor M a b = M.det * (orient K a * orient K b) := by
  have h : (Nat.factorial (Fintype.card I) : K) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_pos _).ne'
  rw [determinantTensor, alternate_factor, alternate_copies, mul_left_comm,
    ← mul_assoc _ _ M.det, inv_mul_cancel₀ h, one_mul, mul_comm]

end Nilsson.RealDet

#print axioms Nilsson.RealDet.determinantTensor_apply
