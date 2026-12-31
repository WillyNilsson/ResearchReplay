module

public import Nilsson.RealCofactor

/-!
# The volume identity of Proposition clearing

The ordinary tensor product pairing is evaluated in coordinates on the
alternating tensors. No symmetry of the slot form is needed. The ratio
of determinants is supplied by rational nonzero string scalars.
-/

@[expose] public section
noncomputable section
namespace Nilsson.RealDet

open Equiv Finset Matrix

variable {I K : Type*} [Fintype I] [DecidableEq I] [Field K] [CharZero K]

omit [CharZero K] in
theorem oriented_sum (f : Word I → K) :
    ∑ a, orient K a * f a = alt f id := by
  symm
  apply Fintype.sum_of_injective (fun σ : Perm I => (⇑σ : Word I))
    (fun _ _ h => Equiv.ext (congrFun h))
  · intro a ha
    have hn : ¬ Function.Bijective a := fun h => ha ⟨Equiv.ofBijective a h,rfl⟩
    rw [orient, dite_eq_right hn, zero_mul]
  intro σ
  rw [orient_perm]
  rfl

omit [CharZero K] in
theorem alternating_pair (g : Matrix I I K) :
    ∑ a, ∑ b, orient K a * orient K b * copies g a b =
      (Nat.factorial (Fintype.card I) : K) * g.det := by
  rw [← alternate_copies, sum_comm, alternate, ← oriented_sum]
  apply sum_congr rfl
  intro b _
  rw [← oriented_sum, mul_sum]
  apply sum_congr rfl
  intro a _
  ring

abbrev Atom (I : Type*) := Word I × Word I

def delta (M : Matrix I I K) (a : Atom I) := determinantTensor M a.1 a.2

def pairing (g : Matrix I I K) (a b : Atom I) :=
  copies g a.1 b.1 * copies g a.2 b.2

def square (M g : Matrix I I K) : K :=
  ∑ a : Atom I, ∑ b : Atom I, delta M a * delta M b * pairing g a b

theorem square_eq (M g : Matrix I I K) :
    square M g = ((Nat.factorial (Fintype.card I) : K) * g.det * M.det)^2 := by
  let f (a b : Word I) := orient K a * orient K b * copies g a b
  have he (a c b d : Word I) :
      delta M (a,c) * delta M (b,d) * pairing g (a,c) (b,d) =
        (f a b * M.det) * (f c d * M.det) := by
    simp only [delta, determinantTensor_apply, pairing, f]
    ring
  unfold square
  simp only [Fintype.sum_prod_type, he]
  rw [← alternating_pair]
  change _ = ((∑ a, ∑ b, f a b) * M.det)^2
  rw [sq]
  simp only [sum_mul, mul_sum]
  apply sum_congr rfl
  intro a _
  rw [sum_comm]
  apply sum_congr rfl
  intro b _
  apply sum_congr rfl
  intro c _
  apply sum_congr rfl
  intro d _
  ring

/-- In a high basis and the dual low basis,
g(u,w) = (−1)^i w(M⁻¹u). -/
def slotForm (M : Matrix I I K) (i : ℕ) := ((-1:K)^i) • M⁻¹.transpose

theorem volume (M₀ M : Matrix I I K) (i : ℕ) (h₀ : IsUnit M₀.det)
    (r : ℚ) (he : M.det = (r:K)*M₀.det) :
    square M₀ (slotForm M i) =
      ((((Nat.factorial (Fintype.card I) : ℚ) / r)^2 : ℚ) : K) := by
  have hz := h₀.ne_zero
  have hp : (((-1:K)^i)^(Fintype.card I))^2 = 1 := by
    rw [← pow_mul, ← pow_mul,
      show i * (Fintype.card I * 2) = 2 * (i * Fintype.card I) by ring, pow_mul]
    simp
  rw [square_eq, slotForm, det_smul, det_transpose, det_nonsing_inv,
    Ring.inverse_eq_inv, he, mul_inv, Rat.cast_pow, Rat.cast_div, Rat.cast_natCast]
  rw [show (Nat.factorial (Fintype.card I) : K) *
      (((-1:K)^i)^(Fintype.card I) * ((r:K)⁻¹ * M₀.det⁻¹)) * M₀.det =
      (((-1:K)^i)^(Fintype.card I)) * ((Nat.factorial (Fintype.card I):K) / r) *
        (M₀.det⁻¹*M₀.det) by rw [div_eq_mul_inv]; ring,
    inv_mul_cancel₀ hz, mul_one, mul_pow, hp, one_mul]

/-- Passing from rational string eigenvalues to the rational determinant
ratio in equation `volume`. Columns of P form a string basis. -/
theorem determinant_ratio (M₀ M P : Matrix I I K) (hP : IsUnit P.det)
    (c : I → ℚ) (he : M*P = M₀ * P * diagonal (fun j => (c j : K))) :
    M.det = ((∏ j, c j : ℚ) : K) * M₀.det := by
  have h := congrArg Matrix.det he
  rw [det_mul, det_mul, det_mul, det_diagonal] at h
  apply mul_right_cancel₀ hP.ne_zero
  rw [h, Rat.cast_prod]
  ring

theorem volume_positive (M₀ M P : Matrix I I K) (i : ℕ)
    (h₀ : IsUnit M₀.det) (hP : IsUnit P.det) (c : I → ℚ)
    (hc : ∀ j, c j ≠ 0)
    (he : M*P = M₀ * P * diagonal (fun j => (c j : K))) :
    ∃ r : ℚ, 0 < r ∧ square M₀ (slotForm M i) = (r:K) := by
  have hn : ∏ j, c j ≠ 0 := prod_ne_zero_iff.mpr (fun j _ => hc j)
  refine ⟨_, ?_, volume M₀ M i h₀ _ (determinant_ratio _ _ _ hP c he)⟩
  exact sq_pos_of_ne_zero (div_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_pos _).ne') hn)

end Nilsson.RealDet

#print axioms Nilsson.RealDet.square_eq
#print axioms Nilsson.RealDet.volume_positive
