module

public import Nilsson.WallBundle
import Mathlib.Tactic.Ring

/-! Project any test against the Lefschetz power to the two possible
nonzero projective-bundle coefficients. -/
@[expose] public section
noncomputable section
namespace Nilsson.Wall.Bundle
open Finset

variable {K R A : Type*} [Field K] [CommRing R] [CommRing A]
    [Algebra K R] [Algebra K A] {l k r : ℕ} (B : Bundle K R A l k r)

def term (t : K) (z : R) (j : ℕ) :=
  ((l+k).choose j : K) * t^j * B.tr (B.H^j * z)

theorem power_test (t : K) (b : ℕ) (z : R) :
    B.op t ^ (l+k) * B.test b z =
      ∑ j ∈ range (l+k+1), (((l+k).choose j : K) * t^j) •
        B.test (l+k-j+b) (B.H^j * z) := by
  rw [op,add_comm,add_pow,sum_mul]
  apply sum_congr rfl
  intro j _
  rw [smul_pow,← map_pow,mul_comm _ (((l+k).choose j : ℕ) : A),
    ← nsmul_eq_mul,← Nat.cast_smul_eq_nsmul K,smul_mul_assoc,smul_mul_assoc,
    smul_mul_assoc,mul_smul]
  exact congrArg _ (congrArg _ (B.test_mul _ _ _ _))

theorem summand (t : K) (b : ℕ) (z : R) (j : ℕ) (hj : j ≤ l+k) :
    B.degree ((((l+k).choose j : K) * t^j) • B.test (l+k-j+b) (B.H^j * z)) =
      (if k+b = j then B.term t z j else 0) -
      (if r+j = b then B.term t (z*B.γ) j else 0) := by
  rw [map_smul,smul_eq_mul,degree,LinearMap.comp_apply,push_test,push_power]
  simp only [show l+k-j+b = l ↔ k+b = j by omega,
    show l+k-j+b = l+(r+k) ↔ r+j = b by omega]
  split_ifs <;> simp [mul_sub,mul_assoc,term]

theorem term_sum (t : K) (z : R) (i : ℕ) :
    (∑ j ∈ range (l+k+1), if i = j then B.term t z j else 0) = B.term t z i := by
  simp only [sum_ite_eq,mem_range]
  split
  · rfl
  next h => simp [term,Nat.choose_eq_zero_of_lt (by omega : l+k < i)]

/-- No bound on b is needed. The binomial coefficients handle truncation. -/
theorem degree_test (t : K) (b : ℕ) (z : R) :
    B.degree (B.op t ^ (l+k) * B.test b z) =
      B.term t z (k+b) - (if r ≤ b then B.term t (z*B.γ) (b-r) else 0) := by
  rw [B.power_test,map_sum]
  have h := Finset.sum_congr (s₁ := Finset.range (l+k+1)) rfl
    (fun j hj => B.summand t b z j (Nat.le_of_lt_succ (mem_range.mp hj)))
  rw [h,sum_sub_distrib,B.term_sum]
  by_cases hb : r ≤ b
  · rw [ite_eq_left hb,← B.term_sum t (z*B.γ) (b-r)]
    congr 1
    apply sum_congr rfl
    intro j _
    simp only [show r+j = b ↔ b-r = j by omega]
  rw [ite_eq_right hb]
  exact congrArg _ (sum_eq_zero fun j _ => ite_eq_right (by omega))

end Nilsson.Wall.Bundle
