module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Abel

/-! The three-dimensional obstruction in the proof of lem:ramsey.
Instead of decomposing a tensor in a sum of ideals, apply the same
linear functional in each coordinate. It kills bilinear operations
which always take values in the span of their two inputs. -/

public section
namespace Nilsson.Obstruction
open Matrix
abbrev F := ZMod 2
abbrev Vec := Fin 3 → F
abbrev Mat := Matrix (Fin 3) (Fin 3) F
def e (i : Fin 3) : Vec := Pi.single i 1

/-- A linear combination of nine annihilator tests. -/
theorem annihilator (S : Vec → Vec → Vec)
    (hl : ∀ a b c, S (a+b) c = S a c + S b c)
    (hr : ∀ a b c, S a (b+c) = S a b + S a c)
    (ht : ∀ a b x, x ⬝ᵥ a = 0 → x ⬝ᵥ b = 0 → x ⬝ᵥ S a b = 0) :
    S (e 0) (e 0) 0 - S (e 0) (e 1) 1 - S (e 1) (e 0) 1 = 0 := by
  have E := ht (e 0 + e 1) (e 0 + e 2) (e 0 - e 1 - e 2) (by decide) (by decide)
  have G := ht (e 0 + e 1) (e 2) (e 0 - e 1) (by decide) (by decide)
  have H := ht (e 1) (e 0 + e 2) (e 0 - e 2) (by decide) (by decide)
  have J := ht (e 0) (e 1 + e 2) (e 1 - e 2) (by decide) (by decide)
  have a := ht (e 0) (e 0) (e 1) (by decide) (by decide)
  have b := ht (e 0) (e 0) (e 2) (by decide) (by decide)
  have c := ht (e 1) (e 2) (e 0) (by decide) (by decide)
  have d := ht (e 0) (e 1) (e 2) (by decide) (by decide)
  have f := ht (e 0) (e 2) (e 1) (by decide) (by decide)
  have ev (i : Fin 3) (v : Vec) : e i ⬝ᵥ v = v i := by
    simp [e, single_dotProduct]
  simp only [hl, hr, sub_dotProduct, ev, Pi.add_apply] at E G H J a b c d f
  linear_combination E - G - H - J + a + b + c - d + f

variable (T : Mat →ₗ[F] Mat →ₗ[F] Mat)

/-- Apply the annihilator functional on the row side. -/
def contract (p q : Vec) : Vec :=
  T (vecMulVec (e 0) p) (vecMulVec (e 0) q) 0 -
  T (vecMulVec (e 0) p) (vecMulVec (e 1) q) 1 -
  T (vecMulVec (e 1) p) (vecMulVec (e 0) q) 1

theorem contract_symm (hs : ∀ A B, T A B = T B A) (p q : Vec) :
    contract T p q = contract T q p := by
  unfold contract
  rw [hs (vecMulVec (e 0) p) (vecMulVec (e 0) q),
      hs (vecMulVec (e 0) p) (vecMulVec (e 1) q),
      hs (vecMulVec (e 1) p) (vecMulVec (e 0) q), sub_right_comm]

theorem twice (x : F) : x + x = 0 := by
  rw [← two_mul, show (2 : F) = 0 by decide, zero_mul]

theorem contract_diag (hs : ∀ A B, T A B = T B A) (hd : ∀ A, T A A = A)
    (p : Vec) : contract T p p = p := by
  unfold contract
  rw [hd, hs (vecMulVec (e 1) p) (vecMulVec (e 0) p)]
  funext i
  simp only [Pi.sub_apply, ← sub_add_eq_sub_sub, twice, sub_zero, vecMulVec_apply]
  simp [e]

/-- Equation matrixobstruction. Both witnesses can even be chosen of rank at most one. -/
theorem rankOne_obstruction (hs : ∀ A B, T A B = T B A) (hd : ∀ A, T A A = A) :
    ∃ (x y a p c q : Vec), x ⬝ᵥ a = 0 ∧ x ⬝ᵥ c = 0 ∧ y ⬝ᵥ p = 0 ∧ y ⬝ᵥ q = 0 ∧
      x ⬝ᵥ (T (vecMulVec a p) (vecMulVec c q) *ᵥ y) = 1 := by
  by_contra! h
  have tests (p q y : Vec) (hp : y ⬝ᵥ p = 0) (hq : y ⬝ᵥ q = 0) :
      y ⬝ᵥ contract T p q = 0 := by
    let S : Vec → Vec → Vec := fun a c => T (vecMulVec a p) (vecMulVec c q) *ᵥ y
    have hh := annihilator S (by
      intros; simp only [S, add_vecMulVec, map_add, LinearMap.add_apply, add_mulVec])
      (by intros; simp only [S, add_vecMulVec, map_add, add_mulVec]) (by
        intro a c x ha hc
        have hn : x ⬝ᵥ S a c ≠ 1 := h x y a p c q ha hc hp hq
        exact (show ∀ z : F, z ≠ 1 → z = 0 by decide) _ hn)
    rw [dotProduct_comm, contract, sub_dotProduct, sub_dotProduct]
    exact hh
  have r := annihilator (contract T) (by
    intros
    funext j
    simp only [Pi.add_apply, Pi.sub_apply, contract, vecMulVec_add, map_add, LinearMap.add_apply, Matrix.add_apply]
    abel) (by
    intros
    funext j
    simp only [Pi.add_apply, Pi.sub_apply, contract, vecMulVec_add, map_add, Matrix.add_apply]
    abel) tests
  rw [contract_diag T hs hd, contract_symm T hs (e 1) (e 0),
    ← sub_add_eq_sub_sub, twice, sub_zero] at r
  exact (show e 0 0 ≠ 0 by decide) r

theorem matrix_obstruction (hs : ∀ A B, T A B = T B A) (hd : ∀ A, T A A = A) :
    ∃ (x y : Vec) (A B : Mat), x ᵥ* A = 0 ∧ x ᵥ* B = 0 ∧ A *ᵥ y = 0 ∧ B *ᵥ y = 0 ∧
      x ⬝ᵥ (T A B *ᵥ y) = 1 := by
  obtain ⟨x, y, a, p, c, q, ha, hc, hp, hq, ht⟩ := rankOne_obstruction T hs hd
  refine ⟨x, y, vecMulVec a p, vecMulVec c q, ?_, ?_, ?_, ?_, ht⟩
  · rw [vecMul_vecMulVec, ha, zero_smul]
  · rw [vecMul_vecMulVec, hc, zero_smul]
  · rw [vecMulVec_mulVec, dotProduct_comm, hp, MulOpposite.op_zero, zero_smul]
  · rw [vecMulVec_mulVec, dotProduct_comm, hq, MulOpposite.op_zero, zero_smul]

end Nilsson.Obstruction
