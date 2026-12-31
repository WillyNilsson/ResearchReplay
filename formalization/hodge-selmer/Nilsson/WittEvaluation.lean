module

public import Nilsson.WittColumn
import all Nilsson.Selmer
import Mathlib.Tactic.Ring

/-!
Compute the divided numerator for the second pairing. The fixed
matrix is read on a whole vector, including the carry from its low bits.
-/
@[expose] public section
noncomputable section
namespace Nilsson.Selmer.Data

variable {I G R C : Type*} [LinearOrder I] [Fintype I] [AddCommGroup G]
  [AddCommGroup R] [AddCommGroup C] (S : Data I G R C 2)

def numerator (x y : I → ZMod 2) := moment (fun i k => (S.firstBit i k).val) x y
def tested (r : R) (y : I → ZMod 2) := ∑ k, (S.Φ r k).val * (y k).val

theorem integral_sum (x : I → ZMod 2) :
    integral x = ∑ i, (x i).val • (Pi.single i (1 : ℤ) : I → ℤ) := by
  funext k
  rw [Finset.sum_apply]
  simp only [integral,Pi.smul_apply,Pi.single_apply,nsmul_eq_mul,mul_ite,mul_zero,mul_one]
  simp

theorem residual_test (x : I → ZMod 2) (r : R)
    (h : S.A (integral x) = (4 : ℕ) • r) (k : I) :
    (4 : ZMod 8) * ↑(S.Φ r k).val = 2 * ↑(∑ i, (x i).val * S.M k i) := by
  have he := congrFun (congrArg S.Φ h) k
  rw [integral_sum] at he
  simp only [map_sum,map_nsmul,Finset.sum_apply,Pi.smul_apply,S.matrix] at he
  simp only [nsmul_eq_mul,Nat.cast_ofNat,Nat.cast_mul] at he
  rw [ZMod.natCast_zmod_val,← he,Nat.cast_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Nat.cast_mul,mul_left_comm]

theorem residual_moment (x y : I → ZMod 2) (r : R)
    (h : S.A (integral x) = (4 : ℕ) • r) :
    4*S.tested r y ≡ 2*moment (fun i k => S.M k i) x y [MOD 8] := by
  apply (ZMod.natCast_eq_natCast_iff ..).mp
  simp only [tested,moment,Nat.cast_mul,Nat.cast_sum,Nat.cast_ofNat,Finset.mul_sum]
  rw [Finset.sum_comm (f := fun i k =>
    (2 : ZMod 8) * (↑(x i).val * ↑(S.M k i) * ↑(y k).val))]
  apply Finset.sum_congr rfl
  intro k _
  rw [← mul_assoc,S.residual_test x r h k,Nat.cast_sum,Finset.mul_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Nat.cast_mul,mul_assoc]

theorem pair_tested (x y : I → ZMod 2) (r : R)
    (h : S.A (integral x) = (4 : ℕ) • r) :
    S.pair (S.cls 1 (integral x)) (S.base y) = S.bit ↑(S.tested r y) := by
  rw [S.expand y,map_sum,tested,Nat.cast_sum,map_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [map_nsmul,u,S.obstruction 1 (by decide) _ r h k,← map_nsmul,nsmul_eq_mul,
    Nat.cast_mul,mul_comm]

theorem moment_split (x y : I → ZMod 2) :
    moment (fun i k => S.M k i) x y =
      S.numerator x y + 2 * moment (fun i k => S.M k i / 2) x y := by
  simp only [numerator,moment,firstBit,ZMod.val_natCast,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro k _
  conv => lhs; rw [← Nat.mod_add_div (S.M k i) 2]
  ring

theorem second_formula (x y : I → ZMod 2) (X Y : G)
    (hx : (2 : ℕ) • X = S.base x) (hy : (2 : ℕ) • Y = S.base y) :
    2 ∣ S.numerator x y ∧
    S.pair X (S.base y) =
      S.bit (↑(S.numerator x y / 2) + evaluateMatrix S.upperBit x y) := by
  obtain ⟨r,h⟩ := S.half_level x X hx
  have hm := S.residual_moment x y r h
  rw [moment_split,Nat.ModEq] at hm
  refine ⟨by omega,?_⟩
  rw [S.pair_second_fixed x y X Y hx hy,S.pair_tested x y r h]
  have he : evaluateMatrix S.upperBit x y =
      ↑(moment (fun i k => S.M k i / 2) x y) := by
    simp [evaluateMatrix,moment,upperBit]
  rw [he,← Nat.cast_add]
  apply congrArg S.bit
  rw [ZMod.natCast_eq_natCast_iff,Nat.ModEq]
  omega

end Nilsson.Selmer.Data
