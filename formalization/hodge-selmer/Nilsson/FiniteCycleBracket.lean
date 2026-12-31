module

public import Mathlib.LinearAlgebra.BilinearForm.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Abel

/-!
# The bracket in Lemma lie of ranks.tex

D(x,y) is a skew operator in both symmetry conventions. Once all
the mixed operators belong to a Lie subspace acting trivially on
the complement, the bracket forces every D(y,t) into it.
-/

@[expose] public section
noncomputable section
namespace Nilsson.FiniteCycle

open Module LinearMap

variable {K E : Type*} [Field K] [AddCommGroup E] [Module K E]

structure Pairing (K E : Type*) [Field K] [AddCommGroup E] [Module K E] where
  B : E →ₗ[K] E →ₗ[K] K
  ε : K
  sign : ε * ε = 1
  swap : ∀ x y, B x y = ε * B y x

namespace Pairing

variable (P : Pairing K E)

def D (x y : E) : End K E :=
  (P.B y).smulRight x - P.ε • (P.B x).smulRight y

theorem apply (x y v : E) :
    P.D x y v = P.B y v • x - (P.ε * P.B x v) • y := by
  simp [D,smul_smul]

theorem left_sub (x y z : E) : P.D (x-y) z = P.D x z - P.D y z := by
  ext v
  simp only [P.apply,map_sub,LinearMap.sub_apply,mul_sub,sub_smul,smul_sub]
  abel

theorem left_smul (a : K) (x y : E) : P.D (a • x) y = a • P.D x y := by
  ext v
  simp only [P.apply,map_smul,LinearMap.smul_apply,smul_sub,smul_eq_mul,smul_smul]
  rw [mul_comm _ a,mul_left_comm]

theorem left (y : E) : IsLinearMap K (fun x => P.D x y) where
  map_add := by
    intro x z
    ext v
    simp only [P.apply,map_add,LinearMap.add_apply,mul_add,add_smul,smul_add]
    abel
  map_smul := fun a x => P.left_smul a x y

theorem right (x : E) : IsLinearMap K (P.D x) where
  map_add := by
    intro y z
    ext v
    simp only [P.apply,map_add,LinearMap.add_apply,add_smul,smul_add]
    abel
  map_smul := by
    intro a y
    ext v
    simp only [P.apply,map_smul,LinearMap.smul_apply,smul_sub,smul_eq_mul,smul_smul]
    rw [mul_comm _ a]

theorem skew (x y v w : E) : P.B (P.D x y v) w = -P.B v (P.D x y w) := by
  simp only [P.apply,map_sub,map_smul,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul]
  rw [P.swap v x,P.swap v y]
  linear_combination - P.B x w * P.B y v * P.sign

theorem bracket (x y z t : E) :
    P.D x y * P.D z t - P.D z t * P.D x y =
      P.D (P.D x y z) t + P.D z (P.D x y t) := by
  ext v
  simp only [mul_apply_eq_comp,LinearMap.sub_apply,LinearMap.add_apply]
  rw [P.apply z t v,map_sub,map_smul,map_smul,P.apply z t (P.D x y v),
    P.apply (P.D x y z) t v,P.apply z (P.D x y t) v,P.skew,P.skew]
  simp only [neg_smul,mul_neg]
  abel

/-- Only one nonzero entry of the restricted form is needed. The
subspace L is the E-projection of Lie operators zero on Q. -/
theorem full {V : Submodule K E} (L : Submodule K (End K E))
    (closed : ∀ A ∈ L, ∀ B ∈ L, A*B-B*A ∈ L)
    (mixed : ∀ x ∈ V, ∀ y, P.D x y ∈ L)
    (entry : ∃ x ∈ V, ∃ z ∈ V, P.B x z ≠ 0) : ∀ y t, P.D y t ∈ L := by
  obtain ⟨x,hx,z,hz,hb⟩ := entry
  intro y t
  have hc := closed _ (mixed x hx y) _ (mixed z hz t)
  rw [P.bracket] at hc
  have hd := L.sub_mem hc (mixed z hz (P.D x y t))
  rw [add_sub_cancel_right,P.apply x y z,P.left_sub,P.left_smul,P.left_smul] at hd
  have he := L.sub_mem (L.smul_mem (P.B y z) (mixed x hx t)) hd
  rw [sub_sub_cancel] at he
  have hn : P.ε ≠ 0 := left_ne_zero_of_mul_eq_one P.sign
  exact (L.smul_mem_iff (mul_ne_zero hn hb)).mp he

end Pairing
end Nilsson.FiniteCycle

#print axioms Nilsson.FiniteCycle.Pairing.bracket
#print axioms Nilsson.FiniteCycle.Pairing.full
