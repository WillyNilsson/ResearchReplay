module

public import Nilsson.KugaComm

/-! The two parity eigenspaces of the regular Clifford module are
isomorphic by right multiplication by a nonisotropic vector. -/
@[expose] public section
noncomputable section
namespace Nilsson.Kuga
open CliffordAlgebra Module LinearMap

variable {K T : Type*} [Field K] [AddCommGroup T] [Module K T]
    (Q : QuadraticForm K T)

local notation "C" => CliffordAlgebra Q

def graded (s : K) : Submodule K C :=
  LinearMap.ker (involute.toLinearMap - s • (1 : End K C))

theorem mem_parity (s : K) (x : C) : x ∈ graded Q s ↔ involute x = s • x := by
  rw [graded,mem_ker,LinearMap.sub_apply,sub_eq_zero]
  rfl

theorem flip_parity (s : K) (t : T) (x : C) (hx : x ∈ graded Q s) :
    x * ι Q t ∈ graded Q (-s) := by
  rw [mem_parity] at hx ⊢
  rw [map_mul,hx,involute_ι,mul_neg,smul_mul_assoc,neg_smul]

theorem back (t : T) (ht : Q t ≠ 0) (x : C) : (Q t)⁻¹ • (x * ι Q t * ι Q t) = x := by
  rw [mul_assoc,ι_sq_scalar,← Algebra.commutes,← Algebra.smul_def,inv_smul_smul₀ ht]

def exchange (s : K) (t : T) (ht : Q t ≠ 0) : graded Q s ≃ₗ[K] graded Q (-s) where
  toFun x := ⟨x.val * ι Q t,flip_parity Q s t x x.property⟩
  invFun y := ⟨(Q t)⁻¹ • (y.val * ι Q t),(graded Q s).smul_mem _ (by
    simpa only [neg_neg] using flip_parity Q (-s) t y y.property)⟩
  left_inv x := Subtype.ext (back Q t ht x)
  right_inv y := Subtype.ext ((smul_mul_assoc _ _ _).trans (back Q t ht y))
  map_add' x y := Subtype.ext (add_mul x.val y.val _)
  map_smul' a x := Subtype.ext (smul_mul_assoc a x.val _)

theorem exchange_equivariant (s : K) (t : T) (ht : Q t ≠ 0)
    (u : C ≃ₗ[K] C) (P : LinearMap.BilinForm K C) (hu : Compatible Q u P)
    (x : graded Q s) :
    ∃ y : graded Q s, y.val = u x ∧ (exchange Q s t ht y).val = u (exchange Q s t ht x) := by
  have he : u x ∈ graded Q s := by
    rw [mem_parity,← hu.parity,(mem_parity _ _ _).mp x.property,map_smul]
  exact ⟨⟨u x,he⟩,rfl,(hu.right x (ι Q t)).symm⟩

theorem nonisotropic [Nontrivial T] (hn : Regular Q) : ∃ t, Q t ≠ 0 := by
  by_contra! h
  obtain ⟨a,b,hab⟩ := exists_pair_ne T
  apply hab
  apply hn
  ext t
  simp only [Q.polarBilin_apply_apply,QuadraticMap.polar,h]

end Nilsson.Kuga
