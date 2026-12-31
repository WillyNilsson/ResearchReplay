module

public import Nilsson.AffinePathClass
public import Mathlib.RingTheory.Localization.BaseChange
public import Mathlib.RingTheory.Localization.FractionRing

/-!
Rationalization of the integral path quotient by an explicit tensor
product over the integers. Equality after rationalization is detected
by a nonzero multiplier. The based class map is extended over ℚ.
-/
@[expose] public section
noncomputable section
namespace Nilsson.Affine.Edge

open TensorProduct nonZeroDivisors

variable {I L : Type*} [DecidableEq I] [Fintype I] [Fintype L] {s : ℕ}

variable (A : L → AffineMap I s) (τ : Fin s → ℝ)

abbrev PathQuotient := Paths I ⧸ pathRelations A τ
abbrev RationalPaths := ℚ ⊗[ℤ] PathQuotient A τ

def rationalClass : Paths I →ₗ[ℤ] RationalPaths A τ :=
  (TensorProduct.mk ℤ ℚ _ 1).comp (pathRelations A τ).mkQ

omit [Fintype L] in
theorem rationalClass_eq (p q : Paths I) :
    rationalClass A τ p = rationalClass A τ q ↔
      ∃ z : ℤ, z ≠ 0 ∧ z • (p-q) ∈ pathRelations A τ := by
  let f := TensorProduct.mk ℤ ℚ (PathQuotient A τ) 1
  change f ((pathRelations A τ).mkQ p) = f ((pathRelations A τ).mkQ q) ↔ _
  rw [IsLocalizedModule.eq_iff_exists ℤ⁰ f]
  simp only [Submonoid.smul_def,← map_zsmul]
  simp only [Submodule.mkQ_apply,Submodule.Quotient.eq,← smul_sub]
  exact ⟨fun ⟨z,h⟩ => ⟨z,mem_nonZeroDivisors_iff_ne_zero.mp z.2,h⟩,
    fun ⟨z,hz,h⟩ => ⟨⟨z,mem_nonZeroDivisors_iff_ne_zero.mpr hz⟩,h⟩⟩

omit [DecidableEq I] in
theorem clear_denominators (u : L → I → ℚ) :
    ∃ (z : ℤ) (d : L → I → ℤ), z ≠ 0 ∧ z • u = rationalChain d := by
  obtain ⟨b,hb⟩ := IsLocalization.exist_integer_multiples ℤ⁰ Finset.univ
    (fun p : L × I => u p.1 p.2)
  have he (l : L) (i : I) : ∃ t : ℤ, (b : ℤ) • u l i = (t : ℚ) := by
    obtain ⟨t,ht⟩ := hb (l,i) (Finset.mem_univ _)
    exact ⟨t,by simpa using ht.symm⟩
  choose d hd using he
  exact ⟨b,d,mem_nonZeroDivisors_iff_ne_zero.mp b.2,funext fun l => funext (hd l)⟩

def rationalBased : (L → I → ℚ) →ₗ[ℚ] RationalPaths A τ where
  toFun u := ∑ l, ∑ i, u l i • rationalClass A τ
    (arc ((A l).move τ 0) 0 ((A l).tangent (Pi.single i 1)))
  map_add' u v := by simp only [Pi.add_apply,add_smul,Finset.sum_add_distrib]
  map_smul' z u := by
    simp only [Pi.smul_apply,smul_eq_mul,mul_smul,Finset.smul_sum,RingHom.id_apply]

theorem rationalBased_chain (d : L → I → ℤ) :
    rationalBased A τ (rationalChain d) = rationalClass A τ (based A τ d) := by
  simp only [rationalBased,LinearMap.coe_mk,AddHom.coe_mk,rationalChain,
    Int.cast_smul_eq_zsmul,based,map_sum]
  apply Finset.sum_congr rfl
  intro l _
  have he : (∑ i, d l i • Pi.single i (1 : ℤ)) = d l := by
    funext j
    simp [Finset.sum_apply,Pi.single_apply]
  simp only [← map_zsmul,← map_sum,he]

end Nilsson.Affine.Edge
