module

public import Nilsson.KugaCenter
public import Mathlib.LinearAlgebra.CliffordAlgebra.Contraction
public import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-! Regular Clifford module and even center, over a characteristic-zero
field with arbitrary nondegenerate quadratic form. -/
@[expose] public section
noncomputable section
namespace Nilsson.Kuga
open CliffordAlgebra Module LinearMap

variable {K T : Type*} [Field K] [CharZero K] [AddCommGroup T] [Module K T]
    [FiniteDimensional K T] (Q : QuadraticForm K T)

def basis : Basis (Finset (Fin (finrank K T))) K (CliffordAlgebra Q) :=
  letI : Invertible (2:K) := invertibleOfNonzero two_ne_zero
  (Module.finBasis K T).ExteriorAlgebra.map (equivExterior Q).symm

theorem finite : FiniteDimensional K (CliffordAlgebra Q) :=
  Module.Finite.of_basis (basis Q)

theorem size : finrank K (CliffordAlgebra Q) = 2^finrank K T := by
  rw [finrank_eq_card_basis (basis Q),Fintype.card_finset,Fintype.card_fin]

theorem size_ne_zero : (finrank K (CliffordAlgebra Q) : K) ≠ 0 := by
  rw [size]
  exact Nat.cast_ne_zero.mpr (pow_ne_zero _ (by decide))

def Regular := Function.Injective Q.polarBilin

omit [CharZero K] [FiniteDimensional K T] in
theorem polar_symm : Q.polarBilin.IsSymm := by
  constructor
  intro x y
  exact QuadraticMap.polar_comm _ _ _

omit [CharZero K] [FiniteDimensional K T] in
theorem Regular.injective [Nontrivial (CliffordAlgebra Q)] (hn : Regular Q) :
    Function.Injective (ι Q) := by
  intro x y e
  apply hn
  ext t
  apply (algebraMap K (CliffordAlgebra Q)).injective
  rw [Q.polarBilin_apply_apply,Q.polarBilin_apply_apply,
    ← ι_mul_ι_add_swap,← ι_mul_ι_add_swap,e]

theorem even_center (hn : Regular Q) {x : CliffordAlgebra Q} (he : involute x = x)
    (hc : ∀ t, x * ι Q t = ι Q t * x) :
    ∃ c : K, algebraMap K _ c = x := by
  let : Invertible (2:K) := invertibleOfNonzero two_ne_zero
  obtain ⟨b,hb⟩ := BilinForm.exists_orthogonal_basis (polar_symm Q)
  refine scalar_basis Q b (fun i j h => Q.isOrtho_polarBilin.mp (hb h)) ?_ he hc
  intro i hi
  apply b.ne_zero i
  apply hn
  rw [map_zero]
  apply b.ext
  intro j
  rw [LinearMap.zero_apply]
  by_cases e : i = j
  · subst j
    rw [Q.polarBilin_apply_apply,Q.polar_self,hi,smul_zero]
  exact hb e

end Nilsson.Kuga
