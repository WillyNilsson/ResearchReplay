-- Module: QuarticDivision
-- Scope note (formalization of the "simple indefinite summand" step in
-- inputs/quartic.tex, lines 450-455):
--   * D is a finite-dimensional division algebra over a field F acting
--     compatibly on a finite F-space V, with finrank F V = p prime.
--   * We prove the dichotomy. Either algebraMap F D is surjective, so every
--     element of D (every "endomorphism") is a scalar. Or finrank F D = p,
--     V is a line over D, and every nonzero vector spans V over D.
--   * NOT formalized: the further claim that D is commutative (a field E of
--     degree p) in the second case. That argument uses the subfield generated
--     by a nonscalar element and a tower law over a subalgebra viewed as a
--     division ring. It is left out and is not assumed anywhere below.
--   * Nontriviality of V is not needed as a hypothesis, since it follows
--     from finrank F V being prime.
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Basis.VectorSpace

namespace QuarticDivision

open Module

/-- Tower law: `[D:F] * dim_D V = dim_F V`. -/
theorem finrank_tower (F D V : Type*) [Field F] [DivisionRing D] [Algebra F D]
    [AddCommGroup V] [Module F V] [Module D V] [IsScalarTower F D V]
    [FiniteDimensional F D] [FiniteDimensional F V] :
    finrank F D * finrank D V = finrank F V := by
  have : Module.Finite D V := Module.Finite.of_restrictScalars_finite F D V
  exact Module.finrank_mul_finrank F D V

-- Scope: prime-dimension dichotomy for a division algebra D acting on V.
-- Either all of D is scalar, or [D:F] = p and V is a D-line spanned by
-- any nonzero vector. Commutativity of D is not proved here.
theorem prime_dichotomy (F D V : Type*) [Field F] [DivisionRing D] [Algebra F D]
    [AddCommGroup V] [Module F V] [Module D V] [IsScalarTower F D V]
    [FiniteDimensional F D] [FiniteDimensional F V]
    (p : ℕ) (hp : p.Prime) (hV : finrank F V = p) :
    Function.Surjective (algebraMap F D) ∨
      (finrank F D = p ∧ finrank D V = 1 ∧
        ∀ v : V, v ≠ 0 → ∀ w : V, ∃ d : D, d • v = w) := by
  have : Module.Finite D V := Module.Finite.of_restrictScalars_finite F D V
  have h := finrank_tower F D V
  rw [hV] at h
  rcases hp.eq_one_or_self_of_dvd (finrank F D) (Dvd.intro _ h) with h1 | h1
  · left
    intro d
    obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' (1 : D) one_ne_zero).mp h1 d
    exact ⟨c, by rw [Algebra.algebraMap_eq_smul_one]; exact hc⟩
  · right
    have hb : finrank D V = 1 := by
      rw [h1] at h
      exact Nat.eq_of_mul_eq_mul_left hp.pos (by rw [mul_one]; exact h)
    refine ⟨h1, hb, ?_⟩
    intro v hv w
    exact (finrank_eq_one_iff_of_nonzero' v hv).mp hb w

end QuarticDivision

#print axioms QuarticDivision.finrank_tower
#print axioms QuarticDivision.prime_dichotomy
