import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# AdicDuality: finite linear algebra behind the finite-order dual obstruction equality

Background that is not formalized here: local duality on the two-dimensional
Gorenstein ring, after passing to finite local quotients, is assumed to be
represented by the algebraic dual `Module.Dual k V` of a finite-dimensional
vector space. Lengths become dimensions. Matlis annihilators become
`Submodule.dualAnnihilator`. This file does not formalize Matlis duality itself.
-/

namespace AdicDuality

open Module

variable {k : Type*} [Field k]
variable {V W : Type*} [AddCommGroup V] [Module k V] [FiniteDimensional k V]
  [AddCommGroup W] [Module k W] [FiniteDimensional k W]

/-- Scope: the exact duality statement (3) of §6 in finite linear-algebra form.
Take `L ≤ V`, `K ≤ W`, `D ≤ W^*` and `E ≤ V^*`. Assume `dim D = codim L` and
`dim E = codim K`, written additively. Assume `D` kills `K` and `E` kills `L`.
Then `codim L = codim K`. Moreover `D` is exactly the annihilator of `K` and
`E` is exactly the annihilator of `L`. -/
theorem dual_obstruction_equality
    (L : Submodule k V) (K : Submodule k W)
    (D : Submodule k (Dual k W)) (E : Submodule k (Dual k V))
    (hDdim : finrank k D + finrank k L = finrank k V)
    (hEdim : finrank k E + finrank k K = finrank k W)
    (hDK : ∀ f ∈ D, ∀ w ∈ K, f w = 0)
    (hEL : ∀ g ∈ E, ∀ v ∈ L, g v = 0) :
    finrank k V - finrank k L = finrank k W - finrank k K ∧
      D = K.dualAnnihilator ∧ E = L.dualAnnihilator := by
  have hD' : D ≤ K.dualAnnihilator := fun f hf =>
    (Submodule.mem_dualAnnihilator f).2 (hDK f hf)
  have hE' : E ≤ L.dualAnnihilator := fun g hg =>
    (Submodule.mem_dualAnnihilator g).2 (hEL g hg)
  have hK := Subspace.finrank_add_finrank_dualAnnihilator_eq K
  have hL := Subspace.finrank_add_finrank_dualAnnihilator_eq L
  have h1 : finrank k D ≤ finrank k K.dualAnnihilator := Submodule.finrank_mono hD'
  have h2 : finrank k E ≤ finrank k L.dualAnnihilator := Submodule.finrank_mono hE'
  refine ⟨by omega, ?_, ?_⟩
  · exact Submodule.eq_of_le_of_finrank_eq hD' (by omega)
  · exact Submodule.eq_of_le_of_finrank_eq hE' (by omega)

private theorem bound_fin_vector {S : Type*} [AddCommGroup S] [Module k S] [FiniteDimensional k S] (r : ℕ) :
    finrank k (Fin r → S) = r * finrank k S := by
  letI : Module.Free k S := Module.Free.of_divisionRing k S
  letI : ∀ _i : Fin r, Module.Free k S := fun _ => inferInstanceAs (Module.Free k S)
  rw [Module.finrank_pi_fintype]
  simp
/-- Scope: the multi-parameter bound of §7, `len D_i(F^∨) ≤ b_i · len(E/L_{i+1})`,
in finite linear-algebra form. Here `d` plays the role of `b_i`. Take a subspace
`M` of `Fin d → V^*` such that every component of every element annihilates `L`.
Then `dim M ≤ d · codim L`. -/
theorem multi_parameter_bound
    (L : Submodule k V) (d : ℕ) (M : Submodule k (Fin d → Dual k V))
    (hM : ∀ m ∈ M, ∀ i : Fin d, m i ∈ L.dualAnnihilator) :
    finrank k M ≤ d * (finrank k V - finrank k L) := by
  let f : M →ₗ[k] (Fin d → L.dualAnnihilator) :=
    LinearMap.pi (fun i => LinearMap.codRestrict L.dualAnnihilator
      ((LinearMap.proj i).comp M.subtype) (fun m => hM m.1 m.2 i))
  have hf : Function.Injective f := by
    intro a b hab
    apply Subtype.ext
    funext i
    exact congrArg Subtype.val (congrFun hab i)
  have h1 := LinearMap.finrank_le_finrank_of_injective hf
  have h2 : finrank k (Fin d → L.dualAnnihilator) = d * finrank k L.dualAnnihilator := by
    exact bound_fin_vector (k := k) (S := ↥L.dualAnnihilator) d
  have hL := Subspace.finrank_add_finrank_dualAnnihilator_eq L
  have h3 : finrank k L.dualAnnihilator = finrank k V - finrank k L := by omega
  rw [h2, h3] at h1
  exact h1

end AdicDuality

#print axioms AdicDuality.dual_obstruction_equality
#print axioms AdicDuality.multi_parameter_bound
