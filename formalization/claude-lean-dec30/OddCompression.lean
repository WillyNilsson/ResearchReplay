import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# OddCompression

The rank cost of restricting a linear map to a subspace and then projecting.
This works over an arbitrary field, in finite dimension.
For `S : U → V`, a subspace `E ≤ U` and a linear map `P : V → W`:

  rank S ≤ rank (P ∘ S ∘ E.subtype) + codim E + dim ker P.

We then deduce the unnormalized form of bound (3) of the manuscript:
  rank S ≤ 2 d + 2 (b - c)
when `dim U = b`, `dim E = c` (codimension `b - c`), `dim ker P = b - c`, and the
compressed map has rank `≤ 2 d`.

The inequality `rank T ≤ 2 b_{m,r-1}` (here `≤ 2 d`) comes from the trace argument of
Section 4. It is *not* proved here and enters only as the hypothesis `hT`.
-/

namespace OddCompression

open Module LinearMap

variable {K U V W X : Type*} [Field K]
  [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] [AddCommGroup X] [Module K X]

/-- Restricting to a subspace loses at most its codimension in rank. -/
lemma rank_restrict [FiniteDimensional K U] [FiniteDimensional K V]
    (S : U →ₗ[K] V) (E : Submodule K U) :
    finrank K (range S) ≤
      finrank K (range (S ∘ₗ E.subtype)) + (finrank K U - finrank K E) := by
  obtain ⟨F, hF⟩ := Submodule.exists_isCompl E
  have hdim := Submodule.finrank_add_eq_of_isCompl hF
  have h1 : range S = (range (S ∘ₗ E.subtype)) ⊔ F.map S := by
    rw [LinearMap.range_comp, Submodule.range_subtype, ← Submodule.map_sup,
      hF.sup_eq_top, ← LinearMap.range_eq_map]
  have h2 := Submodule.finrank_add_le_finrank_add_finrank
    (range (S ∘ₗ E.subtype)) (F.map S)
  have h3 : finrank K (F.map S) ≤ finrank K F := by
    apply Submodule.finrank_map_le
  rw [h1]
  omega

/-- Composing with a projection loses at most the dimension of its kernel in rank. -/
lemma rank_project [FiniteDimensional K V] (T : X →ₗ[K] V) (P : V →ₗ[K] W) :
    finrank K (range T) ≤ finrank K (range (P ∘ₗ T)) + finrank K (ker P) := by
  have hr : range (P ∘ₗ T) = range (P ∘ₗ (range T).subtype) := by
    rw [LinearMap.range_comp, LinearMap.range_comp, Submodule.range_subtype]
  have hn := LinearMap.finrank_range_add_finrank_ker (P ∘ₗ (range T).subtype)
  have hle : (ker (P ∘ₗ (range T).subtype)).map (range T).subtype ≤ ker P := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.mp hx
    simp only [LinearMap.mem_ker, LinearMap.comp_apply] at hy ⊢
    exact hy
  have hinj : Function.Injective (range T).subtype :=
    fun a b h => Subtype.ext (by simpa using h)
  have heq : finrank K (ker (P ∘ₗ (range T).subtype)) =
      finrank K ((ker (P ∘ₗ (range T).subtype)).map (range T).subtype) :=
    (Submodule.equivMapOfInjective _ hinj _).finrank_eq
  have hm : finrank K ((ker (P ∘ₗ (range T).subtype)).map (range T).subtype)
      ≤ finrank K (ker P) := Submodule.finrank_mono hle
  rw [hr]
  omega

-- Scope: the general rank-cost inequality for restriction followed by projection.
-- This holds over any field, for finite-dimensional U and V. No hypotheses on ranks are used.
theorem rank_le_compressed [FiniteDimensional K U] [FiniteDimensional K V]
    (S : U →ₗ[K] V) (E : Submodule K U) (P : V →ₗ[K] W) :
    finrank K (range S) ≤
      finrank K (range (P ∘ₗ S ∘ₗ E.subtype)) + (finrank K U - finrank K E)
        + finrank K (ker P) := by
  have h1 := rank_restrict S E
  have h2 := rank_project (S ∘ₗ E.subtype) P
  omega

-- Scope: unnormalized bound (3).
-- Assumptions: dim U = dim V = b, codim E = b - c, dim ker P = b - c, rank of compressed map ≤ 2d.
-- Conclusion: rank S ≤ 2d + 2(b - c).
-- The hypothesis hT (the trace-argument bound rk T ≤ 2 b_{m,r-1}) is external input.
theorem bound3_unnormalized [FiniteDimensional K U] [FiniteDimensional K V]
    (S : U →ₗ[K] V) (E : Submodule K U) (P : V →ₗ[K] W) (b c d : ℕ)
    (hU : finrank K U = b) (_hV : finrank K V = b)
    (hE : finrank K E = c) (hker : finrank K (ker P) = b - c)
    (hT : finrank K (range (P ∘ₗ S ∘ₗ E.subtype)) ≤ 2 * d) :
    finrank K (range S) ≤ 2 * d + 2 * (b - c) := by
  have h := rank_le_compressed S E P
  omega

end OddCompression

#print axioms OddCompression.rank_le_compressed
#print axioms OddCompression.bound3_unnormalized
