import PairDefect
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace PairBlock

open Module PairDefect

variable {K U : Type*} [Field K] [AddCommGroup U] [Module K U] [FiniteDimensional K U]

/-- Scope: the "missing identity block" reformulation (Section 3).
A subspace `H` with `dim H ≥ r` and `H ∩ E H = 0` exists iff there are `r` vectors
`v j` and `r` forms `f i` with `f i (v j) = δ_{ij}` and `f i (A v j) = 0` for all `A ∈ E`.
This part needs no closure hypothesis on `E`; the case `r = 0` is included. -/
theorem block_iff_disjoint (E : Submodule K (Module.End K U)) (r : ℕ) :
    (∃ H : Submodule K U, r ≤ finrank K H ∧ Disjoint H (EC E H)) ↔
      ∃ v : Fin r → U, ∃ f : Fin r → Module.Dual K U,
        (∀ i j, f i (v j) = if i = j then 1 else 0) ∧
        ∀ A ∈ E, ∀ i j, f i (A (v j)) = 0 := by
  constructor
  · rintro ⟨H, hr, hdis⟩
    let b := Module.finBasis K H
    let v : Fin r → U := fun j => (b (Fin.castLE hr j) : U)
    have hvH : ∀ j, v j ∈ H := fun j => (b (Fin.castLE hr j)).2
    have hv : LinearIndependent K v := by
      have h1 := (b.linearIndependent.comp (Fin.castLE hr)
        (Fin.castLE_injective hr)).map' H.subtype (Submodule.ker_subtype H)
      exact h1
    have hw : LinearIndependent K ((EC E H).mkQ ∘ v) := by
      apply hv.map
      rw [Submodule.ker_mkQ]
      apply hdis.mono_left
      rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      exact hvH j
    have hext : ∀ i : Fin r, ∃ g : (U ⧸ EC E H) →ₗ[K] K,
        g.comp (Submodule.span K (Set.range ((EC E H).mkQ ∘ v))).subtype
          = (Basis.span hw).coord i :=
      fun i => LinearMap.exists_extend ((Basis.span hw).coord i)
    choose g hg using hext
    refine ⟨v, fun i => (g i).comp (EC E H).mkQ, ?_, ?_⟩
    · intro i j
      have h1 : (EC E H).mkQ (v j) = ((Basis.span hw j : _) : U ⧸ EC E H) := by
        rw [Basis.span_apply]
        rfl
      have h2 : g i ((Basis.span hw j : _) : U ⧸ EC E H)
          = (Basis.span hw).coord i (Basis.span hw j) :=
        LinearMap.congr_fun (hg i) (Basis.span hw j)
      show g i ((EC E H).mkQ (v j)) = _
      rw [h1, h2, Basis.coord_apply, Basis.repr_self, Finsupp.single_apply]
      rcases eq_or_ne i j with h | h
      · subst h; simp
      · simp [h, Ne.symm h]
    · intro A hA i j
      show g i ((EC E H).mkQ (A (v j))) = 0
      have hk : A (v j) ∈ LinearMap.ker (EC E H).mkQ := by
        rw [Submodule.ker_mkQ]
        exact apply_mem_EC E H hA (hvH j)
      rw [LinearMap.mem_ker.mp hk, map_zero]
  · rintro ⟨v, f, hfv, hfA⟩
    have hv : LinearIndependent K v := by
      rw [Fintype.linearIndependent_iff]
      intro c hc i
      have h := congrArg (f i) hc
      rw [map_zero] at h
      simpa [map_sum, hfv] using h
    refine ⟨Submodule.span K (Set.range v), ?_, ?_⟩
    · rw [finrank_span_eq_card hv, Fintype.card_fin]
    · have hEC : EC E (Submodule.span K (Set.range v)) ≤ ⨅ i, LinearMap.ker (f i) := by
        unfold EC
        rw [Submodule.span_le]
        rintro _ ⟨A, hA, w, hw, rfl⟩
        have hw' : Submodule.span K (Set.range v) ≤ ⨅ i, LinearMap.ker ((f i).comp A) := by
          rw [Submodule.span_le]
          rintro _ ⟨j, rfl⟩
          simp only [SetLike.mem_coe, Submodule.mem_iInf, LinearMap.mem_ker,
            LinearMap.comp_apply]
          intro i
          exact hfA A hA i j
        have h := hw' hw
        simp only [Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.comp_apply] at h
        simp only [SetLike.mem_coe, Submodule.mem_iInf, LinearMap.mem_ker]
        exact h
      rw [Submodule.disjoint_def]
      intro x hx hx2
      rw [Submodule.mem_span_range_iff_exists_fun] at hx
      obtain ⟨c, rfl⟩ := hx
      have h0 : ∀ i, c i = 0 := by
        intro i
        have h := hEC hx2
        rw [Submodule.mem_iInf] at h
        have h' := LinearMap.mem_ker.mp (h i)
        simpa [map_sum, hfv] using h'
      simp [h0]

/-- Scope: full threshold form of the paper's equivalence: for multiplicatively closed `E`,
`max_C (dim C - dim EC) ≥ r` iff there are `r` vectors and `r` forms forming a
missing identity block. Combines `PairDefect.main` with `block_iff_disjoint`. -/
theorem main (E : Submodule K (Module.End K U))
    (hE : ∀ A ∈ E, ∀ B ∈ E, A * B ∈ E) (r : ℕ) :
    (∃ C : Submodule K U, r + finrank K (EC E C) ≤ finrank K C) ↔
      ∃ v : Fin r → U, ∃ f : Fin r → Module.Dual K U,
        (∀ i j, f i (v j) = if i = j then 1 else 0) ∧
        ∀ A ∈ E, ∀ i j, f i (A (v j)) = 0 :=
  (PairDefect.main E hE r).trans (block_iff_disjoint E r)

end PairBlock

#print axioms PairBlock.block_iff_disjoint
#print axioms PairBlock.main
