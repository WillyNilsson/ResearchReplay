import Mathlib

/-!
Glue a common corrected Frobenius from components and descend to invariants.
Willy Nilsson, with substantial AI assistance. Research draft. No priority claim.
This file uses mathlib alone.
-/

set_option autoImplicit false
open Polynomial Module
namespace DoubleCover

section Linear
variable {k V W : Type} [Field k] [AddCommGroup V] [Module k V]
  [AddCommGroup W] [Module k W]

theorem intertwines (b : W →ₗ[k] V) (T : End k W) (U : End k V)
    (h : ∀ x, U (b x) = b (T x)) (p : k[X]) (x : W) :
    aeval U p (b x) = b (aeval T p x) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, LinearMap.add_apply, hp, hq]
  | monomial n a =>
    have power : (U ^ n) (b x) = b ((T ^ n) x) := by
      induction n with
      | zero => simp
      | succ n ih => rw [pow_succ', pow_succ' T, End.mul_apply, End.mul_apply, ih, h]
    rw [aeval_monomial, aeval_monomial, End.mul_apply, End.mul_apply, power]
    simp [Algebra.algebraMap_eq_smul_one]

/-- If the components have enough dimensions and can be told apart by
a scalar operator, they exhaust D. Thus the same squarefree polynomial
annihilates U on every vector of D. -/
theorem assemble {ι : Type} [Fintype ι] [FiniteDimensional k W]
    (D : Submodule k V) [FiniteDimensional k D]
    (hD : finrank k D ≤ finrank k W * Fintype.card ι)
    (S U : End k V) (T : End k W) (hT : T.IsSemisimple)
    (μ : ι → k) (hμ : Function.Injective μ)
    (b : ι → W →ₗ[k] V)
    (inj : ∀ i, Function.Injective (b i))
    (inside : ∀ i, LinearMap.range (b i) ≤ D)
    (sep : ∀ i, LinearMap.range (b i) ≤ S.eigenspace (μ i))
    (act : ∀ i x, U (b i x) = b i (T x)) :
    ∃ p : k[X], Squarefree p ∧ D ≤ LinearMap.ker (aeval U p) := by
  let B : (ι → W) →ₗ[k] V := ∑ i, (b i).comp (LinearMap.proj i)
  have evalB (x) : B x = ∑ i, b i (x i) := by
    simp [B, LinearMap.sum_apply]
  have independent : iSupIndep (fun i => LinearMap.range (b i)) :=
    (S.eigenspaces_iSupIndep.comp hμ).mono sep
  have one : Function.Injective B := by
    refine (injective_iff_map_eq_zero _).2 ?_
    intro x hx
    rw [evalB] at hx
    have hx' := (iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero _).mp independent
      Finset.univ (fun i => b i (x i)) (fun i _ => ⟨x i, rfl⟩) hx
    funext i
    exact inj i ((hx' i (Finset.mem_univ _)).trans (map_zero (b i)).symm)
  have onto : LinearMap.range B = D := by
    refine Submodule.eq_of_le_of_finrank_le ?_ ?_
    · rintro _ ⟨x, rfl⟩
      rw [evalB]
      exact D.sum_mem (fun i _ => inside i ⟨x i, rfl⟩)
    · rw [LinearMap.finrank_range_of_inj one, Module.finrank_pi_fintype]
      simpa [mul_comm] using hD
  refine ⟨minpoly k T, hT.minpoly_squarefree, ?_⟩
  rw [← onto]
  rintro _ ⟨x, rfl⟩
  rw [LinearMap.mem_ker, evalB, map_sum]
  exact Finset.sum_eq_zero fun i _ => by
    rw [intertwines (b i) T U (act i), minpoly.aeval, LinearMap.zero_apply, map_zero]

theorem restrict_semisimple {U : End k V} {D : Submodule k V}
    (h : ∃ p : k[X], Squarefree p ∧ D ≤ LinearMap.ker (aeval U p))
    {A : Submodule k V} (ha : A ≤ D) (F : End k V)
    (hF : ∀ x ∈ A, F x ∈ A) (agree : ∀ x ∈ A, U x = F x) :
    End.IsSemisimple (F.restrict hF) := by
  obtain ⟨p, hp, hk⟩ := h
  refine End.isSemisimple_of_squarefree_aeval_eq_zero hp ?_
  ext x
  exact (intertwines A.subtype (F.restrict hF) U
    (fun y => agree _ y.2) p x).symm.trans (LinearMap.mem_ker.mp (hk (ha x.2)))
theorem descend_injective [FiniteDimensional k V]
    (b : W →ₗ[k] V) (hb : Function.Injective b) (T : End k W) (U : End k V)
    (hu : U.IsSemisimple) (act : ∀ x, U (b x) = b (T x)) :
    T.IsSemisimple := by
  refine End.isSemisimple_of_squarefree_aeval_eq_zero hu.minpoly_squarefree ?_
  apply LinearMap.ext
  intro x
  apply hb
  rw [← intertwines b T U act, minpoly.aeval, LinearMap.zero_apply, LinearMap.zero_apply, map_zero]

theorem descend_periods {A : Submodule k W} {D : Submodule k V} [FiniteDimensional k D]
    (b : W →ₗ[k] V) (hb : Function.Injective b) (T : End k W) (U N : End k V)
    (act : ∀ x, U (b x) = b (T x))
    (stable : ∀ x ∈ D, U x ∈ D)
    (kernel : A.map b = D ⊓ LinearMap.ker N)
    (c : k) (twist : N * U = c • (U * N))
    (n : ℕ) (h : ∃ hU : ∀ x ∈ D, (U ^ n) x ∈ D, End.IsSemisimple ((U ^ n).restrict hU)) :
    ∃ hT : ∀ x ∈ A, (T ^ n) x ∈ A, End.IsSemisimple ((T ^ n).restrict hT) := by
  have inside (x) (hx : x ∈ A) : b x ∈ D ⊓ LinearMap.ker N :=
    kernel ▸ (show b x ∈ A.map b from ⟨x, hx, rfl⟩)
  have st : ∀ x ∈ A, T x ∈ A := by
    intro x hx
    obtain ⟨h1,h2⟩ := inside x hx
    have target : b (T x) ∈ A.map b := by
      rw [kernel, ← act]
      refine ⟨stable _ h1, LinearMap.mem_ker.mpr ?_⟩
      rw [← End.mul_apply, twist, LinearMap.smul_apply, End.mul_apply,
        LinearMap.mem_ker.mp h2, map_zero, smul_zero]
    obtain ⟨y, hy, he⟩ := target
    exact hb he ▸ hy
  have stn : ∀ x ∈ A, (T ^ n) x ∈ A := by
    intro x hx
    rw [End.pow_apply]
    exact (show Set.MapsTo T A A from fun _ h => st _ h).iterate n hx
  let j := (b.comp A.subtype).codRestrict D (fun x => (inside _ x.2).1)
  have hj : Function.Injective j := by
    intro x y he
    exact Subtype.ext (hb (congrArg Subtype.val he))
  obtain ⟨hU,ss⟩ := h
  refine ⟨stn, descend_injective j hj _ _ ss ?_⟩
  intro x
  apply Subtype.ext
  change (U ^ n) (b x.val) = b ((T ^ n) x.val)
  simpa only [map_pow, aeval_X] using intertwines b T U act (Polynomial.X ^ n) x.val

end Linear

/-- A single element separates all embeddings, each of which extends
to an automorphism of the chosen algebraic closure. -/
theorem separator {k L : Type} [Field k] [CharZero k] [Field L] [Algebra k L]
    [IsAlgClosed L] [Normal k L] (E : IntermediateField k L) [FiniteDimensional k E] :
    ∃ a ∈ E, ∃ τ : Fin (finrank k E) → (L ≃ₐ[k] L),
      Function.Injective (fun i => τ i a) := by
  classical
  let pb := Field.powerBasisOfFiniteOfSeparable k E
  let h := AlgHom.card_of_splits k E L (fun _ => IsAlgClosed.splits _)
  let e := (Fintype.equivFinOfCardEq h).symm
  let τ (i) := AlgEquiv.ofBijective ((e i).liftNormal L)
    (AlgHom.normal_bijective k L L _)
  refine ⟨pb.gen, pb.gen.2, τ, ?_⟩
  have eq (i) : τ i pb.gen = (e i) pb.gen := (e i).liftNormal_commutes L pb.gen
  intro i j h
  apply e.injective
  apply pb.algHom_ext
  exact (eq i).symm.trans (h.trans (eq j))

#print axioms DoubleCover.assemble
#print axioms DoubleCover.descend_periods
#print axioms DoubleCover.restrict_semisimple
#print axioms DoubleCover.separator
end DoubleCover
