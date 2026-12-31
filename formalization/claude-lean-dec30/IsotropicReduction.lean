import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Isotropic reduction (abstract form of Lemma `reduction`)

`orth` is an arbitrary antitone involution on the lattice of subspaces of `V`
(e.g. the annihilator for a nondegenerate form; no characteristic assumption).
`P` is self-dual, `L = orth R ≤ R`. The quotient `R → W` with kernel `L` is
modelled by a surjective linear map `f : R →ₗ W` with `ker f = L ∩ R`
(pulled back to the subtype `R`).
-/

namespace IsotropicReduction

open Module

variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W]

lemma orth_sup (orth : Submodule K V → Submodule K V) (hanti : Antitone orth)
    (hinv : ∀ S, orth (orth S) = S) (A B : Submodule K V) :
    orth (A ⊔ B) = orth A ⊓ orth B := by
  apply le_antisymm
  · exact le_inf (hanti le_sup_left) (hanti le_sup_right)
  · have h1 : A ⊔ B ≤ orth (orth A ⊓ orth B) := by
      apply sup_le
      · calc A = orth (orth A) := (hinv A).symm
          _ ≤ orth (orth A ⊓ orth B) := hanti inf_le_left
      · calc B = orth (orth B) := (hinv B).symm
          _ ≤ orth (orth A ⊓ orth B) := hanti inf_le_right
    calc orth A ⊓ orth B = orth (orth (orth A ⊓ orth B)) := (hinv _).symm
      _ ≤ orth (A ⊔ B) := hanti h1

lemma orth_inf (orth : Submodule K V → Submodule K V) (hanti : Antitone orth)
    (hinv : ∀ S, orth (orth S) = S) (A B : Submodule K V) :
    orth (A ⊓ B) = orth A ⊔ orth B := by
  have h := orth_sup orth hanti hinv (orth A) (orth B)
  simp only [hinv] at h
  calc orth (A ⊓ B) = orth (orth (orth A ⊔ orth B)) := by rw [h]
    _ = orth A ⊔ orth B := hinv _

-- Scope: the two identities in V: orth(P ⊓ R) = P ⊔ L and R ⊓ orth(P ⊓ R) = (P ⊓ R) ⊔ L.
theorem orth_inf_eq (orth : Submodule K V → Submodule K V) (hanti : Antitone orth)
    (hinv : ∀ S, orth (orth S) = S) (P R : Submodule K V)
    (hP : orth P = P) (hLR : orth R ≤ R) :
    orth (P ⊓ R) = P ⊔ orth R ∧ R ⊓ orth (P ⊓ R) = (P ⊓ R) ⊔ orth R := by
  have h1 : orth (P ⊓ R) = P ⊔ orth R := by
    rw [orth_inf orth hanti hinv, hP]
  refine ⟨h1, ?_⟩
  rw [h1]
  apply le_antisymm
  · intro x hx
    obtain ⟨hxR, hxPL⟩ := Submodule.mem_inf.mp hx
    obtain ⟨p, hp, l, hl, rfl⟩ := Submodule.mem_sup.mp hxPL
    have hpR : p ∈ R := by
      have := R.sub_mem hxR (hLR hl)
      simpa using this
    exact Submodule.mem_sup.mpr ⟨p, Submodule.mem_inf.mpr ⟨hp, hpR⟩, l, hl, rfl⟩
  · exact le_inf (sup_le inf_le_right hLR) (sup_le_sup_right inf_le_left _)

/-- Preimage in `V` (inside `R`) of a subspace of the quotient `W`. -/
def lift (R : Submodule K V) (f : ↥R →ₗ[K] W) (X : Submodule K W) : Submodule K V :=
  (X.comap f).map R.subtype

/-- The reduced `P`: image of `P ∩ R` in `W`. -/
def reduce (R : Submodule K V) (f : ↥R →ₗ[K] W) (P : Submodule K V) : Submodule K W :=
  (P.comap R.subtype).map f

-- Scope: quotient assertion. The preimage of the reduced P is (P ⊓ R) ⊔ L, it is
-- self-dual in V, its annihilator inside R is itself, and the induced annihilator
-- of the reduced P in W is the reduced P.
theorem quotient_assertion (orth : Submodule K V → Submodule K V) (hanti : Antitone orth)
    (hinv : ∀ S, orth (orth S) = S) (P R : Submodule K V)
    (hP : orth P = P) (hLR : orth R ≤ R)
    (f : ↥R →ₗ[K] W) (hf : Function.Surjective f)
    (hker : LinearMap.ker f = (orth R).comap R.subtype) :
    lift R f (reduce R f P) = (P ⊓ R) ⊔ orth R ∧
    R ⊓ orth (lift R f (reduce R f P)) = lift R f (reduce R f P) ∧
    ((orth (lift R f (reduce R f P))).comap R.subtype).map f = reduce R f P ∧
    orth ((P ⊓ R) ⊔ orth R) = (P ⊓ R) ⊔ orth R := by
  obtain ⟨_, h2⟩ := orth_inf_eq orth hanti hinv P R hP hLR
  have hlift : lift R f (reduce R f P) = (P ⊓ R) ⊔ orth R := by
    unfold lift reduce
    rw [Submodule.comap_map_eq, hker, Submodule.map_sup, Submodule.map_comap_subtype,
      Submodule.map_comap_subtype, inf_comm R P, inf_eq_right.mpr hLR]
  have hQ : orth ((P ⊓ R) ⊔ orth R) = (P ⊓ R) ⊔ orth R := by
    rw [orth_sup orth hanti hinv, hinv R, inf_comm (orth (P ⊓ R)) R]
    exact h2
  have hb : R ⊓ orth (lift R f (reduce R f P)) = lift R f (reduce R f P) := by
    rw [hlift, hQ]
    exact inf_eq_right.mpr (sup_le inf_le_right hLR)
  refine ⟨hlift, hb, ?_, hQ⟩
  have hc : (orth (lift R f (reduce R f P))).comap R.subtype = (reduce R f P).comap f := by
    calc (orth (lift R f (reduce R f P))).comap R.subtype
        = (R ⊓ orth (lift R f (reduce R f P))).comap R.subtype := by
          rw [Submodule.comap_inf, Submodule.comap_subtype_self, top_inf_eq]
      _ = (lift R f (reduce R f P)).comap R.subtype := by rw [hb]
      _ = (reduce R f P).comap f :=
          Submodule.comap_map_eq_of_injective R.injective_subtype _
  rw [hc]
  exact Submodule.map_comap_eq_of_surjective hf _

lemma finrank_map_subtype {E : Type*} [AddCommGroup E] [Module K E]
    (p : Submodule K E) (X : Submodule K p) :
    finrank K (X.map p.subtype) = finrank K X :=
  (LinearEquiv.finrank_eq (Submodule.equivMapOfInjective p.subtype p.injective_subtype X)).symm

-- Scope: dimension count. If dim orth S + dim S = dim V for all S and
-- dim R = dim L + 2m, then dim((P ⊓ R) ⊔ L) = dim L + m and dim (reduced P) = m.
theorem finrank_reduce [FiniteDimensional K V]
    (orth : Submodule K V → Submodule K V) (hanti : Antitone orth)
    (hinv : ∀ S, orth (orth S) = S) (P R : Submodule K V)
    (hP : orth P = P) (hLR : orth R ≤ R)
    (f : ↥R →ₗ[K] W) (hf : Function.Surjective f)
    (hker : LinearMap.ker f = (orth R).comap R.subtype)
    (hdim : ∀ S : Submodule K V, finrank K (orth S) + finrank K S = finrank K V)
    (m : ℕ) (hR : finrank K R = finrank K (orth R) + 2 * m) :
    finrank K ↥((P ⊓ R) ⊔ orth R) = finrank K (orth R) + m ∧
    finrank K (reduce R f P) = m := by
  obtain ⟨hlift, -, -, hQ⟩ := quotient_assertion orth hanti hinv P R hP hLR f hf hker
  have hQdim : finrank K ↥((P ⊓ R) ⊔ orth R) = finrank K (orth R) + m := by
    have h1 := hdim ((P ⊓ R) ⊔ orth R)
    rw [hQ] at h1
    have h2 := hdim R
    omega
  refine ⟨hQdim, ?_⟩
  have hSdim : finrank K ((reduce R f P).comap f) = finrank K ↥((P ⊓ R) ⊔ orth R) := by
    rw [← hlift]
    unfold lift
    exact (finrank_map_subtype R _).symm
  have hker_le : LinearMap.ker f ≤ (reduce R f P).comap f := fun x hx => by
    rw [Submodule.mem_comap, LinearMap.mem_ker.mp hx]
    exact Submodule.zero_mem _
  have hkerdim : finrank K (LinearMap.ker f) = finrank K (orth R) := by
    have : (LinearMap.ker f).map R.subtype = orth R := by
      rw [hker, Submodule.map_comap_subtype, inf_eq_right.mpr hLR]
    rw [← this, finrank_map_subtype]
  have hrn := LinearMap.finrank_range_add_finrank_ker
    (f ∘ₗ ((reduce R f P).comap f).subtype)
  rw [LinearMap.range_comp, Submodule.range_subtype,
    Submodule.map_comap_eq_of_surjective hf, LinearMap.ker_comp] at hrn
  have hk2 : finrank K ((LinearMap.ker f).comap ((reduce R f P).comap f).subtype)
      = finrank K (LinearMap.ker f) := by
    rw [← finrank_map_subtype ((reduce R f P).comap f)
      ((LinearMap.ker f).comap ((reduce R f P).comap f).subtype),
      Submodule.map_comap_subtype, inf_eq_right.mpr hker_le]
  rw [hk2] at hrn
  omega

-- Scope: conclusion. Any m-dimensional subspace of W containing the reduced P equals it.
theorem reduce_eq_of_le [FiniteDimensional K V]
    (orth : Submodule K V → Submodule K V) (hanti : Antitone orth)
    (hinv : ∀ S, orth (orth S) = S) (P R : Submodule K V)
    (hP : orth P = P) (hLR : orth R ≤ R)
    (f : ↥R →ₗ[K] W) (hf : Function.Surjective f)
    (hker : LinearMap.ker f = (orth R).comap R.subtype)
    (hdim : ∀ S : Submodule K V, finrank K (orth S) + finrank K S = finrank K V)
    (m : ℕ) (hR : finrank K R = finrank K (orth R) + 2 * m)
    (U : Submodule K W) (hU : reduce R f P ≤ U) (hUd : finrank K U = m) :
    reduce R f P = U := by
  haveI : Module.Finite K W := Module.Finite.of_surjective f hf
  obtain ⟨-, hm⟩ := finrank_reduce orth hanti hinv P R hP hLR f hf hker hdim m hR
  exact Submodule.eq_of_le_of_finrank_eq hU (by rw [hm, hUd])

end IsotropicReduction

#print axioms IsotropicReduction.orth_inf_eq
#print axioms IsotropicReduction.quotient_assertion
#print axioms IsotropicReduction.finrank_reduce
#print axioms IsotropicReduction.reduce_eq_of_le
