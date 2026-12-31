import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# CycleIsotropic

Bilinear forms are encoded as `B : V →ₗ[K] V →ₗ[K] K`.
Nondegeneracy means `∀ v, (∀ w, B v w = 0) → v = 0`.
The orthogonal complement of `M` is `LinearMap.ker (B.compl₂ M.subtype)`,
that is, `{v | ∀ m ∈ M, B v m = 0}`.
-/

namespace CycleIsotropic

open Module

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- Polarization: if `2 ≠ 0` and `B` is symmetric, quadratic isotropy of `M`
gives bilinear isotropy. -/
theorem polar_isotropic (h2 : (2 : K) ≠ 0) (B : V →ₗ[K] V →ₗ[K] K)
    (hsymm : ∀ u v, B u v = B v u) (M : Submodule K V)
    (hiso : ∀ m ∈ M, B m m = 0) : ∀ m ∈ M, ∀ m' ∈ M, B m m' = 0 := by
  intro m hm m' hm'
  have h := hiso (m + m') (M.add_mem hm hm')
  simp only [map_add, LinearMap.add_apply] at h
  have h1 := hiso m hm
  have h2' := hiso m' hm'
  have hs := hsymm m' m
  have : (2 : K) * B m m' = 0 := by linear_combination h - h1 - h2' - hs
  rcases mul_eq_zero.mp this with h' | h'
  · exact absurd h' h2
  · exact h'

/-- Finrank / injection proof that a totally isotropic subspace of half
dimension in a nondegenerate space equals its orthogonal complement.
The injection: `M^⊥ → Hom(C, K)`, with `C` a complement of `M`. -/
theorem orth_eq (B : V →ₗ[K] V →ₗ[K] K)
    (hnd : ∀ v, (∀ w, B v w = 0) → v = 0)
    (M : Submodule K V) (hiso : ∀ m ∈ M, ∀ m' ∈ M, B m m' = 0)
    (hdim : 2 * finrank K M = finrank K V) :
    LinearMap.ker (B.compl₂ M.subtype) = M := by
  set P : Submodule K V := LinearMap.ker (B.compl₂ M.subtype) with hP
  have memP : ∀ v, v ∈ P ↔ ∀ m ∈ M, B v m = 0 := by
    intro v
    rw [hP, LinearMap.mem_ker]
    constructor
    · intro h m hm
      have := LinearMap.congr_fun h ⟨m, hm⟩
      simpa using this
    · intro h
      ext ⟨m, hm⟩
      simpa using h m hm
  have hMP : M ≤ P := fun m hm => (memP m).2 (hiso m hm)
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl M
  have hsum : finrank K M + finrank K C = finrank K V := by
    first
    | exact Submodule.finrank_add_eq_of_isCompl hC
    | have h := Submodule.finrank_sup_add_finrank_inf_eq M C
      rw [hC.sup_eq_top, hC.inf_eq_bot] at h
      simp at h
      omega
  let θ : P →ₗ[K] (C →ₗ[K] K) := (B.compl₂ C.subtype).domRestrict P
  have hθ : Function.Injective θ := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro p hp
    rw [LinearMap.mem_ker] at hp
    have hpC : ∀ c ∈ C, B p c = 0 := by
      intro c hc
      have := LinearMap.congr_fun hp ⟨c, hc⟩
      simpa [θ] using this
    have hpM : ∀ m ∈ M, B p m = 0 := (memP p).1 p.2
    have hp0 : (p : V) = 0 := by
      apply hnd
      intro w
      have hw : w ∈ M ⊔ C := by rw [hC.sup_eq_top]; exact Submodule.mem_top
      obtain ⟨m, hm, c, hc, rfl⟩ := Submodule.mem_sup.mp hw
      rw [map_add, hpM m hm, hpC c hc, add_zero]
    exact Subtype.ext hp0
  have hle : finrank K P ≤ finrank K (C →ₗ[K] K) :=
    LinearMap.finrank_le_finrank_of_injective hθ
  have hdual : finrank K (C →ₗ[K] K) = finrank K C := by
    first
    | exact Subspace.dual_finrank_eq
    | exact Module.finrank_linearMap_self K K C
    | simp
  have hPM : finrank K P ≤ finrank K M := by omega
  exact (Submodule.eq_of_le_of_finrank_le hMP hPM).symm

/-- A vector orthogonal to such an `M` lies in `M`. -/
theorem mem_of_orth (B : V →ₗ[K] V →ₗ[K] K)
    (hnd : ∀ v, (∀ w, B v w = 0) → v = 0)
    (M : Submodule K V) (hiso : ∀ m ∈ M, ∀ m' ∈ M, B m m' = 0)
    (hdim : 2 * finrank K M = finrank K V)
    (x : V) (hx : ∀ m ∈ M, B x m = 0) : x ∈ M := by
  have hxP : x ∈ LinearMap.ker (B.compl₂ M.subtype) := by
    rw [LinearMap.mem_ker]
    ext ⟨m, hm⟩
    simpa using hx m hm
  rw [orth_eq B hnd M hiso hdim] at hxP
  exact hxP

/-- Main theorem (scope): `V` finite dimensional over a field with `2 ≠ 0`,
`B` symmetric nondegenerate, `M` totally isotropic (`B m m = 0` on `M`)
with `2 * dim M = dim V`. If `B (x+m) (x+m) = 0` for all `m ∈ M`, then `x ∈ M`. -/
theorem mem_of_isotropic_translates (h2 : (2 : K) ≠ 0) (B : V →ₗ[K] V →ₗ[K] K)
    (hsymm : ∀ u v, B u v = B v u)
    (hnd : ∀ v, (∀ w, B v w = 0) → v = 0)
    (M : Submodule K V) (hiso : ∀ m ∈ M, B m m = 0)
    (hdim : 2 * finrank K M = finrank K V)
    (x : V) (hx : ∀ m ∈ M, B (x + m) (x + m) = 0) : x ∈ M := by
  have hiso' := polar_isotropic h2 B hsymm M hiso
  apply mem_of_orth B hnd M hiso' hdim x
  intro m hm
  have h0 := hx 0 M.zero_mem
  have h1 := hx m hm
  simp only [add_zero] at h0
  simp only [map_add, LinearMap.add_apply] at h1
  have hmm := hiso m hm
  have hs := hsymm m x
  have h' : (2 : K) * B x m = 0 := by linear_combination h1 - h0 - hmm - hs
  rcases mul_eq_zero.mp h' with h'' | h''
  · exact absurd h'' h2
  · exact h''

/-- Variant (scope): ambient symmetric space `W`, subspace `D` on which `BW`
is nondegenerate, `M ≤ D` (as a submodule of `D`) totally isotropic with
`2 * dim M = dim D`. Let `x = d + e` with `d ∈ D` and `e ⊥ D`. If
`BW (x+m) (x+m) = 0` for all `m ∈ M`, then the `D`-component `d` lies in `M`. -/
theorem mem_of_isotropic_translates_orthSum {W : Type*} [AddCommGroup W] [Module K W]
    [FiniteDimensional K W]
    (h2 : (2 : K) ≠ 0) (BW : W →ₗ[K] W →ₗ[K] K) (hsymm : ∀ u v, BW u v = BW v u)
    (D : Submodule K W) (hnd : ∀ d ∈ D, (∀ d' ∈ D, BW d d' = 0) → d = 0)
    (M : Submodule K D) (hiso : ∀ m ∈ M, BW (m : W) (m : W) = 0)
    (hdim : 2 * finrank K M = finrank K D)
    (d : D) (e : W) (he : ∀ d' ∈ D, BW e d' = 0)
    (hx : ∀ m ∈ M, BW ((d : W) + e + (m : W)) ((d : W) + e + (m : W)) = 0) :
    d ∈ M := by
  let B : D →ₗ[K] D →ₗ[K] K := BW.compl₁₂ D.subtype D.subtype
  have hB : ∀ a b : D, B a b = BW a b := fun a b => rfl
  have hsymmB : ∀ a b : D, B a b = B b a := fun a b => hsymm (a : W) b
  have hndB : ∀ v : D, (∀ w : D, B v w = 0) → v = 0 := by
    intro v hv
    have hv0 := hnd v v.2 (fun d' hd' => hv ⟨d', hd'⟩)
    exact Subtype.ext hv0
  have hisoB : ∀ m ∈ M, B m m = 0 := fun m hm => hiso m hm
  have hiso' := polar_isotropic h2 B hsymmB M hisoB
  apply mem_of_orth B hndB M hiso' hdim d
  intro m hm
  rw [hB]
  have h0 := hx 0 M.zero_mem
  have h1 := hx m hm
  simp only [Submodule.coe_zero, ZeroMemClass.coe_zero, add_zero, map_add,
    LinearMap.add_apply] at h0
  simp only [map_add, LinearMap.add_apply] at h1
  have hcc := hiso m hm
  have hec := he (m : W) m.2
  have hce := hsymm (m : W) e
  have hca := hsymm (m : W) (d : W)
  have h' : (2 : K) * BW (d : W) (m : W) = 0 := by
    linear_combination h1 - h0 - hcc - hce - 2 * hec - hca
  rcases mul_eq_zero.mp h' with h'' | h''
  · exact absurd h'' h2
  · exact h''

end CycleIsotropic

#print axioms CycleIsotropic.orth_eq
#print axioms CycleIsotropic.mem_of_isotropic_translates
#print axioms CycleIsotropic.mem_of_isotropic_translates_orthSum
