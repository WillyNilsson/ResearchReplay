import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# MumfordRankTransfer

Linear-algebra skeleton of two steps in the manuscript.

## Proposition `support` (pencil support descent)

The geometric inputs are isolated as explicit hypotheses:

* `pull : Hamb → Hcov` is pullback of ambient classes `H³(X³)` to the
  covering family `𝒵'`.
* `resCov : Hcov → HopenCov` is restriction to the complement of the
  divisors `D_i` on the cover.
* `resAmb : Hamb → Hdown` is restriction to the open downstairs.
* `pullOpen : Hdown → HopenCov` is pullback on that open, and
  `trace ∘ pullOpen = d • id` with `d ≠ 0`. This is the trace of a finite
  étale map of degree `d`.
* Commutativity holds: `pullOpen ∘ resAmb = resCov ∘ pull`.
* Classes of `P` pull back into the invariant subspace `Inv`.
* `Inv` is spanned by the finitely many maps `c i`, each killed by
  restriction (`resCov ∘ c i = 0`). Here `c i` is the cup product
  `β ↦ f'^*β ∪ [D_i]`.

The Leray, Lefschetz (1,1) and Hilbert-scheme arguments producing these
hypotheses are NOT formalized. They enter only as assumptions.

## Lemma `algebraic` (the lifting step)

We prove that a composition of surjective linear maps `(Π_j E_j) → M → P`
has a linear right inverse, and that every linear map into `P` factors
through it. The Hodge-theoretic content is NOT formalized: this would
require semisimplicity of polarizable Hodge structures, so that lifts can
be chosen as Hodge maps. Only plain vector spaces are treated.
-/

namespace MumfordRankTransfer

variable {K : Type*} [Field K]

/-- A finite sum of cup-product classes, each killed by restriction,
is killed by restriction (explicit finite-sum argument). -/
theorem restrict_vanishes_of_finite_sum
    {Hcov HopenCov : Type*}
    [AddCommGroup Hcov] [Module K Hcov] [AddCommGroup HopenCov] [Module K HopenCov]
    {ι : Type*} [Fintype ι] {B : ι → Type*}
    [∀ i, AddCommGroup (B i)] [∀ i, Module K (B i)]
    (c : ∀ i, B i →ₗ[K] Hcov) (resCov : Hcov →ₗ[K] HopenCov)
    (hkill : ∀ i, resCov ∘ₗ c i = 0) (b : ∀ i, B i) :
    resCov (∑ i, c i (b i)) = 0 := by
  rw [map_sum]
  apply Finset.sum_eq_zero
  intro i _
  have := LinearMap.congr_fun (hkill i) (b i)
  simpa using this

/-- Scope: abstract support descent (Proposition `support`), with the
invariant classes on the cover given as explicit finite sums of
cup-product images. Conclusion: every class of `P` restricts to zero on
the open downstairs, so it is supported on the closed complement. -/
theorem support_descent
    {Hamb Hcov Hdown HopenCov : Type*}
    [AddCommGroup Hamb] [Module K Hamb] [AddCommGroup Hcov] [Module K Hcov]
    [AddCommGroup Hdown] [Module K Hdown] [AddCommGroup HopenCov] [Module K HopenCov]
    (pull : Hamb →ₗ[K] Hcov) (resCov : Hcov →ₗ[K] HopenCov)
    (resAmb : Hamb →ₗ[K] Hdown) (pullOpen : Hdown →ₗ[K] HopenCov)
    (trace : HopenCov →ₗ[K] Hdown) (d : K) (hd : d ≠ 0)
    (htrace : ∀ y, trace (pullOpen y) = d • y)
    (hcomm : ∀ x, pullOpen (resAmb x) = resCov (pull x))
    (P : Submodule K Hamb) (Inv : Submodule K Hcov)
    (hinv : ∀ x ∈ P, pull x ∈ Inv)
    {ι : Type*} [Fintype ι] {B : ι → Type*}
    [∀ i, AddCommGroup (B i)] [∀ i, Module K (B i)]
    (c : ∀ i, B i →ₗ[K] Hcov)
    (hspan : ∀ z ∈ Inv, ∃ b : ∀ i, B i, z = ∑ i, c i (b i))
    (hkill : ∀ i, resCov ∘ₗ c i = 0) :
    ∀ x ∈ P, resAmb x = 0 := by
  intro x hx
  obtain ⟨b, hb⟩ := hspan _ (hinv x hx)
  have h1 : resCov (pull x) = 0 := by
    rw [hb]
    exact restrict_vanishes_of_finite_sum c resCov hkill b
  have h2 : d • resAmb x = 0 := by
    rw [← htrace, hcomm, h1, map_zero]
  exact (smul_eq_zero.mp h2).resolve_left hd

/-- Scope: the same support descent, with the spanning hypothesis phrased
as `Inv ≤ ⨆ i, range (c i)` (span of the images of the cup-product maps). -/
theorem support_descent_span
    {Hamb Hcov Hdown HopenCov : Type*}
    [AddCommGroup Hamb] [Module K Hamb] [AddCommGroup Hcov] [Module K Hcov]
    [AddCommGroup Hdown] [Module K Hdown] [AddCommGroup HopenCov] [Module K HopenCov]
    (pull : Hamb →ₗ[K] Hcov) (resCov : Hcov →ₗ[K] HopenCov)
    (resAmb : Hamb →ₗ[K] Hdown) (pullOpen : Hdown →ₗ[K] HopenCov)
    (trace : HopenCov →ₗ[K] Hdown) (d : K) (hd : d ≠ 0)
    (htrace : ∀ y, trace (pullOpen y) = d • y)
    (hcomm : ∀ x, pullOpen (resAmb x) = resCov (pull x))
    (P : Submodule K Hamb) (Inv : Submodule K Hcov)
    (hinv : ∀ x ∈ P, pull x ∈ Inv)
    {ι : Type*} {B : ι → Type*}
    [∀ i, AddCommGroup (B i)] [∀ i, Module K (B i)]
    (c : ∀ i, B i →ₗ[K] Hcov)
    (hspan : Inv ≤ ⨆ i, LinearMap.range (c i))
    (hkill : ∀ i, resCov ∘ₗ c i = 0) :
    ∀ x ∈ P, resAmb x = 0 := by
  intro x hx
  have hle : (⨆ i, LinearMap.range (c i)) ≤ LinearMap.ker resCov :=
    iSup_le fun i => LinearMap.range_le_ker_iff.mpr (hkill i)
  have h1 : resCov (pull x) = 0 :=
    LinearMap.mem_ker.mp (hle (hspan (hinv x hx)))
  have h2 : d • resAmb x = 0 := by
    rw [← htrace, hcomm, h1, map_zero]
  exact (smul_eq_zero.mp h2).resolve_left hd

/-- Scope: linear-algebra part of Lemma `algebraic`. The divisorial
`⊕_j H¹(B_j)` is modelled as `Π_j E j`. A composition of surjections from
it through `M` onto the summand `P` has a linear right inverse, and every
linear map `A → P` factors through the composition. No Hodge structure is
involved. -/
theorem divisorial_lift
    {J : Type*} {E : J → Type*} [∀ j, AddCommGroup (E j)] [∀ j, Module K (E j)]
    {M P A : Type*}
    [AddCommGroup M] [Module K M] [AddCommGroup P] [Module K P]
    [AddCommGroup A] [Module K A]
    (g : (∀ j, E j) →ₗ[K] M) (h : M →ₗ[K] P)
    (hg : Function.Surjective g) (hh : Function.Surjective h) :
    ∃ s : P →ₗ[K] (∀ j, E j), (h ∘ₗ g) ∘ₗ s = LinearMap.id ∧
      ∀ φ : A →ₗ[K] P, ∃ ψ : A →ₗ[K] (∀ j, E j), (h ∘ₗ g) ∘ₗ ψ = φ := by
  have hs : Function.Surjective (h ∘ₗ g) := by
    rw [LinearMap.coe_comp]
    exact hh.comp hg
  obtain ⟨s, hs'⟩ :=
    Module.projective_lifting_property (h ∘ₗ g) (LinearMap.id : P →ₗ[K] P) hs
  refine ⟨s, hs', fun φ => ⟨s ∘ₗ φ, ?_⟩⟩
  rw [← LinearMap.comp_assoc, hs', LinearMap.id_comp]

end MumfordRankTransfer

#print axioms MumfordRankTransfer.support_descent
#print axioms MumfordRankTransfer.support_descent_span
#print axioms MumfordRankTransfer.divisorial_lift
