import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# OrbitPrime

Formalization of the linear-algebra component of the reduction step in the source
(orbit.tex, lines 409–417): on `Hom(U, V)` with the sandwich product
`a ⋆ b = a ∘ η ∘ b`, the map `a ↦ η ∘ a |_{im η}` lands in `End(im η)`. It is
multiplicative and surjective (via linear splittings over a field). Its kernel is
`{a | η ∘ a ∘ η = 0}`, and the kernel has cube zero.

We treat a single summand `Hom(U^i, V^i)`. The direct sum over `i` follows
componentwise and is not formalized here.
-/

namespace OrbitPrime

variable {K V U : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup U] [Module K U]

/-- Sandwich product `a ⋆ b = a ∘ η ∘ b` on linear maps `U → V`. -/
def star (η : V →ₗ[K] U) (a b : U →ₗ[K] V) : U →ₗ[K] V :=
  a.comp (η.comp b)

/-- The projection `ρ(a) = η ∘ a` restricted to `range η`, as an endomorphism of `range η`. -/
def rho (η : V →ₗ[K] U) (a : U →ₗ[K] V) :
    LinearMap.range η →ₗ[K] LinearMap.range η :=
  LinearMap.codRestrict (LinearMap.range η) ((η.comp a).comp (LinearMap.range η).subtype)
    (fun x => LinearMap.mem_range_self η (a x))

theorem rho_apply (η : V →ₗ[K] U) (a : U →ₗ[K] V) (x : LinearMap.range η) :
    ((rho η a x : LinearMap.range η) : U) = η (a x) := rfl

-- Scope: associativity of the sandwich product.
theorem star_assoc (η : V →ₗ[K] U) (a b c : U →ₗ[K] V) :
    star η (star η a b) c = star η a (star η b c) :=
  LinearMap.ext fun _ => rfl

-- Scope: ρ is additive.
theorem rho_add (η : V →ₗ[K] U) (a b : U →ₗ[K] V) :
    rho η (a + b) = rho η a + rho η b := by
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  show η ((a + b) x) = η (a x) + η (b x)
  rw [LinearMap.add_apply, map_add]

-- Scope: ρ is multiplicative, i.e. ρ(a ⋆ b) = ρ(a) ∘ ρ(b).
theorem rho_star (η : V →ₗ[K] U) (a b : U →ₗ[K] V) :
    rho η (star η a b) = (rho η a).comp (rho η b) :=
  LinearMap.ext fun _ => Subtype.ext rfl

-- Scope: the kernel of ρ is exactly the set of `a` with `η ∘ a ∘ η = 0`.
theorem rho_eq_zero_iff (η : V →ₗ[K] U) (a : U →ₗ[K] V) :
    rho η a = 0 ↔ η.comp (a.comp η) = 0 := by
  constructor
  · intro h
    apply LinearMap.ext
    intro v
    have h2 := congrArg Subtype.val
      (LinearMap.congr_fun h ⟨η v, LinearMap.mem_range_self η v⟩)
    show η (a (η v)) = 0
    exact h2
  · intro h
    apply LinearMap.ext
    rintro ⟨x, ⟨v, rfl⟩⟩
    apply Subtype.ext
    have h2 : η (a (η v)) = 0 := LinearMap.congr_fun h v
    show η (a (η v)) = 0
    exact h2

-- Scope: if the middle factor lies in ker ρ, the triple product vanishes.
theorem star_star_eq_zero_of_mid (η : V →ₗ[K] U) (a b c : U →ₗ[K] V)
    (hb : rho η b = 0) : star η (star η a b) c = 0 := by
  have hb' := (rho_eq_zero_iff η b).1 hb
  apply LinearMap.ext
  intro u
  have h2 : η (b (η (c u))) = 0 := LinearMap.congr_fun hb' (c u)
  show a (η (b (η (c u)))) = 0
  rw [h2, map_zero]

-- Scope: the kernel of ρ has cube zero; any three kernel elements multiply to 0.
theorem kernel_cube_zero (η : V →ₗ[K] U) (a b c : U →ₗ[K] V)
    (_ha : rho η a = 0) (hb : rho η b = 0) (_hc : rho η c = 0) :
    star η (star η a b) c = 0 :=
  star_star_eq_zero_of_mid η a b c hb

-- Scope: ρ is surjective onto End(range η). This uses a linear splitting of η onto its
-- range and a projection of U onto range η, both of which exist over a field.
theorem rho_surjective (η : V →ₗ[K] U)
    (f : LinearMap.range η →ₗ[K] LinearMap.range η) : ∃ a, rho η a = f := by
  obtain ⟨p, hp⟩ := LinearMap.exists_leftInverse_of_injective
    (LinearMap.range η).subtype (Submodule.ker_subtype _)
  obtain ⟨s, hs⟩ := LinearMap.exists_rightInverse_of_surjective
    η.rangeRestrict (LinearMap.range_rangeRestrict η)
  refine ⟨s.comp (f.comp p), ?_⟩
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  have h1 : p (x : U) = x := LinearMap.congr_fun hp x
  have h2 : η.rangeRestrict (s (f x)) = f x := LinearMap.congr_fun hs (f x)
  show η (s (f (p (x : U)))) = (f x : U)
  rw [h1]
  exact congrArg Subtype.val h2

end OrbitPrime

#print axioms OrbitPrime.star_assoc
#print axioms OrbitPrime.rho_star
#print axioms OrbitPrime.rho_eq_zero_iff
#print axioms OrbitPrime.kernel_cube_zero
#print axioms OrbitPrime.rho_surjective
