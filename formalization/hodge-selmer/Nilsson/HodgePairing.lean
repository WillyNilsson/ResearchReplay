module

public import Nilsson.HodgeLift
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Rational intersection pairings and their numerical quotients

The cycle spaces may be infinite dimensional over ℚ. Only the ambient
cohomology is assumed finite dimensional over its coefficient field for
the finiteness theorem. The numerical quotient uses all complementary
rational cycles as tests.
-/

@[expose] public section
noncomputable section
namespace Nilsson.Hodge

open Module LinearMap

variable {R K : Type*} [CommRing R] [Algebra ℚ R] [Field K] [CharZero K]

/-- A linear retraction to the prime subfield. Its value on any rational
intersection is uniquely determined by the cast identity below. -/
def rationalPart (K : Type*) [Field K] [CharZero K] : K →ₗ[ℚ] ℚ :=
  Classical.choose ((Algebra.linearMap ℚ K).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (algebraMap ℚ K).injective))

@[simp] theorem rationalPart_cast (q : ℚ) : rationalPart K (q:K) = q := by
  have h := LinearMap.congr_fun (Classical.choose_spec
      ((Algebra.linearMap ℚ K).exists_leftInverse_of_injective
        (LinearMap.ker_eq_bot.mpr (algebraMap ℚ K).injective))) q
  change rationalPart K (algebraMap ℚ K q) = q at h
  simpa using h

variable (tr : R →+ K) (A C : Submodule ℚ R)

def numericallyZero : Submodule ℚ A where
  carrier := {x | ∀ b ∈ C, tr (x.val*b) = 0}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy b hb
    rw [Submodule.coe_add, add_mul, map_add, hx b hb, hy b hb, add_zero]
  smul_mem' := by
    intro r x hx b hb
    rw [Submodule.coe_smul_of_tower, smul_mul_assoc, map_rat_smul, hx b hb, smul_zero]

abbrev Numerical := A ⧸ numericallyZero tr A C

def RationalTests : Prop := ∀ a ∈ A, ∀ b ∈ C, ∃ q : ℚ, tr (a*b) = (q:K)

omit [CharZero K] in
theorem RationalTests.flip (h : RationalTests tr A C) : RationalTests tr C A := by
  intro b hb a ha
  rw [mul_comm]
  exact h a ha b hb

def intersection : A →ₗ[ℚ] C →ₗ[ℚ] ℚ :=
  ((LinearMap.mul ℚ R).compl₁₂ A.subtype C.subtype).compr₂
    ((rationalPart K).comp tr.toRatLinearMap)

theorem intersection_cast (h : RationalTests tr A C) (a : A) (b : C) :
    (intersection tr A C a b : K) = tr (a.val * b.val) := by
  change (rationalPart K (tr (a.val * b.val)) : K) = _
  obtain ⟨q,hq⟩ := h a a.property b b.property
  rw [hq, rationalPart_cast]

def numericalPair : Numerical tr A C →ₗ[ℚ] Numerical tr C A →ₗ[ℚ] ℚ :=
  LinearMap.liftQ₂ _ _ (intersection tr A C) (by
    intro a ha
    apply LinearMap.ext
    intro b
    change rationalPart K (tr (a.val * b.val)) = 0
    rw [ha b b.property, map_zero]) (by
    intro b hb
    apply LinearMap.ext
    intro a
    change rationalPart K (tr (a.val * b.val)) = 0
    rw [mul_comm, hb a a.property, map_zero])

theorem numericalPair_mk (a : A) (b : C) :
    numericalPair tr A C ((numericallyZero tr A C).mkQ a)
      ((numericallyZero tr C A).mkQ b) = intersection tr A C a b := rfl

theorem numericalPair_injective (h : RationalTests tr A C) :
    Function.Injective (numericalPair tr A C) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro x hx
  obtain ⟨a,rfl⟩ := (numericallyZero tr A C).mkQ_surjective x
  apply (Submodule.Quotient.mk_eq_zero _).mpr
  intro b hb
  rw [← intersection_cast tr A C h a ⟨b,hb⟩, ← numericalPair_mk, hx]
  simp

/-- Finitely many complementary tests already detect the entire numerical kernel.
Use a basis of the K-span of the test classes chosen from the test set. -/
theorem finite_numerical [Algebra K R] [FiniteDimensional K R]
    (h : RationalTests tr A C) (ht : ∀ (c : K) x, tr (c • x) = c * tr x) :
    FiniteDimensional ℚ (Numerical tr A C) := by
  obtain ⟨t, hsub, _, hspan, _⟩ :=
    Submodule.exists_finset_span_eq_linearIndepOn K (C : Set R)
  let tests : t → Numerical tr C A :=
    fun b => (numericallyZero tr C A).mkQ ⟨b, hsub b.property⟩
  let m : Numerical tr A C →ₗ[ℚ] (t → ℚ) :=
    LinearMap.pi fun b => (numericalPair tr A C).flip (tests b)
  apply Module.Finite.of_injective m
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro x hx
  obtain ⟨a,rfl⟩ := (numericallyZero tr A C).mkQ_surjective x
  apply (Submodule.Quotient.mk_eq_zero _).mpr
  intro b hb
  have hb' : b ∈ Submodule.span K (t : Set R) := hspan.symm ▸ Submodule.subset_span hb
  clear hb
  induction hb' using Submodule.span_induction with
  | mem y hy =>
    have hz : intersection tr A C a ⟨y,hsub hy⟩ = 0 := congrFun hx ⟨y,hy⟩
    rw [← intersection_cast tr A C h a ⟨y,hsub hy⟩, hz, Rat.cast_zero]
  | zero => rw [mul_zero, map_zero]
  | add y z _ _ hy hz => rw [mul_add, map_add, hy, hz, add_zero]
  | smul c y _ hy => rw [mul_smul_comm, ht, hy, mul_zero]

theorem numerical_finrank_le (h : RationalTests tr A C)
    [FiniteDimensional ℚ (Numerical tr C A)] :
    finrank ℚ (Numerical tr A C) ≤ finrank ℚ (Numerical tr C A) := by
  have hle : finrank ℚ (Numerical tr A C) ≤ finrank ℚ (Module.Dual ℚ (Numerical tr C A)) :=
    LinearMap.finrank_le_finrank_of_injective (numericalPair_injective tr A C h)
  rwa [Subspace.dual_finrank_eq] at hle

theorem numerical_finrank_eq (h : RationalTests tr A C)
    [FiniteDimensional ℚ (Numerical tr A C)] [FiniteDimensional ℚ (Numerical tr C A)] :
    finrank ℚ (Numerical tr A C) = finrank ℚ (Numerical tr C A) :=
  le_antisymm (numerical_finrank_le tr A C h) (numerical_finrank_le tr C A (h.flip tr A C))

end Nilsson.Hodge

#print axioms Nilsson.Hodge.finite_numerical
#print axioms Nilsson.Hodge.numerical_finrank_eq

