module

public import Nilsson.HodgePairing
public import Mathlib.Data.Rat.Cast.Lemmas

/-!
# Four cycle spaces and the lifting argument of Corollary `cor`

The four subspaces lie in a common even cohomology algebra. Multiplication
by the ample class acts on both numerical quotients by the projection
formula. Surjectivity in the preceding degree supplies an actual correction
of a representative, without assuming any comparison of equivalences.
-/

@[expose] public section
noncomputable section
namespace Nilsson.Hodge

open Module LinearMap
open LinearMap (BilinForm)

variable {R K : Type*} [CommRing R] [Algebra ℚ R] [Field K] [CharZero K]

/-- At codimension i and k = n - 2i the four spaces have codimensions
i, n - i, i - 1 and n - i + 1 respectively. -/
structure Layer (tr : R →+ K) (L : R) (k : ℕ) where
  A : Submodule ℚ R
  C : Submodule ℚ R
  Z : Submodule ℚ R
  D : Submodule ℚ R
  cup : ∀ a ∈ A, L^k * a ∈ C
  lo : ∀ z ∈ Z, L * z ∈ A
  hi : ∀ b ∈ C, L * b ∈ D

namespace Layer

variable {tr : R →+ K} {L : R} {k : ℕ} (d : Layer tr L k)

def power : d.A →ₗ[ℚ] d.C :=
  ((LinearMap.mul ℚ R (L^k)).comp d.A.subtype).codRestrict d.C fun a => d.cup a a.property

def rise : d.A →ₗ[ℚ] d.D :=
  ((LinearMap.mul ℚ R (L^(k+1))).comp d.A.subtype).codRestrict d.D fun a => by
    change L^(k+1) * a.val ∈ d.D
    rw [pow_succ', mul_assoc]
    exact d.hi _ (d.cup a a.property)

def previous : d.Z →ₗ[ℚ] d.D :=
  ((LinearMap.mul ℚ R (L^(k+2))).comp d.Z.subtype).codRestrict d.D fun z => by
    change L^(k+2) * z.val ∈ d.D
    rw [show L^(k+2) * z.val = L * (L^k * (L*z.val)) by ring]
    exact d.hi _ (d.cup _ (d.lo z z.property))

def weakA : Prop := Function.Surjective d.previous

/-- The map on the four cycle spaces, with the two relevant numerical kernels. -/
def M : PrimitiveMap d.A d.D where
  rise := d.rise
  low := numericallyZero tr d.A d.C
  high := numericallyZero tr d.D d.Z
  compat := by
    intro a ha z hz
    change tr (L^(k+1) * a.val * z) = 0
    rw [show L^(k+1) * a.val * z = a.val * (L^k * (L*z)) by ring]
    exact ha _ (d.cup _ (d.lo z hz))

def numPower : Numerical tr d.A d.C →ₗ[ℚ] Numerical tr d.C d.A :=
  (numericallyZero tr d.A d.C).mapQ (numericallyZero tr d.C d.A) d.power (by
    intro x hx a ha
    change tr (L^k * x.val * a) = 0
    rw [show L^k * x.val * a = x.val * (L^k * a) by ring]
    exact hx _ (d.cup a ha))

/-- The signed pairing on the entire numerical space. -/
def B (i : ℕ) : BilinForm ℚ (Numerical tr d.A d.C) :=
  (-1:ℚ)^i • (numericalPair tr d.A d.C).compl₂ d.numPower

theorem B_mk (i : ℕ) (x y : d.A) :
    d.B i (d.M.low.mkQ x) (d.M.low.mkQ y) =
      (-1:ℚ)^i * rationalPart K (tr (x.val * (L^k * y.val))) := rfl

theorem B_cast (h : RationalTests tr d.A d.C) (i : ℕ) (x y : d.A) :
    (d.B i (d.M.low.mkQ x) (d.M.low.mkQ y) : K) =
      (-1:K)^i * tr (x.val * (L^k * y.val)) := by
  obtain ⟨q,hq⟩ := h x x.property _ (d.cup y y.property)
  rw [d.B_mk, hq, rationalPart_cast]
  rw [Rat.cast_mul, Rat.cast_pow, Rat.cast_neg, Rat.cast_one]

theorem B_symmetric (i : ℕ) : (d.B i).IsSymm := by
  constructor
  intro x y
  obtain ⟨a,rfl⟩ := d.M.low.mkQ_surjective x
  obtain ⟨b,rfl⟩ := d.M.low.mkQ_surjective y
  rw [d.B_mk, d.B_mk, show a.val * (L^k * b.val) = b.val * (L^k * a.val) by ring]

/-- On homological primitives this realizes equation `sign`. -/
def Q (i : ℕ) : BilinForm ℚ d.M.Ph :=
  (d.M.primitiveForm (d.B i)).comp d.M.project d.M.project

theorem Q_apply (i : ℕ) (x y : d.M.Ph) :
    d.Q i x y = (-1:ℚ)^i * rationalPart K (tr (x.val.val * (L^k * y.val.val))) := rfl

/-- Faithfulness exactly on the image of the relevant Lefschetz power. -/
def faithfulImage : Prop := ∀ a, d.M.rise a ∈ d.M.high → d.M.rise a = 0

theorem faithful_of_D (h : d.M.high = ⊥) : d.faithfulImage := by
  intro a ha
  rwa [h, Submodule.mem_bot] at ha

theorem previous_numerically_zero (h : d.weakA) (y : d.Z) (hy : d.previous y ∈ d.M.high) :
    y ∈ numericallyZero tr d.Z d.D := by
  intro w hw
  obtain ⟨z,hz⟩ := h ⟨w,hw⟩
  have he : L^(k+2) * z.val = w := congrArg Subtype.val hz
  rw [← he, show y.val * (L^(k+2) * z.val) = (L^(k+2) * y.val) * z.val by ring]
  exact hy z z.property

/-- Subtracting L times the preceding-degree lift kills the rising power
and preserves the numerical class. -/
theorem correction (h : d.weakA) (a : d.A) (ha : d.M.rise a ∈ d.M.high) :
    ∃ z ∈ d.M.low, d.M.rise z = d.M.rise a := by
  obtain ⟨y,hy⟩ := h (d.M.rise a)
  have hy0 := d.previous_numerically_zero h y (hy.symm ▸ ha)
  refine ⟨⟨_,d.lo y y.property⟩, ?_, ?_⟩
  · intro b hb
    change tr (L * y.val * b) = 0
    rw [show L * y.val * b = y.val * (L*b) by ring]
    exact hy0 _ (d.hi b hb)
  · rw [← hy]
    apply Subtype.ext
    change L^(k+1) * (L * y.val) = L^(k+2) * y.val
    ring

theorem lift_of_weakA (h : d.weakA) : Function.Surjective d.M.project :=
  d.M.surjective_iff.mpr (d.correction h)

theorem lift (h : d.weakA ∨ d.faithfulImage) : Function.Surjective d.M.project :=
  h.elim d.lift_of_weakA d.M.surjective_of_faithful

end Layer
end Nilsson.Hodge

#print axioms Nilsson.Hodge.Layer.B_cast
#print axioms Nilsson.Hodge.Layer.correction
#print axioms Nilsson.Hodge.Layer.lift
