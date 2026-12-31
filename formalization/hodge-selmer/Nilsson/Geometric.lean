module

public import Nilsson.Rational
public import Nilsson.Forbidden

/-!
# Sign and real character after the cyclic construction

The two results in this file take projective-bundle data instead of
a forbidden-eigenvalue hypothesis. Both invoke the cyclic calculation.
-/

@[expose] public section
namespace Nilsson

variable {R S T U V K A : Type*} [CommRing R] [CommRing S] [CommRing T] [CommRing U]
    [CommRing V] [Field K] [CharZero K] [CommRing A]

namespace Hodge

variable {low : Set R} {alg : Subring R} {tr : R →+ K} {h : R} {i k l : ℕ}

def SignProductData.Realized (B : SignProductData R S K low alg tr h i k) : Prop :=
  let d := k+1+2*i
  let H := B.pull h + B.z + B.L.polarization
  Cyclic.Realization B.ρ (d+2*i) d H (B.cycles d) B.input

def SignProductData.certify (B : SignProductData R S K low alg tr h i k)
    (hB : B.Realized) : SignProduct R S K low alg tr h i k := by
  let : Algebra ℚ S := (B.ρ.comp (algebraMap ℚ K)).toAlgebra
  exact { toSignProductData := B, forbidden := Cyclic.Realization.excludes hB }

/-- Theorem `main`, rational sign and radical part in positive codimension,
from projective-bundle inputs on the two auxiliary products. -/
theorem ProjectiveData.sign_and_radical_from_bundles
    {P : Square S T K} {L : R} (X : ProjectiveData R P L k l) (i : ℕ) (hi : 0 < i)
    (roots : ∀ r : ℚ, r < 0 → ∃ t : K, t*t = (r:K))
    (base : SignProductData R V K X.cycles ⊤ X.trace L i k) (hbase : base.Realized)
    (double : SignProductData T U K P.low₂ P.alg₂ P.tr₂ (P.total X.ample) (i+i) ((k+l)+(k+l)))
    (hdouble : double.Realized)
    (x : R) (hx : x ∈ X.cycles) (hprim : L^(k+1) * x = 0) :
    ∃ q : ℚ, X.trace (x * (L^k * x)) = (q:K) ∧ 0 ≤ (-1:ℚ)^i*q ∧
      ((-1:ℚ)^i*q = 0 ↔ ∀ b ∈ X.complements, X.trace (x*b) = 0) ∧
      ((∀ y ∈ X.cycles, L^(k+1) * y = 0 → X.trace (x * (L^k * y)) = 0) ↔
        ∀ b ∈ X.complements, X.trace (x*b) = 0) :=
  X.sign_and_radical i hi roots (base.certify hbase) (double.certify hdouble) x hx hprim

end Hodge

namespace Proper

variable {n : ℕ} {y : Fin n → K}

/-- Simultaneous test and projective-line inputs, with the cyclic construction
available for their auxiliary product. -/
structure RealizedJoint (y : Fin n → K) where
  S : Type*
  [comm : CommRing S]
  B : BlockData S y
  realization : Cyclic.Realization B.ρ (B.N+2*(n+1)) (B.d+2*n) (B.H+B.L.polarization)
    (B.cycles (B.d+2*n)) B.low

def RealizedJoint.certify (J : RealizedJoint y) : Joint y := by
  let := J.comm
  let : Algebra ℚ J.S := (J.B.ρ.comp (algebraMap ℚ K)).toAlgebra
  exact { S := J.S, block := {
    toBlockData := J.B
    forbidden := Cyclic.Realization.excludes_i J.realization } }

end Proper

namespace Exchange

/-- Proposition `choice` from joint tests on which the cyclic construction
is available, and from the two graph and transpose constructions for
every generator. -/
theorem real_character_from_bundles [Algebra ℚ A]
    (f : A →+* K) (hf : Function.Injective f) (roots : ∀ r : K, ∃ t, t*t = r)
    (joint : ∀ (n : ℕ), 0 < n → ∀ y : Fin n → A, Nonempty (Proper.RealizedJoint (f ∘ y)))
    (s : Set A) (hgen : Algebra.adjoin ℚ s = ⊤)
    (cases : ∀ x ∈ s, ∃ a b : ℚ, 0 < b ∧
      Nonempty (BoundCase (f (algebraMap ℚ A a + algebraMap ℚ A b * x)) (Set.range f)) ∧
      Nonempty (BoundCase (f (algebraMap ℚ A a - algebraMap ℚ A b * x)) (Set.range f))) :
    Nonempty (A →+* ℝ) :=
  real_character f hf roots
    (fun n hn y => (joint n hn y).map Proper.RealizedJoint.certify) s hgen cases

end Exchange
end Nilsson

#print axioms Nilsson.Hodge.ProjectiveData.sign_and_radical_from_bundles
#print axioms Nilsson.Exchange.real_character_from_bundles
