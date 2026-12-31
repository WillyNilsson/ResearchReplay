module

public import Nilsson.RealTranspose

/-!
# Graph and transpose from Poincaré pairings

The geometric input represents the correspondence F by a cycle of
the required bidegree via its evaluation against arbitrary pairs.
The two specific matrix columns and their independence follow from
these data. Moving the even cycle Z across the product pairing never
requires interchanging odd vectors.
-/

@[expose] public section
noncomputable section
namespace Nilsson.RealBounds

open LinearMap (BilinForm)

variable {K T S R : Type*} [Field K] [CharZero K] [CommRing T] [Algebra K T]
    [CommRing S] [Algebra K S] [CommRing R] [Algebra K R]
    {a α : ℚ} {d l : ℕ} {y : K} {P : Twist T a α d l y} {Q : Projective P}

/-- Poincaré and degree-projector data on S × T. The fields `first`
and `second` describe the two top-degree summands forced by bidegree.
The field `represents` is the graph identity tested by integration. -/
structure Graph (R : Type*) [CommRing R] [Algebra K R] (M : Lines S Q) where
  left : S →ₐ[K] R
  right : T →ₐ[K] R
  Z : R
  pointS : S
  pointT : T
  low : Submodule K S
  high : Submodule K S
  middle : Submodule K T
  v_low : M.v ∈ low
  hv_high : M.h^d * M.v ∈ high
  lift_middle : Q.W P.u ∈ middle
  dualT : ∀ b ∈ middle, ∀ b' ∈ middle,
    (∀ g ∈ middle, Q.pairT b g = Q.pairT b' g) → b = b'
  dualS : ∀ b ∈ high, ∀ b' ∈ high,
    (∀ f ∈ low, M.pairS f b = M.pairS f b') → b = b'
  pairing : BilinForm K R
  evalS : ∀ f ∈ low, ∀ b ∈ high,
    pairing (left f) (left b * right pointT) = M.pairS f b
  evalT : ∀ b ∈ middle, ∀ g ∈ middle,
    pairing (left pointS * right b) (right g) = Q.pairT b g
  balanced : ∀ x z, pairing (Z*x) z = pairing x (Z*z)
  first : ∀ f ∈ low, ∃ b ∈ middle, Z * left f = left pointS * right b
  second : ∀ g ∈ middle, ∃ b ∈ high, Z * right g = left b * right pointT
  represents : ∀ f ∈ low, ∀ g ∈ middle,
    pairing (Z * left f) (right g) = Q.pairT (M.F f) g

namespace Graph

variable {M : Lines S Q} (G : Graph R M)

theorem graph_action : G.Z * G.left M.v = G.left G.pointS * G.right (Q.W P.u) := by
  obtain ⟨b,hb,he⟩ := G.first _ G.v_low
  have heq : b = Q.W P.u := by
    apply G.dualT _ hb _ G.lift_middle
    intro g hg
    rw [← G.evalT _ hb _ hg, ← he, G.represents _ G.v_low _ hg, M.F_v]
  rwa [heq] at he

omit [CharZero K] in
theorem point_detects : G.left G.pointS * G.right (Q.W P.u) ≠ 0 := by
  intro hz
  apply Q.detect
  apply G.dualT _ G.lift_middle _ G.middle.zero_mem
  intro g hg
  rw [← G.evalT _ G.lift_middle _ hg, hz, map_zero, map_zero]
  rfl

theorem transpose_action : G.Z * G.right (Q.W P.u) =
    algebraMap K R (boundValue a α d l y / (2:K)^(d+l)) *
      (G.left (M.h^d * M.v) * G.right G.pointT) := by
  obtain ⟨b,hb,he⟩ := G.second _ G.lift_middle
  let c := boundValue a α d l y / (2:K)^(d+l)
  have heq : b = c • (M.h^d * M.v) := by
    apply G.dualS _ hb _ (G.high.smul_mem c G.hv_high)
    intro f hf
    rw [← G.evalS f hf b hb, ← he, ← G.balanced, G.represents _ hf _ G.lift_middle,
      M.transpose_pair]
  rw [he, heq, map_smul, Algebra.smul_def, mul_assoc]

end Graph

/-- Dimensions, positive volumes and the relevant low-degree subspace
of the product. -/
structure Product {M : Lines S Q} (G : Graph R M) (t : ℕ) where
  ht : 0 < t
  topS : M.h^(d+t+1) = 0
  topT : Q.ξ^(t+1) = 0
  u : ℚ
  v : ℚ
  posT : 0 < u
  posS : 0 < v
  volumeT : Q.ξ^t = algebraMap K T (u:K) * G.pointT
  volumeS : M.h^(d+t) = algebraMap K S (v:K) * G.pointS
  low : Submodule K R
  first : ∀ f ∈ G.low, G.left f ∈ low
  second : ∀ g ∈ G.middle, G.right g ∈ low

namespace Product

variable {M : Lines S Q} {G : Graph R M} {t : ℕ} (B : Product G t)
include B

omit [CharZero K] in
theorem first_volume :
    (G.left M.h)^d * (G.right Q.ξ)^t * G.left M.v =
      algebraMap K R (B.u:K) * (G.left (M.h^d * M.v) * G.right G.pointT) := by
  rw [← map_pow G.right, B.volumeT, map_mul, AlgHom.commutes,
    map_mul G.left, map_pow G.left]
  ring

omit [CharZero K] in
theorem second_volume :
    (G.left M.h)^(d+t) * G.right (Q.W P.u) =
      algebraMap K R (B.v:K) * (G.left G.pointS * G.right (Q.W P.u)) := by
  rw [← map_pow G.left, B.volumeS, map_mul, AlgHom.commutes, mul_assoc]

theorem separation :
    (G.left M.h)^(d+t) * G.left M.v = 0 ∧
    (G.left M.h)^(d+t) * G.right (Q.W P.u) ≠ 0 := by
  have ht := B.ht
  constructor
  · rw [← map_pow, ← map_mul, pow_mul_eq_zero_of_le (show d+1 ≤ d+t by omega)
      M.primitive, map_zero]
  rw [B.second_volume]
  exact Exchange.faithful _ _ (Rat.cast_ne_zero.mpr B.posS.ne') _ G.point_detects

/-- Assemble the eigenvalue input of Lemma `bounds` with both graph
columns and the volume normalizations computed above. -/
def boundData (tests : Set K)
    (test : d+2*t < 2*(d+t) → d+t < d+2*t →
      ∀ w ∈ B.low, w ≠ 0 → (G.left M.h + G.right Q.ξ)^(d+t+1)*w = 0 →
      ∀ c : K, G.Z*w = algebraMap K R c * ((G.left M.h + G.right Q.ξ)^(d+t)*w) → c ∈ tests) :
    Exchange.BoundData R (boundValue a α d l y) (d+l) tests where
  ρ := algebraMap K R
  h := G.left M.h
  ξ := G.right Q.ξ
  Z := G.Z
  x := G.left M.v
  y := G.right (Q.W P.u)
  X := G.left (M.h^d * M.v) * G.right G.pointT
  Y := G.left G.pointS * G.right (Q.W P.u)
  sep := (G.left M.h)^(d+t)
  sepX := B.separation.1
  sepY := B.separation.2
  d := d
  t := t
  hd := P.hd
  ht := B.ht
  hx := by rw [← map_pow, ← map_mul, M.primitive, map_zero]
  hξ := by rw [← map_pow, B.topT, map_zero]
  hy := by rw [← map_mul, Q.primitive, map_zero]
  hh := by rw [← map_pow, B.topS, map_zero]
  u := B.u
  v := B.v
  hu := B.posT
  hv := B.posS
  volT := B.first_volume
  volS := B.second_volume
  graph := G.graph_action
  transpose := G.transpose_action
  low := B.low.toAddSubgroup
  lowX := fun z => by
    rw [← Algebra.smul_def]
    exact B.low.smul_mem z (B.first _ G.v_low)
  lowY := fun z => by
    rw [← Algebra.smul_def]
    exact B.low.smul_mem z (B.second _ G.lift_middle)
  test := test

end Product
end Nilsson.RealBounds

#print axioms Nilsson.RealBounds.Graph.graph_action
#print axioms Nilsson.RealBounds.Graph.transpose_action
#print axioms Nilsson.RealBounds.Product.boundData
