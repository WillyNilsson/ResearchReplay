module

public import Nilsson.RealGraph

/-!
# The real character on the algebra of all primitive tests

Define the test algebra directly as a subalgebra of the coefficient
field. Multiplication and addition use geometric products. The bounds
come from the two twists via the projective and correspondence data.
-/

@[expose] public section
noncomputable section
namespace Nilsson.RealBounds

open Tests

variable {K : Type*} [Field K] [CharZero K] (G : System K)

/-- The set of values of individual ready tests. -/
def values : Set K := {y | ∃ X, G.obj X ∧ Ready X ∧ HasTest X y}

omit [CharZero K] in
theorem rational_mem (q : ℚ) : (q:K) ∈ values G := by
  obtain ⟨X,hX,hr⟩ := G.start
  exact ⟨X,hX,hr,rat X q⟩

omit [CharZero K] in
theorem add_mem {y z : K} (hy : y ∈ values G) (hz : z ∈ values G) : y+z ∈ values G := by
  obtain ⟨X,hX,hr,hx⟩ := hy
  obtain ⟨Y,hY,hs,hy⟩ := hz
  obtain ⟨Z,hZ,⟨M⟩⟩ := G.product X Y hX hY hr hs
  exact ⟨Z,hZ,M.ready hr hs,Tests.add (by simpa using M.mul hr hs hx (one Y))
    (by simpa using M.mul hr hs (one X) hy)⟩

omit [CharZero K] in
theorem mul_mem {y z : K} (hy : y ∈ values G) (hz : z ∈ values G) : y*z ∈ values G := by
  obtain ⟨X,hX,hr,hx⟩ := hy
  obtain ⟨Y,hY,hs,hy⟩ := hz
  obtain ⟨Z,hZ,⟨M⟩⟩ := G.product X Y hX hY hr hs
  exact ⟨Z,hZ,M.ready hr hs,M.mul hr hs hx hy⟩

def testAlgebra : Subalgebra ℚ K where
  carrier := values G
  add_mem' := add_mem G
  mul_mem' := mul_mem G
  zero_mem' := by simpa using rational_mem G 0
  one_mem' := by simpa using rational_mem G 1
  algebraMap_mem' q := by simpa using rational_mem G q

theorem adjoin_values : Algebra.adjoin ℚ (values G) = testAlgebra G :=
  le_antisymm (Algebra.adjoin_le fun _ h => h) (fun _ h => Algebra.subset_adjoin h)

def includeTests : testAlgebra G →+* K := (testAlgebra G).val.toRingHom

theorem include_injective : Function.Injective (includeTests G) :=
  fun _ _ h => Subtype.ext h

/-- A fixed product and degree with its rational cycles. Every vector of
the indicated low subspace is allowed as input. The equations for a
specific test are proved separately. -/
structure Registration (R : Type) [CommRing R] [Algebra K R] (N d : ℕ)
    (H Z : R) (low : Submodule K R) where
  cycles : AddSubgroup R
  power : H^d ∈ cycles
  rational : ∀ q : ℚ, algebraMap K R (q:K) * H^d ∈ cycles
  cycle : Z ∈ cycles
  obj : ∀ w ∈ low, G.obj {
    R := R, ρ := algebraMap K R, N := N, d := d,
    L := H, u := w, cycles := cycles, amplePower := power, rational := rational }

namespace Registration
variable {G} {R : Type} [CommRing R] [Algebra K R] {N d : ℕ}
    {H Z : R} {low : Submodule K R}

theorem mem (B : Registration G R N d H Z low) (hN : N < 2*d) (hd : d < N)
    (w : R) (hw : w ∈ low) (hn : w ≠ 0) (hp : H^(d+1)*w = 0)
    (c : K) (he : Z*w = algebraMap K R c * (H^d*w)) : c ∈ Set.range (includeTests G) :=
  ⟨⟨c, _, B.obj w hw, ⟨hd,hN,hn,hp⟩, Z,B.cycle,he⟩, rfl⟩

end Registration

/-- Geometry for one choice of signed α. The dimension t is the
middle cohomological degree on the projective bundle. -/
structure Case (a α : ℚ) (d l : ℕ) (y : K) where
  T : Type
  S : Type
  R : Type
  [ringT : CommRing T]
  [ringS : CommRing S]
  [ringR : CommRing R]
  [algT : Algebra K T]
  [algS : Algebra K S]
  [algR : Algebra K R]
  P : Twist T a α d l y
  Q : Projective P
  M : Lines S Q
  graph : Graph R M
  t : ℕ
  prod : Product graph t
  register : Registration G R (d+2*t) (d+t) (graph.left M.h + graph.right Q.ξ) graph.Z prod.low

namespace Case

variable {G} {a α : ℚ} {d l : ℕ} {y : K}

def bound (B : Case G a α d l y) :
    Exchange.BoundCase (boundValue a α d l y) (Set.range (includeTests G)) := by
  let := B.ringT
  let := B.ringS
  let := B.ringR
  let := B.algT
  let := B.algS
  let := B.algR
  exact { S := B.R, s := d+l, data := B.prod.boundData _ B.register.mem }

end Case

/-- Lemma `bounds` with its exact coefficients. Each sign is allowed
to use a different realization of the graph and projective bundles. -/
theorem bounds (roots : ∀ r : K, ∃ t, t*t = r)
    (x : testAlgebra G) (a α : ℚ) (d l : ℕ)
    (pos : Case G a α d l x.val) (neg : Case G a (-α) d l x.val) :
    IsSumSq (algebraMap ℚ (testAlgebra G) (constant a d l) +
      algebraMap ℚ (testAlgebra G) (slope α l) * x) ∧
    IsSumSq (algebraMap ℚ (testAlgebra G) (constant a d l) -
      algebraMap ℚ (testAlgebra G) (slope α l) * x) := by
  constructor
  · apply Exchange.sos_of_case (includeTests G) (include_injective G) roots
    rw [map_add, map_mul, RingHom.map_rat_algebraMap, RingHom.map_rat_algebraMap]
    exact pos.bound
  · apply Exchange.sos_of_case (includeTests G) (include_injective G) roots
    rw [map_sub, map_mul, RingHom.map_rat_algebraMap, RingHom.map_rat_algebraMap]
    have he : boundValue a (-α) d l x.val =
        (constant a d l : K) - (slope α l : K) * includeTests G x := by
      rw [boundValue, slope, neg_mul, Rat.cast_neg, neg_mul, ← sub_eq_add_neg]
      rfl
    change Exchange.BoundCase ((constant a d l : K) - (slope α l : K) * includeTests G x) _
    rw [← he]
    exact neg.bound

/-- Proposition `choice` from the primitive product system, the cyclic
obstruction and the two projective constructions for each individual test. -/
theorem character (roots : ∀ r : K, ∃ t, t*t = r)
    (build : ∀ (n : ℕ), 0 < n → ∀ (X : Space K), G.obj X → Ready X →
      ∀ y : Fin n → K, (∀ j, HasTest X (y j)) → Nonempty (Proper.RealizedJoint y))
    (bundles : ∀ y ∈ values G, ∃ (a α : ℚ) (d l : ℕ), 0 < α ∧
      Nonempty (Case G a α d l y) ∧ Nonempty (Case G a (-α) d l y)) :
    Nonempty (testAlgebra G →+* ℝ) := by
  have hj (n : ℕ) (hn : 0 < n) (y : Fin n → testAlgebra G) :
      Nonempty (Proper.Joint (includeTests G ∘ y)) := by
    obtain ⟨X,hX,hR,hy⟩ := Tests.joint G (includeTests G) Set.univ
      (fun x _ => x.property) (by simp) y
    exact (build n hn X hX hR _ hy).map Proper.RealizedJoint.certify
  obtain ⟨t,ht⟩ := roots (-1)
  apply Proper.real_character (includeTests G) t ht hj Set.univ (by simp)
  intro x _
  obtain ⟨a,α,d,l,hα,⟨pos⟩,⟨neg⟩⟩ := bundles _ x.property
  exact ⟨constant a d l, slope α l, mul_pos hα (Nat.cast_pos.mpr (by omega)),
    bounds G roots x a α d l pos neg⟩

end Nilsson.RealBounds

#print axioms Nilsson.RealBounds.adjoin_values
#print axioms Nilsson.RealBounds.bounds
#print axioms Nilsson.RealBounds.character
