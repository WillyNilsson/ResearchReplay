import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# TangentGluing

Linear-algebra core of the tangent-space reconstruction step, over an arbitrary
field `K` (including characteristic two).

* `I` is a finite index set and `e_i = Pi.single i 1` is the standard basis of `I → K`.
* `W` is an arbitrary `K`-vector space of values.
* `C i : (I → K) →ₗ[K] W` is the recorded first-slot contraction with `e_i`.

**Trailing slots.** Fixed trailing vector slots `w = (w₃, …, w_r)` are handled by the
choice of `W`. One can take `W := K` for a fixed `w`. Alternatively, `W` can be any
space of functions or multilinear maps of the trailing variables. All statements are
linear in `W`, so nothing changes.

No geometric input is used.
-/

namespace TangentGluing

variable {K : Type*} [Field K] {I : Type*} [Fintype I] [DecidableEq I]
variable {W : Type*} [AddCommGroup W] [Module K W]

/-- The reconstructed bilinear map `B x y = ∑ i, x i • C i y`. -/
def B (C : I → (I → K) →ₗ[K] W) : (I → K) →ₗ[K] (I → K) →ₗ[K] W :=
  LinearMap.mk₂ K (fun x y => ∑ i, x i • C i y)
    (fun m₁ m₂ n => by simp [add_smul, Finset.sum_add_distrib])
    (fun c m n => by simp [Finset.smul_sum, smul_smul])
    (fun m n₁ n₂ => by simp [map_add, smul_add, Finset.sum_add_distrib])
    (fun c m n => by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [map_smul]
      exact smul_comm _ _ _)

omit [DecidableEq I] in
theorem B_apply (C : I → (I → K) →ₗ[K] W) (x y : I → K) :
    B C x y = ∑ i, x i • C i y := rfl

/-- `B (e_i, ·) = C i`. -/
theorem B_single (C : I → (I → K) →ₗ[K] W) (i : I) (y : I → K) :
    B C (Pi.single i 1) y = C i y := by
  rw [B_apply]
  rw [Finset.sum_eq_single i (fun j _ hj => by simp [hj])
    (fun h => absurd (Finset.mem_univ i) h)]
  simp

/-- Uniqueness: any bilinear map with `B'(e_i, ·) = C i` equals `B C`. -/
theorem B_unique (C : I → (I → K) →ₗ[K] W)
    (B' : (I → K) →ₗ[K] (I → K) →ₗ[K] W)
    (h : ∀ i, B' (Pi.single i 1) = C i) : B' = B C := by
  apply (Pi.basisFun K I).ext
  intro i
  rw [Pi.basisFun_apply, h]
  exact LinearMap.ext fun y => (B_single C i y).symm

omit [Fintype I] in
/-- Diagonal/off-diagonal cancellation, proved by induction with no division by two. -/
theorem pair_cancel (f : I → I → W) (hd : ∀ i, f i i = 0)
    (ha : ∀ i j, i ≠ j → f j i = - f i j) (s : Finset I) :
    ∑ i ∈ s, ∑ j ∈ s, f i j = 0 := by
  refine Finset.induction_on s ?_ ?_
  · simp
  · intro a s has ih
    have h2 : ∑ i ∈ s, f i a = -∑ i ∈ s, f a i := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl (fun i hi => ha a i ?_)
      rintro rfl
      exact has hi
    simp only [Finset.sum_insert has, Finset.sum_add_distrib, ih, hd, h2]
    abel

/-- Alternation: `B x x = 0` for every `x`, in any characteristic. -/
theorem B_self (C : I → (I → K) →ₗ[K] W)
    (hd : ∀ i, C i (Pi.single i 1) = 0)
    (ha : ∀ i j, i ≠ j → C i (Pi.single j 1) = - C j (Pi.single i 1))
    (x : I → K) : B C x x = 0 := by
  have hx : x = ∑ j, x j • (Pi.single j (1 : K) : I → K) := by
    ext k
    simp [Finset.sum_apply, Pi.single_apply]
  have hC : ∀ i, C i x = ∑ j, x j • C i (Pi.single j 1) := by
    intro i
    conv_lhs => rw [hx]
    simp only [map_sum, map_smul]
  rw [B_apply]
  have : ∑ i, x i • C i x = ∑ i, ∑ j, (x i * x j) • C i (Pi.single j 1) := by
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [hC i, Finset.smul_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [smul_smul]
  rw [this]
  refine pair_cancel (fun i j => (x i * x j) • C i (Pi.single j 1)) ?_ ?_ Finset.univ
  · intro i
    show (x i * x i) • C i (Pi.single i 1) = 0
    rw [hd i, smul_zero]
  · intro i j hij
    show (x j * x i) • C j (Pi.single i 1) = -((x i * x j) • C i (Pi.single j 1))
    rw [ha j i (Ne.symm hij), smul_neg, mul_comm]

/-- Antisymmetry, obtained from alternation by polarization. -/
theorem B_antisymm (C : I → (I → K) →ₗ[K] W)
    (hd : ∀ i, C i (Pi.single i 1) = 0)
    (ha : ∀ i j, i ≠ j → C i (Pi.single j 1) = - C j (Pi.single i 1))
    (u v : I → K) : B C u v = - B C v u := by
  have h := B_self C hd ha (u + v)
  simp only [map_add, LinearMap.add_apply, B_self C hd ha u, B_self C hd ha v] at h
  first
    | (have h' : B C v u + B C u v = 0 := by simpa using h
       exact eq_neg_of_add_eq_zero_right h')
    | (have h' : B C u v + B C v u = 0 := by simpa using h
       exact eq_neg_of_add_eq_zero_left h')

/-- Scope: auxiliary-test step. Suppose a new linear contraction `D` at `v` satisfies
`D u = -B(u, v)` for all `u` in a spanning set `S`. This is the "already reconstructed
values with reversed sign". Then `D = B(v, ·)`. -/
theorem test_spanning (C : I → (I → K) →ₗ[K] W)
    (hd : ∀ i, C i (Pi.single i 1) = 0)
    (ha : ∀ i j, i ≠ j → C i (Pi.single j 1) = - C j (Pi.single i 1))
    (v : I → K) (D : (I → K) →ₗ[K] W) (S : Set (I → K))
    (hS : Submodule.span K S = ⊤) (hD : ∀ u ∈ S, D u = - B C u v) :
    D = B C v := by
  refine LinearMap.ext_on hS (fun u hu => ?_)
  rw [hD u hu, B_antisymm C hd ha u v, neg_neg]

/-- Scope: the two-stage auxiliary argument.

* Auxiliary contractions `A k` at vectors `a k` are tested on the original basis with
  reversed sign. Hence `A k = B(a k, ·)`.
* An extra contraction `D` at `v` is tested on the auxiliary vectors, which span,
  against the values `A k v` with reversed sign. Hence `D = B(v, ·)`. -/
theorem auxiliary_test (C : I → (I → K) →ₗ[K] W)
    (hd : ∀ i, C i (Pi.single i 1) = 0)
    (ha : ∀ i j, i ≠ j → C i (Pi.single j 1) = - C j (Pi.single i 1))
    {J : Type*} (a : J → (I → K)) (ha_span : Submodule.span K (Set.range a) = ⊤)
    (A : J → (I → K) →ₗ[K] W)
    (hA : ∀ k i, A k (Pi.single i 1) = - C i (a k))
    (v : I → K) (D : (I → K) →ₗ[K] W) (hD : ∀ k, D (a k) = - A k v) :
    (∀ k, A k = B C (a k)) ∧ D = B C v := by
  have hfun : (⇑(Pi.basisFun K I)) = fun i : I => (Pi.single i (1 : K) : I → K) := by
    funext i
    first | rfl | simp
  have hstd : Submodule.span K (Set.range (fun i : I => (Pi.single i (1 : K) : I → K))) = ⊤ := by
    rw [← hfun]
    exact (Pi.basisFun K I).span_eq
  have hAk : ∀ k, A k = B C (a k) := by
    intro k
    refine test_spanning C hd ha (a k) (A k) _ hstd ?_
    rintro u ⟨i, rfl⟩
    rw [hA k i, B_single]
  refine ⟨hAk, ?_⟩
  refine test_spanning C hd ha v D _ ha_span ?_
  rintro u ⟨k, rfl⟩
  rw [hD k, hAk k]

-- Scope: existence and uniqueness of B with B(e_i,·) = C i.
#print axioms TangentGluing.B_unique
-- Scope: alternation B(x,x) = 0 in any characteristic.
#print axioms TangentGluing.B_self
-- Scope: identification of a new contraction tested on a spanning set.
#print axioms TangentGluing.test_spanning
-- Scope: the two-stage auxiliary-curve test.
#print axioms TangentGluing.auxiliary_test

end TangentGluing
