import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# TiltSupport: the block adjugate argument (Section 7 of the manuscript)

We formalize the purely algebraic part of the orbit argument:

* `det_bordered`: the bordered determinant formula
  `det [[B, c],[r, d]] = d * det B - r * adj B * c`, over any field.
* `block_adjugate`: if every bordered determinant
  `[[UAV, UA col j],[row i of AV, A i j]]` vanishes, then
  `A V adj(UAV) U A = det(UAV) • A`.
* `inner_inverse_of_unit_combination`: a unit-ideal combination of identities
  `A D_t A = M_t • A` gives an inner inverse `A D A = A` (over any commutative ring).
* `exists_inner_inverse`: the combination of the two.

The geometric input (Nullstellensatz: the minors generate the unit ideal on the orbit
closure when it avoids the smaller-rank locus) is NOT formalized here; in the last
theorem it appears only as the explicit hypothesis `hg` (a unit-ideal relation).
-/

namespace TiltSupport

open Matrix

variable {k m : Type*} [Fintype k] [DecidableEq k] [Fintype m] [DecidableEq m]

/-- A row vector as a `Unit × k` matrix. -/
def rowM {R : Type*} (r : k → R) : Matrix Unit k R := of fun _ b => r b

/-- A column vector as a `k × Unit` matrix. -/
def colM {R : Type*} (c : k → R) : Matrix k Unit R := of fun a _ => c a

/-- The bordered matrix `[[B, c],[r, d]]`. -/
def bordered {R : Type*} (B : Matrix k k R) (c r : k → R) (d : R) :
    Matrix (k ⊕ Unit) (k ⊕ Unit) R :=
  fromBlocks B (colM c) (rowM r) (of fun _ _ => d)

/-- Auxiliary block matrix used to clear the top right block. -/
def borderX {R : Type*} [CommRing R] (B : Matrix k k R) (c : k → R) :
    Matrix (k ⊕ Unit) (k ⊕ Unit) R :=
  fromBlocks 1 (-(adjugate B * colM c)) 0 (of fun _ _ => det B)

lemma bordered_mul_borderX {R : Type*} [CommRing R] (B : Matrix k k R) (c r : k → R)
    (d : R) :
    bordered B c r d * borderX B c = fromBlocks B 0 (rowM r)
      (of fun _ _ => d * det B - (rowM r * adjugate B * colM c) () ()) := by
  simp only [bordered, borderX, fromBlocks_multiply]
  refine fromBlocks_inj.2 ⟨?_, ?_, ?_, ?_⟩
  · simp
  · rw [Matrix.mul_neg, ← Matrix.mul_assoc, mul_adjugate, Matrix.smul_mul, Matrix.one_mul]
    ext a u
    simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.zero_apply, Matrix.mul_apply, colM, Matrix.of_apply, Fintype.sum_unique]
    ring
  · simp
  · rw [Matrix.mul_neg, ← Matrix.mul_assoc]
    ext u v
    simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.mul_apply, Matrix.of_apply,
      Fintype.sum_unique, rowM, colM]
    ring

lemma det_borderX {R : Type*} [CommRing R] (B : Matrix k k R) (c : k → R) :
    det (borderX B c) = det B := by
  rw [borderX, det_fromBlocks_zero₂₁, det_one, one_mul]
  exact det_unique _

/-- Bordered determinant identity multiplied by `det B`, valid over any commutative ring. -/
lemma det_bordered_mul_det {R : Type*} [CommRing R] (B : Matrix k k R) (c r : k → R)
    (d : R) :
    det (bordered B c r d) * det B
      = det B * (d * det B - (rowM r * adjugate B * colM c) () ()) := by
  have h1 := det_mul (bordered B c r d) (borderX B c)
  rw [bordered_mul_borderX, det_fromBlocks_zero₁₂, det_borderX] at h1
  rw [← h1]
  exact congrArg (det B * ·) (det_unique _)

/-- Scope: the bordered determinant formula over a field,
`det [[B, c],[r, d]] = d * det B - r * adj B * c`, proved by a universal
(generic matrix over `MvPolynomial`) argument and specialization. -/
theorem det_bordered {K : Type*} [Field K] (B : Matrix k k K) (c r : k → K) (d : K) :
    det (bordered B c r d) = d * det B - (rowM r * adjugate B * colM c) () () := by
  set φ : MvPolynomial (k × k) K →+* K := MvPolynomial.eval (fun p => B p.1 p.2) with hφ
  have hne : det (mvPolynomialX k k K) ≠ 0 := det_mvPolynomialX_ne_zero (m := k) (R := K)
  have key := det_bordered_mul_det (mvPolynomialX k k K)
    (fun a => (MvPolynomial.C (c a) : MvPolynomial (k × k) K))
    (fun b => (MvPolynomial.C (r b) : MvPolynomial (k × k) K))
    (MvPolynomial.C d : MvPolynomial (k × k) K)
  have hu : det (bordered (mvPolynomialX k k K)
      (fun a => (MvPolynomial.C (c a) : MvPolynomial (k × k) K))
      (fun b => (MvPolynomial.C (r b) : MvPolynomial (k × k) K))
      (MvPolynomial.C d : MvPolynomial (k × k) K))
      = (MvPolynomial.C d : MvPolynomial (k × k) K) * det (mvPolynomialX k k K)
        - (rowM (fun b => (MvPolynomial.C (r b) : MvPolynomial (k × k) K))
            * adjugate (mvPolynomialX k k K)
            * colM (fun a => (MvPolynomial.C (c a) : MvPolynomial (k × k) K))) () () := by
    apply mul_left_cancel₀ hne
    rw [← key]
    ring
  have hB : φ.mapMatrix (mvPolynomialX k k K) = B := by
    ext a b
    simp [hφ]
  have hdet : φ (det (mvPolynomialX k k K)) = det B := by
    rw [RingHom.map_det, hB]
  have hbord : φ.mapMatrix (bordered (mvPolynomialX k k K)
      (fun a => (MvPolynomial.C (c a) : MvPolynomial (k × k) K))
      (fun b => (MvPolynomial.C (r b) : MvPolynomial (k × k) K))
      (MvPolynomial.C d : MvPolynomial (k × k) K)) = bordered B c r d := by
    ext (i | i) (j | j) <;> simp [hφ, bordered, rowM, colM]
  have hE : φ ((rowM (fun b => (MvPolynomial.C (r b) : MvPolynomial (k × k) K))
      * adjugate (mvPolynomialX k k K)
      * colM (fun a => (MvPolynomial.C (c a) : MvPolynomial (k × k) K))) () ())
      = (rowM r * adjugate B * colM c) () () := by
    have hm : (rowM (fun b => (MvPolynomial.C (r b) : MvPolynomial (k × k) K))
        * adjugate (mvPolynomialX k k K)
        * colM (fun a => (MvPolynomial.C (c a) : MvPolynomial (k × k) K))).map φ
        = rowM r * adjugate B * colM c := by
      rw [Matrix.map_mul, Matrix.map_mul]
      have h1 : (rowM (fun b => (MvPolynomial.C (r b) : MvPolynomial (k × k) K))).map φ
          = rowM r := by
        ext u b
        simp [hφ, rowM]
      have h2 : (colM (fun a => (MvPolynomial.C (c a) : MvPolynomial (k × k) K))).map φ
          = colM c := by
        ext a u
        simp [hφ, colM]
      have h3 : (adjugate (mvPolynomialX k k K)).map φ = adjugate B := by
        rw [← RingHom.mapMatrix_apply, RingHom.map_adjugate, hB]
      rw [h1, h2, h3]
    rw [← hm, Matrix.map_apply]
  have h := congrArg φ hu
  rw [RingHom.map_det, hbord, map_sub, map_mul, hdet, hE] at h
  have hd : φ (MvPolynomial.C d) = d := by simp [hφ]
  rw [hd] at h
  exact h

omit [DecidableEq m] in
/-- Scope: the block adjugate argument over a field. If every bordered determinant
`[[UAV, (UA)_{·j}],[(AV)_{i·}, A_{ij}]]` vanishes, then `A V adj(UAV) U A = det(UAV) • A`. -/
theorem block_adjugate {K : Type*} [Field K] (A : Matrix m m K) (U : Matrix k m K)
    (V : Matrix m k K)
    (h : ∀ i j, det (bordered (U * A * V) (fun a => (U * A) a j) (fun b => (A * V) i b)
      (A i j)) = 0) :
    A * V * adjugate (U * A * V) * U * A = det (U * A * V) • A := by
  ext i j
  have hij := h i j
  rw [det_bordered] at hij
  have e : (A * V * adjugate (U * A * V) * U * A) i j
      = (rowM (fun b => (A * V) i b) * adjugate (U * A * V)
          * colM (fun a => (U * A) a j)) () () := by
    rw [show A * V * adjugate (U * A * V) * U * A
        = (A * V) * adjugate (U * A * V) * (U * A) by simp only [Matrix.mul_assoc]]
    simp only [Matrix.mul_apply, rowM, colM, Matrix.of_apply]
  rw [e, Matrix.smul_apply, smul_eq_mul]
  linear_combination -hij

omit [DecidableEq m] in
/-- Scope: over any commutative ring, a unit-ideal combination of identities
`A D_t A = M_t • A` yields an inner inverse `D = ∑ g_t • D_t` with `A D A = A`. -/
theorem inner_inverse_of_unit_combination {R ι : Type*} [CommRing R] (s : Finset ι)
    (A : Matrix m m R) (M : ι → R) (D : ι → Matrix m m R) (g : ι → R)
    (hD : ∀ t ∈ s, A * D t * A = M t • A) (hg : ∑ t ∈ s, g t * M t = 1) :
    A * (∑ t ∈ s, g t • D t) * A = A := by
  calc A * (∑ t ∈ s, g t • D t) * A = ∑ t ∈ s, g t • (A * D t * A) := by
        rw [Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun t _ => by rw [Matrix.mul_smul, Matrix.smul_mul]
    _ = ∑ t ∈ s, (g t * M t) • A :=
        Finset.sum_congr rfl fun t ht => by rw [hD t ht, smul_smul]
    _ = (∑ t ∈ s, g t * M t) • A := (Finset.sum_smul).symm
    _ = A := by rw [hg, one_smul]

/-- Scope: combination over a field. If each selection `(U t, V t)` has all bordered
determinants vanishing and the minors `det(U t A V t)` satisfy a unit-ideal relation
(the hypothesis `hg`, which is where the Nullstellensatz would enter, kept separate),
then an explicit inner inverse exists. -/
theorem exists_inner_inverse {K ι : Type*} [Field K] (s : Finset ι) (A : Matrix m m K)
    (U : ι → Matrix k m K) (V : ι → Matrix m k K) (g : ι → K)
    (h : ∀ t ∈ s, ∀ i j, det (bordered (U t * A * V t) (fun a => (U t * A) a j)
      (fun b => (A * V t) i b) (A i j)) = 0)
    (hg : ∑ t ∈ s, g t * det (U t * A * V t) = 1) :
    A * (∑ t ∈ s, g t • (V t * adjugate (U t * A * V t) * U t)) * A = A := by
  refine inner_inverse_of_unit_combination s A (fun t => det (U t * A * V t))
    (fun t => V t * adjugate (U t * A * V t) * U t) g ?_ hg
  intro t ht
  have := block_adjugate A (U t) (V t) (h t ht)
  simpa only [Matrix.mul_assoc] using this

end TiltSupport

#print axioms TiltSupport.det_bordered
#print axioms TiltSupport.block_adjugate
#print axioms TiltSupport.inner_inverse_of_unit_combination
#print axioms TiltSupport.exists_inner_inverse
