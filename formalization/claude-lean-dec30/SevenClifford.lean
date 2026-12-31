import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NoncommRing

/-!
# SevenClifford

The algebraic step of Section 9: two involutions `L`, `M` with
`LM + ML = 2r` generate a quaternion algebra.  With `I = L` and
`J = LM - r` we prove
* `IJ + JI = 0`,
* `J² = r² - 1`,
* `LM - ML = 2J`, which is invertible when `r² ≠ 1`,
* `1, I, J, IJ` are linearly independent when `r² ≠ 1` and the algebra is
  nontrivial.  This is proved by sign projection (conjugation by `I` and
  by `J`).

The setting is any associative algebra over a characteristic-zero field.
-/

namespace SevenClifford

section Generic

variable {A : Type*} [Ring A]

/-- Anticommutation, with a central element `c` in place of the scalar. -/
lemma anticomm_gen (L M c : A) (hc : ∀ x, c * x = x * c)
    (hLM : L * M + M * L = c + c) :
    L * (L * M - c) + (L * M - c) * L = 0 := by
  have key : L * (L * M - c) + (L * M - c) * L
      = L * (L * M + M * L - (c + c)) - (c * L - L * c) := by noncomm_ring
  rw [key, hLM, hc L]
  simp

/-- Square of `J`, with a central element `c` in place of the scalar. -/
lemma sq_gen (L M c : A) (hL : L * L = 1) (hM : M * M = 1)
    (hc : ∀ x, c * x = x * c) (hLM : L * M + M * L = c + c) :
    (L * M - c) * (L * M - c) = c * c - 1 := by
  have key : (L * M - c) * (L * M - c)
      = c * c - 1 + L * (L * M + M * L - (c + c)) * M - (L * L - 1) * (M * M)
        - (M * M - 1) - (c * L - L * c) * M + L * (c * M - M * c) := by
    noncomm_ring
  rw [key, hLM, hL, hM, hc L, hc M]
  simp

/-- The commutator equals `2J`. -/
lemma comm_gen (L M c : A) (hLM : L * M + M * L = c + c) :
    L * M - M * L = (L * M - c) + (L * M - c) := by
  have key : L * M - M * L
      = (L * M - c) + (L * M - c) - (L * M + M * L - (c + c)) := by noncomm_ring
  rw [key, hLM]
  simp

end Generic

section Field

variable {F : Type*} [Field F] [CharZero F] {A : Type*} [Ring A] [Algebra F A]

/-- The element `J = LM - r`. -/
def quatJ (L M : A) (r : F) : A := L * M - algebraMap F A r

lemma eq_zero_of_two_mul' {x : F} (h : 2 * x = 0) : x = 0 :=
  (mul_eq_zero.mp h).resolve_left two_ne_zero

omit [CharZero F] in
lemma smul_one_eq_zero [Nontrivial A] {k : F} (h : k • (1 : A) = 0) : k = 0 := by
  rw [← Algebra.algebraMap_eq_smul_one] at h
  exact (algebraMap F A).injective (by rw [h, map_zero])

/-- Two-dimensional sign projection: `p + qI = 0` forces `p = q = 0`. -/
lemma two_dim_indep [Nontrivial A] {I J : A} {s p q : F} (hI : I * I = 1)
    (hIJ : I * J + J * I = 0) (hJ : J * J = s • (1 : A)) (hs : s ≠ 0)
    (h : p • (1 : A) + q • I = 0) : p = 0 ∧ q = 0 := by
  have hJI : J * I = -(I * J) := by
    rw [← sub_eq_zero, sub_neg_eq_add, add_comm]; exact hIJ
  have h1 : J * (p • (1 : A) + q • I) + (p • (1 : A) + q • I) * J = (2 * p) • J := by
    simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_one, one_mul,
      hJI, smul_neg]
    rw [two_mul, add_smul]; abel
  rw [h, mul_zero, zero_mul, add_zero] at h1
  have h2 : ((2 * p) * s) • (1 : A) = 0 := by
    rw [mul_smul, ← hJ, ← smul_mul_assoc, ← h1, zero_mul]
  have hp : p = 0 :=
    eq_zero_of_two_mul' ((mul_eq_zero.mp (smul_one_eq_zero h2)).resolve_right hs)
  subst hp
  rw [zero_smul, zero_add] at h
  have h3 : q • (1 : A) = 0 := by rw [← hI, ← smul_mul_assoc, h, zero_mul]
  exact ⟨rfl, smul_one_eq_zero h3⟩

/-- Four-dimensional sign projection for `1, I, J, IJ`. -/
lemma indep_gen [Nontrivial A] {I J : A} {s : F} (hI : I * I = 1)
    (hIJ : I * J + J * I = 0) (hJ : J * J = s • (1 : A)) (hs : s ≠ 0)
    {a b c d : F}
    (hx : a • (1 : A) + b • I + c • J + d • (I * J) = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by
  have hJI : J * I = -(I * J) := by
    rw [← sub_eq_zero, sub_neg_eq_add, add_comm]; exact hIJ
  have hII : ∀ y : A, I * (I * y) = y := fun y => by rw [← mul_assoc, hI, one_mul]
  have hconj : I * (a • (1 : A) + b • I + c • J + d • (I * J)) * I
      = a • (1 : A) + b • I + -(c • J) + -(d • (I * J)) := by
    simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_one, one_mul,
      mul_assoc, hI, hII, hJI, mul_neg, smul_neg]
  have hsum : (2 * a) • (1 : A) + (2 * b) • I = 0 := by
    calc (2 * a) • (1 : A) + (2 * b) • I
        = (a • (1 : A) + b • I + c • J + d • (I * J))
          + I * (a • (1 : A) + b • I + c • J + d • (I * J)) * I := by
          rw [hconj, two_mul, two_mul, add_smul, add_smul]; abel
      _ = 0 := by rw [hx, mul_zero, zero_mul, add_zero]
  obtain ⟨ha2, hb2⟩ := two_dim_indep hI hIJ hJ hs hsum
  have ha : a = 0 := eq_zero_of_two_mul' ha2
  have hb : b = 0 := eq_zero_of_two_mul' hb2
  have hcd : (c * s) • (1 : A) + (d * s) • I = 0 := by
    calc (c * s) • (1 : A) + (d * s) • I
        = (a • (1 : A) + b • I + c • J + d • (I * J)) * J := by
          rw [ha, hb, zero_smul, zero_smul, zero_add, zero_add, add_mul,
            smul_mul_assoc, smul_mul_assoc, mul_assoc, hJ, mul_smul, mul_smul,
            mul_smul_comm, mul_one]
      _ = 0 := by rw [hx, zero_mul]
  obtain ⟨hc2, hd2⟩ := two_dim_indep hI hIJ hJ hs hcd
  exact ⟨ha, hb, (mul_eq_zero.mp hc2).resolve_right hs,
    (mul_eq_zero.mp hd2).resolve_right hs⟩

/- Scope: for involutions `L, M` in an associative `F`-algebra (`F` a field of
characteristic zero) with `LM + ML = 2r`, put `I = L` and `J = LM - r`.  Then
`I² = 1`, `IJ + JI = 0`, `J² = r² - 1`, `LM - ML = 2J`, and the commutator
`LM - ML` is a unit whenever `r² ≠ 1`. -/
theorem quaternion_relations (L M : A) (r : F) (hL : L * L = 1) (hM : M * M = 1)
    (hLM : L * M + M * L = algebraMap F A (2 * r)) :
    L * L = 1 ∧
    L * quatJ L M r + quatJ L M r * L = 0 ∧
    quatJ L M r * quatJ L M r = algebraMap F A (r ^ 2 - 1) ∧
    L * M - M * L = 2 * quatJ L M r ∧
    (r ^ 2 ≠ 1 → IsUnit (L * M - M * L)) := by
  have hc : ∀ x, algebraMap F A r * x = x * algebraMap F A r :=
    fun x => Algebra.commutes r x
  have hLM' : L * M + M * L = algebraMap F A r + algebraMap F A r := by
    rw [hLM, two_mul, map_add]
  have hanti := anticomm_gen L M _ hc hLM'
  have hsq0 := sq_gen L M _ hL hM hc hLM'
  have hsq : quatJ L M r * quatJ L M r = algebraMap F A (r ^ 2 - 1) := by
    unfold quatJ; rw [hsq0, map_sub, map_pow, map_one, sq]
  have hcomm : L * M - M * L = 2 * quatJ L M r := by
    unfold quatJ; rw [comm_gen L M _ hLM', two_mul]
  refine ⟨hL, hanti, hsq, hcomm, ?_⟩
  intro hr
  have hs : r ^ 2 - 1 ≠ 0 := sub_ne_zero.mpr hr
  have h2s : (2 * (r ^ 2 - 1)) ≠ 0 := mul_ne_zero two_ne_zero hs
  set J := quatJ L M r with hJdef
  have hcommA : L * M - M * L = algebraMap F A 2 * J := by
    rw [hcomm, show (2 : F) = 1 + 1 by norm_num, map_add, map_one, one_add_one_eq_two]
  have h1 : (L * M - M * L) * (algebraMap F A (2 * (r ^ 2 - 1))⁻¹ * J) = 1 := by
    rw [hcommA, Algebra.commutes ((2 * (r ^ 2 - 1))⁻¹) J, ← mul_assoc,
      mul_assoc (algebraMap F A 2) J J, hsq, ← map_mul, ← map_mul,
      mul_inv_cancel₀ h2s, map_one]
  have h2 : (algebraMap F A (2 * (r ^ 2 - 1))⁻¹ * J) * (L * M - M * L) = 1 := by
    rw [hcommA, mul_assoc, ← mul_assoc J (algebraMap F A 2) J,
      ← Algebra.commutes 2 J, mul_assoc (algebraMap F A 2) J J, hsq,
      ← map_mul, ← map_mul, inv_mul_cancel₀ h2s, map_one]
  exact ⟨⟨L * M - M * L, algebraMap F A (2 * (r ^ 2 - 1))⁻¹ * J, h1, h2⟩, rfl⟩

/- Scope: under the same hypotheses, assume also `r² ≠ 1` and a nontrivial
algebra.  Then `1, I, J, IJ` (with `I = L` and `J = LM - r`) are linearly
independent over `F`.  This is proved by sign projection. -/
theorem quaternion_basis_independent [Nontrivial A] (L M : A) (r : F)
    (hL : L * L = 1) (hM : M * M = 1)
    (hLM : L * M + M * L = algebraMap F A (2 * r)) (hr : r ^ 2 ≠ 1)
    (a b c d : F)
    (h : a • (1 : A) + b • L + c • quatJ L M r + d • (L * quatJ L M r) = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by
  obtain ⟨-, hanti, hsq, -, -⟩ := quaternion_relations L M r hL hM hLM
  have hJ : quatJ L M r * quatJ L M r = (r ^ 2 - 1) • (1 : A) := by
    rw [hsq, Algebra.algebraMap_eq_smul_one]
  exact indep_gen hL hanti hJ (sub_ne_zero.mpr hr) h

end Field

end SevenClifford

#print axioms SevenClifford.quaternion_relations
#print axioms SevenClifford.quaternion_basis_independent
