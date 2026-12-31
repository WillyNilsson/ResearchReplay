import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# CycleChern: formal coefficient identities for an elliptic pair

We model the even cohomology algebra of an elliptic pair `E × E` formally.
An element has a rank `r`, a degree-two class given by a symmetric matrix
`[[a, b], [b, d]]`, and a point coefficient `p`. The intersection of two
degree-two classes is the polarization of `det`.

The Fourier transform is taken as the stated rule `(r, A, p) ↦ (p, -adj A, r)`.
This is the only transform assumption. No geometry is formalized.
The multiplication by `e^{[G]/2}` uses `G = [[0,1],[1,0]]` on each pair.
-/

namespace CycleChern

/-- An element of the formal even algebra of one elliptic pair. -/
@[ext] structure EvenPair where
  r : ℂ
  a : ℂ
  b : ℂ
  d : ℂ
  p : ℂ

/-- Determinant of the degree-two (matrix) part. -/
def detH (x : EvenPair) : ℂ := x.a * x.d - x.b ^ 2

/-- Intersection of degree-two parts: polarization of `det`. -/
def polar (x y : EvenPair) : ℂ := x.a * y.d + y.a * x.d - 2 * (x.b * y.b)

def add (x y : EvenPair) : EvenPair :=
  ⟨x.r + y.r, x.a + y.a, x.b + y.b, x.d + y.d, x.p + y.p⟩

def scale (c : ℂ) (x : EvenPair) : EvenPair :=
  ⟨c * x.r, c * x.a, c * x.b, c * x.d, c * x.p⟩

def one : EvenPair := ⟨1, 0, 0, 0, 0⟩

/-- Graded multiplication. -/
def mul (x y : EvenPair) : EvenPair :=
  ⟨x.r * y.r, x.r * y.a + y.r * x.a, x.r * y.b + y.r * x.b,
    x.r * y.d + y.r * x.d, x.r * y.p + y.r * x.p + polar x y⟩

/-- The exponential `e^{[M]} = 1 + [M] + det(M)[pt]` for `M = [[a,b],[b,d]]`. -/
def expM (a b d : ℂ) : EvenPair := ⟨1, a, b, d, a * d - b ^ 2⟩

/-- The stated transform on a pair: `(r, A, p) ↦ (p, -adj A, r)`. -/
def fourier (x : EvenPair) : EvenPair := ⟨x.p, -x.d, x.b, -x.a, x.r⟩

/-- `e^{[G]/2}` on one pair, with `G = [[0,1],[1,0]]`. -/
noncomputable def halfG : EvenPair := expM 0 (1 / 2) 0

/-- Polarization identities: `polar` is the polarization of `det`. -/
theorem polar_self (x : EvenPair) : polar x x = 2 * detH x := by
  simp only [polar, detH]; ring

theorem polar_eq_det (x y : EvenPair) :
    polar x y = detH (add x y) - detH x - detH y := by
  simp only [polar, detH, add]; ring

/-- `expM` really is the exponential `1 + H + H²/2` in this algebra. -/
theorem expM_eq (a b d : ℂ) :
    expM a b d =
      add (add one ⟨0, a, b, d, 0⟩)
        (scale (1 / 2) (mul ⟨0, a, b, d, 0⟩ ⟨0, a, b, d, 0⟩)) := by
  ext <;> simp only [expM, add, one, scale, mul, polar] <;> ring

/-- The transform of `e^{[M]}` is `det(M) - [adj M] + [pt]`. -/
theorem fourier_expM (a b d : ℂ) :
    fourier (expM a b d) = ⟨a * d - b ^ 2, -d, b, -a, 1⟩ := rfl

/-- Case `s = t`, `s² = -1`: transform followed by `e^{[G]/2}`. -/
theorem pair_same (s : ℂ) (hs : s ^ 2 = -1) :
    mul (fourier (expM s 1 s)) halfG = ⟨-2, -s, 0, -s, 1 / 2⟩ := by
  ext
  · simp only [mul, fourier, expM, halfG, polar]; linear_combination hs
  · simp only [mul, fourier, expM, halfG, polar]; ring
  · simp only [mul, fourier, expM, halfG, polar]; linear_combination (1 / 2) * hs
  · simp only [mul, fourier, expM, halfG, polar]; ring
  · simp only [mul, fourier, expM, halfG, polar]; linear_combination (-1 / 4) * hs

/-- In the case `s = t`, the result is `-2 · e^{s Θ / 2}` on the pair. -/
theorem pair_same_scale (s : ℂ) (hs : s ^ 2 = -1) :
    mul (fourier (expM s 1 s)) halfG = scale (-2) (expM (s / 2) 0 (s / 2)) := by
  rw [pair_same s hs]
  ext
  · simp only [scale, expM]; ring
  · simp only [scale, expM]; ring
  · simp only [scale, expM]; ring
  · simp only [scale, expM]; ring
  · simp only [scale, expM]; linear_combination (1 / 2) * hs

/-- Case `t = -s`, `s² = -1`: the rank is zero and the top class cancels,
leaving exactly `[M]`. -/
theorem pair_opp (s t : ℂ) (hs : s ^ 2 = -1) (ht : t = -s) :
    mul (fourier (expM s 1 t)) halfG = ⟨0, s, 1, -s, 0⟩ := by
  subst ht
  ext
  · simp only [mul, fourier, expM, halfG, polar]; linear_combination (-1) * hs
  · simp only [mul, fourier, expM, halfG, polar]; ring
  · simp only [mul, fourier, expM, halfG, polar]; linear_combination (-1 / 2) * hs
  · simp only [mul, fourier, expM, halfG, polar]; ring
  · simp only [mul, fourier, expM, halfG, polar]; linear_combination (1 / 4) * hs

/-- `M₊ = i (1,-i)ᵗ(1,-i)`, entrywise. -/
theorem Mplus_rank_one :
    Complex.I * (1 * 1) = Complex.I ∧
    Complex.I * (1 * (-Complex.I)) = 1 ∧
    Complex.I * ((-Complex.I) * (-Complex.I)) = -Complex.I := by
  refine ⟨by ring, ?_, ?_⟩
  · linear_combination (-1 : ℂ) * Complex.I_sq
  · linear_combination Complex.I * Complex.I_sq

/-- Total rank coefficient after four copies.
The rank of an external product of four pair classes is the product of ranks.
It is summed over the four terms `(s,t)` with weight `1/4`. This gives `8`. -/
theorem rank_total :
    (1 / 4 : ℂ) *
      ((mul (fourier (expM Complex.I 1 Complex.I)) halfG).r ^ 4 +
       (mul (fourier (expM (-Complex.I) 1 (-Complex.I))) halfG).r ^ 4 +
       (mul (fourier (expM Complex.I 1 (-Complex.I))) halfG).r ^ 4 +
       (mul (fourier (expM (-Complex.I) 1 Complex.I)) halfG).r ^ 4) = 8 := by
  have hn : (-Complex.I) ^ 2 = -1 := by rw [neg_sq, Complex.I_sq]
  rw [pair_same Complex.I Complex.I_sq, pair_same (-Complex.I) hn,
    pair_opp Complex.I (-Complex.I) Complex.I_sq rfl,
    pair_opp (-Complex.I) Complex.I hn (neg_neg _).symm]
  norm_num

/-- Squaring: in any commutative ring, the square of `r + y + c·D` has the
term `(2 r c)·D`. The other terms involve `y` or `D²`. -/
theorem square_expansion {A : Type*} [CommRing A] (r y c D : A) :
    (r + y + c * D) ^ 2 =
      r ^ 2 + (2 * r * y + y ^ 2) + (2 * r * c) * D + (2 * c * y * D + c ^ 2 * D ^ 2) := by
  ring

/-- Scope: with rank `8` and determinant-class coefficient `1/4`, the
coefficient `2·8·(1/4)` of the sum of determinant products in the square is
`4`, hence nonzero. That the `y`-terms contribute only multiples of `Θ⁴` is
the manuscript's geometric claim. It is not formalized here. -/
theorem det_coeff_nonzero :
    2 * (8 : ℂ) * (1 / 4) = 4 ∧ 2 * (8 : ℂ) * (1 / 4) ≠ 0 := by
  constructor <;> norm_num

/-- The eigenvalues `(2+i)^8` and `(2-i)^8` of `2+J` are distinct. -/
theorem weil_eigen_distinct : (2 + Complex.I) ^ 8 ≠ (2 - Complex.I) ^ 8 := by
  have h2 : (2 + Complex.I) ^ 2 = 3 + 4 * Complex.I := by
    linear_combination Complex.I_sq
  have h4 : (2 + Complex.I) ^ 4 = -7 + 24 * Complex.I := by
    rw [show (2 + Complex.I) ^ 4 = ((2 + Complex.I) ^ 2) ^ 2 by ring, h2]
    linear_combination 16 * Complex.I_sq
  have h8 : (2 + Complex.I) ^ 8 = -527 - 336 * Complex.I := by
    rw [show (2 + Complex.I) ^ 8 = ((2 + Complex.I) ^ 4) ^ 2 by ring, h4]
    linear_combination 576 * Complex.I_sq
  have g2 : (2 - Complex.I) ^ 2 = 3 - 4 * Complex.I := by
    linear_combination Complex.I_sq
  have g4 : (2 - Complex.I) ^ 4 = -7 - 24 * Complex.I := by
    rw [show (2 - Complex.I) ^ 4 = ((2 - Complex.I) ^ 2) ^ 2 by ring, g2]
    linear_combination 16 * Complex.I_sq
  have g8 : (2 - Complex.I) ^ 8 = -527 + 336 * Complex.I := by
    rw [show (2 - Complex.I) ^ 8 = ((2 - Complex.I) ^ 4) ^ 2 by ring, g4]
    linear_combination 576 * Complex.I_sq
  rw [h8, g8]
  intro h
  have h672 : (672 : ℂ) * Complex.I = 0 := by linear_combination -h
  rcases mul_eq_zero.mp h672 with h0 | h0
  · norm_num at h0
  · exact Complex.I_ne_zero h0

end CycleChern

-- Scope: s = t pair identity (formal coefficients, stated transform only)
#print axioms CycleChern.pair_same
#print axioms CycleChern.pair_same_scale
-- Scope: s = -t pair identity (rank zero, top class cancels)
#print axioms CycleChern.pair_opp
-- Scope: total rank coefficient after four copies equals 8
#print axioms CycleChern.rank_total
-- Scope: squaring coefficient is nonzero (coefficient level only)
#print axioms CycleChern.det_coeff_nonzero
-- Scope: (2+i)^8 ≠ (2-i)^8
#print axioms CycleChern.weil_eigen_distinct
