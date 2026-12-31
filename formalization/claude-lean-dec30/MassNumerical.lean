import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# MassNumerical: the reverse comparison (ii) ⇒ (i) on the numerical lattice

This file formalizes the numerical (linear-algebra) core of the last step in the
proof of the main theorem of `bound.tex`.

Categorical input left outside (encoded as explicit hypotheses):
* `hχ` : the Euler functional `χ(A_i, -)` evaluated on the class `v` of a stable
  object `F` equals a finite sum, over the stable factors `A_{ij}` of `A_i` and the
  degrees `d` in a finite set `S i j`, of signed graded Hom dimensions
  `t i j d = ± dim Hom(A_{ij}, F[d])` (or the analogous contributions).
* `hS` : the vanishing of `Hom(A_{ij}, F[d])` unless
  `φ(F) + d ∈ [φ(A_{ij}), φ(A_{ij}) + 2]`; this is where stability and
  `gldim(σ) ≤ 2` are used.  From this phase window of length two we *prove*
  that at most three integer shifts occur.
* `ht` : the mass–Hom bound (ii) applied to the target `F[d]` (same mass `M`),
  giving `|t i j d| ≤ C_i · M`.
* `hBA` : nondegeneracy; finitely many `A_i` whose Euler functionals form an
  invertible matrix `A` (with left inverse `B`) in the numerical coordinates.
* For semistable objects: the stable factors share one phase, so their central
  charges are `M_p • w` with `‖w‖ = 1`; numerical classes add.
-/

namespace MassNumerical

/-- A phase window of length two contains at most three integer shifts. -/
lemma card_le_three_of_phase_window (S : Finset ℤ) (a φ : ℝ)
    (h : ∀ d ∈ S, a ≤ φ + d ∧ φ + d ≤ a + 2) : S.card ≤ 3 := by
  have hsub : S ⊆ Finset.Icc ⌈a - φ⌉ (⌈a - φ⌉ + 2) := by
    intro d hd
    obtain ⟨h1, h2⟩ := h d hd
    rw [Finset.mem_Icc]
    constructor
    · exact Int.ceil_le.mpr (by linarith)
    · have hc : a - φ ≤ (⌈a - φ⌉ : ℝ) := Int.le_ceil _
      have : (d : ℝ) ≤ ((⌈a - φ⌉ + 2 : ℤ) : ℝ) := by push_cast; linarith
      exact_mod_cast this
  calc S.card ≤ (Finset.Icc ⌈a - φ⌉ (⌈a - φ⌉ + 2)).card := Finset.card_le_card hsub
    _ = 3 := by
      rw [Int.card_Icc]
      have : ⌈a - φ⌉ + 2 + 1 - ⌈a - φ⌉ = 3 := by ring
      rw [this]
      rfl

/-- Bound for one Euler functional: at most three terms per stable source factor. -/
lemma row_bound (k : ℕ) (a : Fin k → ℝ) (φ c M : ℝ) (S : Fin k → Finset ℤ)
    (t : Fin k → ℤ → ℝ)
    (hS : ∀ j, ∀ d ∈ S j, a j ≤ φ + d ∧ φ + d ≤ a j + 2)
    (ht : ∀ j, ∀ d ∈ S j, |t j d| ≤ c * M) (hc : 0 ≤ c) (hM : 0 ≤ M) :
    |∑ j, ∑ d ∈ S j, t j d| ≤ 3 * (k : ℝ) * c * M := by
  have hcM : 0 ≤ c * M := mul_nonneg hc hM
  have inner : ∀ j, |∑ d ∈ S j, t j d| ≤ 3 * (c * M) := by
    intro j
    have hcard : ((S j).card : ℝ) ≤ 3 := by
      exact_mod_cast card_le_three_of_phase_window (S j) (a j) φ (hS j)
    calc |∑ d ∈ S j, t j d| ≤ ∑ d ∈ S j, |t j d| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _d ∈ S j, c * M := Finset.sum_le_sum (fun d hd => ht j d hd)
      _ = ((S j).card : ℝ) * (c * M) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 3 * (c * M) := mul_le_mul_of_nonneg_right hcard hcM
  calc |∑ j, ∑ d ∈ S j, t j d| ≤ ∑ j, |∑ d ∈ S j, t j d| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j : Fin k, 3 * (c * M) := Finset.sum_le_sum (fun j _ => inner j)
    _ = 3 * (k : ℝ) * c * M := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-- The uniform coordinate constant obtained from the inverse matrix. -/
def coordConst {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) (k : Fin n → ℕ) (C : Fin n → ℝ)
    (l : Fin n) : ℝ :=
  ∑ i, |B l i| * (3 * (k i : ℝ) * C i)

-- Scope: stable objects. Given the Euler-functional encoding, the phase-window
-- vanishing and the termwise mass–Hom bounds, every numerical coordinate of the
-- class `v` of a stable `F` of mass `M` is bounded by a constant (independent of F)
-- times `M`.
theorem stable_coord_bound {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) (hBA : B * A = 1)
    (k : Fin n → ℕ) (φsrc : ∀ i, Fin (k i) → ℝ) (C : Fin n → ℝ) (hC : ∀ i, 0 ≤ C i)
    (v : Fin n → ℝ) (φ M : ℝ) (hM : 0 ≤ M)
    (S : ∀ i, Fin (k i) → Finset ℤ) (t : ∀ i, Fin (k i) → ℤ → ℝ)
    (hS : ∀ i j, ∀ d ∈ S i j, φsrc i j ≤ φ + d ∧ φ + d ≤ φsrc i j + 2)
    (hχ : ∀ i, (A.mulVec v) i = ∑ j, ∑ d ∈ S i j, t i j d)
    (ht : ∀ i j, ∀ d ∈ S i j, |t i j d| ≤ C i * M) :
    ∀ l, |v l| ≤ coordConst B k C l * M := by
  intro l
  set w := A.mulVec v with hw
  have hv0 : B.mulVec w = v := by
    rw [hw, Matrix.mulVec_mulVec, hBA, Matrix.one_mulVec]
  have hv : v l = ∑ i, B l i * w i := by
    rw [← hv0]; rfl
  have hrow : ∀ i, |w i| ≤ 3 * (k i : ℝ) * C i * M := by
    intro i
    rw [hχ i]
    exact row_bound (k i) (φsrc i) φ (C i) M (S i) (t i) (hS i) (ht i) (hC i) hM
  calc |v l| = |∑ i, B l i * w i| := by rw [hv]
    _ ≤ ∑ i, |B l i * w i| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i, |B l i| * |w i| := Finset.sum_congr rfl (fun i _ => abs_mul _ _)
    _ ≤ ∑ i, |B l i| * (3 * (k i : ℝ) * C i * M) :=
        Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hrow i) (abs_nonneg _))
    _ = coordConst B k C l * M := by
        unfold coordConst
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl ?_
        intro i _
        ring

-- Scope: semistable objects. A semistable `E` with stable factors `F_p` of one common
-- phase (central charges `M_p • w`, `‖w‖ = 1`) and class `∑ v_p` satisfies the
-- coordinate bound `|[E]_l| ≤ K_l · |Z(E)|` with the same uniform constant `K_l`.
theorem semistable_coord_bound {n r : ℕ} {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V]
    (A B : Matrix (Fin n) (Fin n) ℝ) (hBA : B * A = 1)
    (k : Fin n → ℕ) (φsrc : ∀ i, Fin (k i) → ℝ) (C : Fin n → ℝ) (hC : ∀ i, 0 ≤ C i)
    (φ : ℝ) (w : V) (hw : ‖w‖ = 1)
    (v : Fin r → Fin n → ℝ) (M : Fin r → ℝ) (hM : ∀ p, 0 ≤ M p)
    (S : Fin r → ∀ i, Fin (k i) → Finset ℤ) (t : Fin r → ∀ i, Fin (k i) → ℤ → ℝ)
    (hS : ∀ p i j, ∀ d ∈ S p i j, φsrc i j ≤ φ + d ∧ φ + d ≤ φsrc i j + 2)
    (hχ : ∀ p i, (A.mulVec (v p)) i = ∑ j, ∑ d ∈ S p i j, t p i j d)
    (ht : ∀ p i j, ∀ d ∈ S p i j, |t p i j d| ≤ C i * M p) :
    ∀ l, |(∑ p, v p) l| ≤ coordConst B k C l * ‖∑ p, M p • w‖ := by
  intro l
  have hnorm : ‖∑ p, M p • w‖ = ∑ p, M p := by
    rw [← Finset.sum_smul, norm_smul, hw, mul_one,
      Real.norm_of_nonneg (Finset.sum_nonneg (fun p _ => hM p))]
  rw [hnorm, Finset.sum_apply]
  calc |∑ p, v p l| ≤ ∑ p, |v p l| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ p, coordConst B k C l * M p :=
        Finset.sum_le_sum (fun p _ =>
          stable_coord_bound A B hBA k φsrc C hC (v p) φ (M p) (hM p) (S p) (t p)
            (hS p) (hχ p) (ht p) l)
    _ = coordConst B k C l * ∑ p, M p := by rw [Finset.mul_sum]

end MassNumerical

#print axioms MassNumerical.card_le_three_of_phase_window
#print axioms MassNumerical.stable_coord_bound
#print axioms MassNumerical.semistable_coord_bound
