module

public import Nilsson.Cube
public import Nilsson.Digits
import Mathlib.Tactic.Ring

/-!
# Integer polynomials in bits and their additive degree

The first step of Lemma `lem:digits`. Integer divisibility models vanishing
of the character differences modulo one without introducing division.
-/

@[expose] public section

namespace Nilsson.Digits

open scoped fwdDiff

variable {E : Type*} [AddCommGroup E]

private def cubeEval : (n : ℕ) → (Fin n → E) → E → (E → ℤ) →ₗ[ℤ] ℤ
  | 0, _, s => LinearMap.proj s
  | n+1, v, s => (cubeEval n (Fin.tail v) s).comp (fwdDiff_aux.fwdDiffₗ E ℤ (v 0))

private theorem cubeEval_apply (F : E → ℤ) (n : ℕ) (v : Fin n → E) (s : E) :
    cubeEval n v s F = cube F n v s := by
  induction n generalizing F with
  | zero => rfl
  | succ n ih => exact ih _ _

variable [Module (ZMod 2) E]

/-- Lift the value of a linear form to the integer zero or one. -/
def bit (b : E →ₗ[ZMod 2] ZMod 2) (s : E) : ℤ := (b s).val

theorem bit_shift (b : E →ₗ[ZMod 2] ZMod 2) (s x : E) :
    bit b (s+x) = bit b x + (1 - 2 * bit b x) * bit b s := by
  unfold bit
  rw [map_add]
  have cases : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
  rcases cases (b s) with h | h <;> rcases cases (b x) with h' | h' <;>
    rw [h, h'] <;> decide

/-- Integer polynomials of degree at most `d` in lifted binary linear
forms. Repetition of variables and arbitrary integer coefficients are allowed. -/
inductive BitPoly : ℕ → (E → ℤ) → Prop
  | const {d : ℕ} (a : ℤ) : BitPoly d (fun _ => a)
  | add {d : ℕ} {f g : E → ℤ} : BitPoly d f → BitPoly d g → BitPoly d (f + g)
  | mulBit {d : ℕ} {f : E → ℤ} (b : E →ₗ[ZMod 2] ZMod 2) :
      BitPoly d f → BitPoly (d+1) (bit b * f)

namespace BitPoly

variable {d : ℕ} {f : E → ℤ}

theorem promote (h : BitPoly d f) : BitPoly (d+1) f := by
  induction h with
  | const a => exact .const a
  | add _ _ h₁ h₂ => exact .add h₁ h₂
  | mulBit b _ ih => exact .mulBit b ih

theorem scale (a : ℤ) (h : BitPoly d f) : BitPoly d (a • f) := by
  induction h with
  | const c => exact .const (a * c)
  | add _ _ h₁ h₂ => rw [smul_add]; exact .add h₁ h₂
  | mulBit b _ ih => rw [← mul_smul_comm]; exact .mulBit b ih

theorem shift (h : BitPoly d f) (x : E) : BitPoly d (fun s => f (s+x)) := by
  induction h with
  | const a => exact .const a
  | add _ _ h₁ h₂ => exact .add h₁ h₂
  | @mulBit n F b _ ih =>
    have he : (fun s => (bit b * F) (s+x)) =
        bit b x • (fun s => F (s+x)) +
        (1 - 2 * bit b x) • (bit b * (fun s => F (s+x))) := by
      funext s
      simp only [Pi.mul_apply, bit_shift, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [he]
    exact .add (scale _ ih.promote) (scale _ (.mulBit b ih))

/-- A difference loses one unit of ordinary degree, except for terms that
acquire an extra factor of two. At degree zero the lower part is zero. -/
theorem difference (h : BitPoly d f) (x : E) :
    ∃ g r : E → ℤ, BitPoly (d-1) g ∧ (d = 0 → g = 0) ∧ BitPoly d r ∧
      Δ_[x] f = g + (2 : ℤ) • r := by
  induction h with
  | const a =>
    exact ⟨0, 0, .const 0, fun _ => rfl, .const 0, by simp [fwdDiff_const]; rfl⟩
  | add _ _ ih ih' =>
    obtain ⟨g, r, hg, hz, hr, he⟩ := ih
    obtain ⟨g', r', hg', hz', hr', he'⟩ := ih'
    refine ⟨g+g', r+r', .add hg hg', fun hd => by rw [hz hd, hz' hd, add_zero],
      .add hr hr', ?_⟩
    rw [fwdDiff_add, he, he', smul_add, add_add_add_comm]
  | @mulBit n F b hF ih =>
    obtain ⟨g, r, hg, hz, hr, he⟩ := ih
    let u := fun s => F (s+x)
    have hu : BitPoly n u := hF.shift x
    have hg' : BitPoly n (bit b * g) := by
      cases n with
      | zero => rw [hz rfl, mul_zero]; exact .const 0
      | succ n => exact .mulBit b hg
    refine ⟨bit b * g + bit b x • u,
      bit b * r + (-bit b x) • (bit b * u),
      .add hg' (scale _ hu), by simp, .add (.mulBit b hr) (scale _ (.mulBit b hu)), ?_⟩
    funext s
    have hf : F (s+x) - F s = g s + 2 * r s := congrFun he s
    simp only [fwdDiff, Pi.mul_apply, bit_shift, Pi.add_apply, Pi.smul_apply, smul_eq_mul, u]
    rw [sub_eq_iff_eq_add.mp hf]
    ring

/-- An `n`-fold difference of a degree-`d` bit polynomial is divisible by
`2^(n-d)`, with subtraction in the natural numbers. -/
theorem cube_dvd (h : BitPoly d f) (n : ℕ) (v : Fin n → E) (s : E) :
    (2 : ℤ) ^ (n-d) ∣ cube f n v s := by
  induction n generalizing f d with
  | zero => simp
  | succ n ih =>
    obtain ⟨g, r, hg, hz, hr, he⟩ := h.difference (v 0)
    rw [cube_succ, he, ← cubeEval_apply, map_add, map_smul, smul_eq_mul]
    apply dvd_add
    · by_cases hd : d = 0
      · rw [hz hd, map_zero]; exact dvd_zero _
      rw [cubeEval_apply, show n+1-d = n-(d-1) by omega]
      exact ih hg _
    · rw [cubeEval_apply]
      apply dvd_trans (pow_dvd_pow (2 : ℤ) (show n+1-d ≤ (n-d)+1 by omega))
      rw [pow_succ']
      exact mul_dvd_mul_left _ (ih hr _)

end BitPoly

/-- Additive degree of each character numerator, modulo `2^(k+1)`.
There are `L+1` digits. Terms in digits with index above `k` automatically
vanish in this modulus. -/
theorem phase_degree {D : Type*} [Fintype D]
    (P : D → ℕ → E → ℤ) (L k : ℕ) (c : D → ℤ)
    (hp : ∀ i j, j ≤ L → BitPoly (j+2) (P i j)) :
    ∀ v s, (2 : ℤ) ^ (k+1) ∣ cube (phase P L c) (k+3) v s := by
  intro v s
  have he : phase P L c =
      ∑ i, c i • ∑ j ∈ Finset.range (L+1), (2 : ℤ)^j • P i j := by
    funext t
    simp [phase, Finset.sum_apply]
  rw [he, ← cubeEval_apply, map_sum]
  apply Finset.dvd_sum
  intro i _
  rw [map_smul, smul_eq_mul, map_sum]
  apply dvd_mul_of_dvd_right
  apply Finset.dvd_sum
  intro j hj
  rw [map_smul, smul_eq_mul, cubeEval_apply]
  apply dvd_trans (pow_dvd_pow (2 : ℤ) (show k+1 ≤ j + (k+3-(j+2)) by omega))
  rw [pow_add]
  exact mul_dvd_mul_left _ ((hp i j (Nat.le_of_lt_succ (Finset.mem_range.mp hj))).cube_dvd _ _ _)

end Nilsson.Digits
