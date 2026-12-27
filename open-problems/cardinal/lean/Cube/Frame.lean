import Cube.SupLift

/-! The sign frame and the size of the zonotope measured in the one-norm. -/

namespace Cube.Rounding

open Finset

noncomputable section

variable {ι : Type*}

def binary (b : ι → Bool) : Grid ι := fun i => if b i then 1 else -1

def IntSign (w : Grid ι) : Prop := ∀ i, |w i| = 1

theorem binary_sign (b : ι → Bool) : IntSign (binary b) := by
  intro i
  simp only [binary]
  split <;> norm_num

theorem signs_binary (s : ι → ℝ) (hs : Sign s) : ∃ b, realVec (binary b) = s := by
  refine ⟨fun i => decide (s i = 1), ?_⟩
  ext i
  rcases hs i with h | h <;> norm_num [realVec, binary, h]

variable [DecidableEq ι] [Fintype ι]

def toggle (i : ι) : (ι → Bool) ≃ (ι → Bool) :=
  let f : (ι → Bool) → ι → Bool := fun b j => if j = i then !(b j) else b j
  have inv : Function.Involutive f := by
    intro b
    funext j
    by_cases h : j = i <;> simp [f, h]
  ⟨f, f, inv, inv⟩

omit [Fintype ι] in
theorem binary_toggle (i : ι) (b : ι → Bool) :
    binary (toggle i b) i = -binary b i := by
  cases h : b i <;> simp [binary, toggle, h]

omit [Fintype ι] in
theorem binary_other {i j : ι} (h : i ≠ j) (b : ι → Bool) :
    binary (toggle i b) j = binary b j := by
  simp [binary, toggle, h.symm]

theorem cross (w : Grid ι) (hw : IntSign w) (i j : ι) :
    ∑ b : ι → Bool, (w i * binary b i) * (w j * binary b j) =
      if i = j then (2 : ℤ) ^ Fintype.card ι else 0 := by
  by_cases h : i = j
  · subst j
    have hu (b : ι → Bool) : (w i * binary b i) * (w i * binary b i) = 1 := by
      rw [← sq, ← sq_abs, abs_mul, hw i, binary_sign b i]
      norm_num
    simp [hu]
  rw [if_neg h]
  let f (b : ι → Bool) := (w i * binary b i) * (w j * binary b j)
  have he : ∑ b, f b = ∑ b, -f b := by
    refine Fintype.sum_equiv (toggle i) f (fun b => -f b) fun b => ?_
    dsimp only [f]
    rw [binary_toggle, binary_other h]
    ring
  rw [sum_neg_distrib] at he
  change ∑ b, f b = 0
  linarith

theorem frame (w : Grid ι) (hw : IntSign w) :
    ∑ b : ι → Bool, (w ⬝ᵥ binary b)^2 =
      (Fintype.card ι : ℤ) * 2 ^ Fintype.card ι := by
  calc
    _ = ∑ i, ∑ b : ι → Bool, (w i * binary b i) * (w ⬝ᵥ binary b) := by
      rw [sum_comm]
      exact sum_congr rfl fun b _ => by rw [← sum_mul, sq]; rfl
    _ = ∑ i, ∑ j, ∑ b : ι → Bool, (w i * binary b i) * (w j * binary b j) := by
      exact sum_congr rfl fun i _ => by
        rw [sum_comm]
        exact sum_congr rfl fun b _ => by rw [← mul_sum]; rfl
    _ = _ := by simp [cross w hw]

theorem frame_bound (w : Grid ι) (hw : IntSign w) (r : ℕ)
    (hr : (2 ^ Fintype.card ι)^2 ≤ Fintype.card ι * r^2) :
    ∑ b : ι → Bool, |w ⬝ᵥ binary b| ≤ (Fintype.card ι : ℤ) * r := by
  let n := Fintype.card ι
  have he := sum_mul_sq_le_sq_mul_sq (univ : Finset (ι → Bool))
    (fun _ => (1 : ℤ)) (fun b => |w ⬝ᵥ binary b|)
  simp only [one_mul, one_pow, sq_abs, frame w hw, sum_const, card_univ,
    Fintype.card_fun, Fintype.card_bool, nsmul_eq_mul, mul_one, Nat.cast_pow, Nat.cast_ofNat] at he
  refine (sq_le_sq₀ (sum_nonneg fun _ _ => abs_nonneg _) (by positivity)).mp (he.trans ?_)
  have hr' : ((2 : ℤ)^n)^2 ≤ (n : ℤ) * (r : ℤ)^2 := by exact_mod_cast hr
  change (2 : ℤ)^n * ((n : ℤ) * 2^n) ≤ ((n : ℤ) * r)^2
  nlinarith [mul_le_mul_of_nonneg_left hr' (Int.natCast_nonneg n)]

end
end Cube.Rounding
