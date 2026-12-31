module

public import Nilsson.DiagonalDigits

/-!
Quantitative counts for all fibers, using the explicit rank cutoff
for a prescribed error tolerance.
-/
@[expose] public section
noncomputable section
namespace Nilsson.Digits

open Finset Module
open scoped BigOperators Classical

section

variable {E D : Type} [Fintype E] [Fintype D] [Nonempty E]
  {N : ℕ} [NeZero N] [DecidableEq D]

theorem fourier_discrepancy (f : E → D → ZMod N) {ε : ℝ}
    (bias : ∀ a ≠ 0, ‖𝔼 s, fourierChar a (f s)‖ ≤ ε) (y : D → ZMod N) :
    |(Fintype.card {x // f x = y} : ℝ) * Fintype.card (D → ZMod N) / Fintype.card E - 1|
      ≤ (Fintype.card (D → ZMod N) - (1:ℝ)) * ε := by
  let g := fun a => 𝔼 s, fourierChar a (f s - y)
  have he (s : E) : ∑ a, fourierChar a (f s - y) =
      (if f s = y then (1:ℂ) else 0) * Fintype.card (D → ZMod N) := by
    by_cases h : f s = y
    · simp [h,fourierChar]
    rw [ite_eq_right h,zero_mul,fourierChar_sum _ (sub_ne_zero.mpr h)]
  have sum : ∑ a, g a = (Fintype.card {x // f x = y} : ℂ) * Fintype.card (D → ZMod N) /
      Fintype.card E := by
    unfold g
    rw [← expect_sum_comm,Fintype.expect_eq_sum_div_card,Fintype.card_subtype]
    simp_rw [he,← Finset.sum_mul,Finset.sum_boole]
  have hz : g 0 = 1 := by simp [g,fourierChar]
  rw [← sum_erase_add _ _ (mem_univ 0),hz] at sum
  have hn (a) : ‖g a‖ = ‖𝔼 s, fourierChar a (f s)‖ := by
    have hg : g a = (𝔼 s, fourierChar a (f s)) / fourierChar a y := by
      simp only [g,fourierChar,Pi.sub_apply,mul_sub,sum_sub_distrib,
        AddChar.map_sub_eq_div,expect_div]
    rw [hg,norm_div,fourierChar_norm,div_one]
  rw [← Real.norm_eq_abs,← Complex.norm_real]
  push_cast
  rw [← sum,add_sub_cancel_right]
  refine (norm_sum_le _ _).trans ?_
  have h := Finset.sum_le_sum (s := univ.erase (0 : D → ZMod N))
    (fun a ha => (hn a).le.trans (bias a (mem_erase.mp ha).1))
  rwa [sum_const,nsmul_eq_mul,card_erase_of_mem (mem_univ _),card_univ,
    Nat.cast_sub Fintype.card_pos,Nat.cast_one] at h

end

theorem fiber_discrepancy {E D : Type} [AddCommGroup E] [Module (ZMod 2) E]
    [Fintype E] [Fintype D] [DecidableEq D] {ε : ℝ} (hε : 0 < ε) (L : ℕ)
    (P : D → ℕ → E → ℤ) (hp : ∀ i j, j ≤ L → BitPoly (j+2) (P i j))
    (rank : ∀ a : D → ZMod 2, a ≠ 0 → rankCut L ε <
        finrank (ZMod 2) (LinearMap.range (∑ i, a i • polar (hp i 0 (Nat.zero_le _)))))
    (z : D → ZMod (2^(L+1))) :
    |(Fintype.card {x // output P L x = z} : ℝ) * (2^(L+1))^Fintype.card D /
      Fintype.card E - 1| ≤ (((2:ℝ)^(L+1))^Fintype.card D - 1) * ε := by
  have h := fourier_discrepancy (output P L)
    (fun a ha => (uniform_decay hε L P hp rank a ha).le) z
  simpa only [Fintype.card_fun,ZMod.card,Nat.cast_pow,Nat.cast_ofNat] using h

end Nilsson.Digits
