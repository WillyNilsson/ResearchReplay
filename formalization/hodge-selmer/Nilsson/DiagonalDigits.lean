module

public import Nilsson.DiagonalBias

/-!
Every Selmer digit follows from high polar rank by finite averaging
and the repeated diagonal identity. No partition-rank input is needed.
-/
@[expose] public section
noncomputable section
namespace Nilsson.Digits

open Module Finset
open scoped fwdDiff BigOperators

variable {E : Type} [AddCommGroup E] [Module (ZMod 2) E]

theorem top_cube (F : E → ℤ) (k : ℕ)
    (h : ∀ v s, (2:ℤ)^(k+1) ∣ cube F (k+3) v s) :
    ∃ T : BinaryTensor E k, IsCube T ∧
    (∀ x y s, (↑(cube (Δ_[y] F) (k+1) x s) : ZMod (2^(k+1))) =
      ↑((2^k : ℕ) * (T x y).val)) ∧
    (∀ x y, T (fun _ => x) y = ↑(Δ_[x] (Δ_[y] F) 0)) := by
  obtain ⟨T,htop,hdiag⟩ := exists_top F k h
  exact ⟨T,⟨F,k,fun v y => htop v y 0⟩,htop,
    fun x y => (hdiag x y).trans (difference_diagonal F k x y)⟩


section
variable {E D : Type} [AddCommGroup E] [Module (ZMod 2) E] [Fintype E] [Fintype D]

theorem uniform_decay {ε : ℝ} (hε : 0 < ε) (L : ℕ)
    (P : D → ℕ → E → ℤ) (hp : ∀ i j, j ≤ L → BitPoly (j+2) (P i j))
    (rank : ∀ a : D → ZMod 2, a ≠ 0 → rankCut L ε <
        finrank (ZMod 2) (LinearMap.range (∑ i, a i • polar (hp i 0 (Nat.zero_le _)))))
    (a : D → ZMod (2^(L+1))) (ha : a ≠ 0) :
    ‖𝔼 s, fourierChar a (output P L s)‖ < ε := by
  classical
  obtain ⟨k, t, c, he, hc, hcoeff⟩ := frequency a ha
  have hk : k ≤ L := by omega
  simp_rw [character_phase P L k t c he a hcoeff]
  change ‖avgChar (2^(k+1)) (phase P L c)‖ < _
  by_contra! hbig
  obtain ⟨T,hcube,htop,hdiag⟩ := top_cube (phase P L c) k (phase_degree P L k c hp)
  have hs := (pow_le_pow_left₀ hε.le hbig _).trans (tensor_bias _ k T htop)
  let A := ∑ i, (c i : ZMod 2) • polar (hp i 0 (Nat.zero_le _))
  have diag (x : E) : T (fun _ => x) = A x := by
    apply LinearMap.ext
    intro y
    rw [hdiag]
    simp only [A,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,polar_apply,fwdDiff,
      Int.cast_sub, phase_mod_two, ← Finset.sum_sub_distrib,mul_sub]
  have hrank := diagonal_limit k _ (pow_pos hε _) E T A hcube diag hs
  have hc' : (fun i => (c i : ZMod 2)) ≠ 0 := by
    obtain ⟨i, hi⟩ := hc
    exact fun h => hi (congrFun h i)
  apply (rank _ hc').not_ge
  exact hrank.trans (le_sup (f := fun k => rankLimit k (ε^(2^(k+2)))) (mem_range.mpr (Nat.lt_succ_iff.mpr hk)))

end

theorem all_digits (d L : ℕ) :
    ∃ R : ℕ, ∀ (D : Type) [Fintype D], Fintype.card D = d →
      ∀ (E : Type) [AddCommGroup E] [Module (ZMod 2) E] [Fintype E]
        (P : D → ℕ → E → ℤ) (hp : ∀ i j, j ≤ L → BitPoly (j+2) (P i j)),
      (∀ a : D → ZMod 2, a ≠ 0 → R <
        finrank (ZMod 2) (LinearMap.range (∑ i, a i • polar (hp i 0 (Nat.zero_le _))))) →
      Function.Surjective (output P L) := by
  have heps : 0 < threshold d L := by unfold threshold; positivity
  refine ⟨rankCut L (threshold d L),?_⟩
  intro D _ hd E _ _ _ P hp rank
  classical
  apply surjective_of_bias_bound
  intro a ha
  have he := uniform_decay heps L P hp rank a ha
  rw [Fintype.card_fun,ZMod.card,hd]
  rw [Nat.cast_pow,Nat.cast_pow,Nat.cast_ofNat]
  exact he.le

/-- Literal polynomial statement. For fixed d and L+1 there is a uniform
rank cutoff. The bit set I is arbitrary and every target z is attained. -/
theorem all_digits_polynomial (d L : ℕ) :
    ∃ R : ℕ, ∀ (I D : Type) [Fintype I] [DecidableEq I] [Fintype D],
      Fintype.card D = d → ∀ (P : D → ℕ → MvPolynomial I ℤ)
        (hp : ∀ i j, j ≤ L → (P i j).totalDegree ≤ j+2),
      (∀ a : D → ZMod 2, a ≠ 0 → R < finrank (ZMod 2)
        (LinearMap.range (∑ i, a i • polar
          (BitPoly.of_coordinates (P i 0) (hp i 0 (Nat.zero_le _)))))) →
      ∀ z : D → ZMod (2^(L+1)), ∃ x : I → ZMod 2, ∀ i,
        ↑(∑ j ∈ range (L+1), (2:ℤ)^j *
          MvPolynomial.eval (fun b => ((x b).val : ℤ)) (P i j)) = z i := by
  obtain ⟨R, hr⟩ := all_digits d L
  refine ⟨R, ?_⟩
  intro I D _ _ _ hd P hp rank z
  let F := fun i j (x : I → ZMod 2) =>
    MvPolynomial.eval (fun b => ((x b).val : ℤ)) (P i j)
  obtain ⟨x, hx⟩ := hr D hd (I → ZMod 2) F
    (fun i j hj => BitPoly.of_coordinates _ (hp i j hj)) rank z
  exact ⟨x, congrFun hx⟩


end Nilsson.Digits
