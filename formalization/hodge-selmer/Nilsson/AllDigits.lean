module

public import Nilsson.Fourier
public import Nilsson.Degree
public import Nilsson.BitPolynomial
public import Nilsson.Tensor

/-!
# High polar rank controls every digit

Lemma `lem:digits`, conditional on the dimension-free partition-rank
theorem `TensorInverse`. The finite Fourier, additive degree, derivative,
Cauchy–Schwarz and diagonal rank arguments are proved in this project.
-/

@[expose] public section
noncomputable section

namespace Nilsson.Digits

open Module Finset
open scoped BigOperators fwdDiff

variable {E : Type} [AddCommGroup E] [Module (ZMod 2) E]
  {D : Type*} [Fintype D]

/-- Every degree-two bit polynomial really has a bilinear polar form. -/
theorem exists_polar {F : E → ℤ} (h : BitPoly 2 F) :
    ∃ B : E →ₗ[ZMod 2] E →ₗ[ZMod 2] ZMod 2,
      ∀ x y, B x y = ↑(Δ_[x] (Δ_[y] F) 0) := by
  obtain ⟨T, _, ht⟩ := exists_top F 0 (h.cube_dvd 3)
  refine ⟨T.toLinearMap 0 0, fun x y => ?_⟩
  have he : Function.update (0 : Fin 1 → E) 0 x = fun _ => x := by
    funext j
    rw [Subsingleton.elim j 0, Function.update_self]
  rw [MultilinearMap.toLinearMap_apply, he, ht]
  simp

/-- Polar form of the lowest digit, characterized by `polar_apply`. -/
def polar {F : E → ℤ} (h : BitPoly 2 F) := (exists_polar h).choose

theorem polar_apply {F : E → ℤ} (h : BitPoly 2 F) (x y : E) :
    polar h x y = ↑(Δ_[x] (Δ_[y] F) 0) := (exists_polar h).choose_spec x y

/-- Bias threshold 1/|target|. -/
def threshold (d L : ℕ) : ℝ := ((2^(L+1))^d : ℝ)⁻¹

/-- A sufficient polar-rank cutoff from bounds for each possible conductor. -/
def cutoff (L : ℕ) (r : ℕ → ℕ) : ℕ :=
  (range (L+1)).sup (fun k => (k+1) * r k)

variable [Fintype E]

/-- For a fixed collection of external partition bounds, prove the
quantitative version with an explicit rank cutoff. -/
theorem surjective_of_partitions
    (P : D → ℕ → E → ℤ) (L : ℕ)
    (hp : ∀ i j, j ≤ L → BitPoly (j+2) (P i j))
    (r : ℕ → ℕ)
    (bound : ∀ k ≤ L, ∀ T : BinaryTensor E k,
      threshold (Fintype.card D) L ^ (2^(k+2)) ≤ signAvg T → PartitionLe T (r k))
    (rank : ∀ a : D → ZMod 2, a ≠ 0 → cutoff L r <
      finrank (ZMod 2) (LinearMap.range (∑ i, a i • polar (hp i 0 (Nat.zero_le _))))) :
    Function.Surjective (output P L) := by
  classical
  apply surjective_of_bias_bound
  intro a ha
  obtain ⟨k, t, c, he, hc, hcoeff⟩ := frequency a ha
  have hk : k ≤ L := by omega
  have hcard : (Fintype.card (D → ZMod (2^(L+1))) : ℝ)⁻¹ =
      threshold (Fintype.card D) L := by
    rw [Fintype.card_fun, ZMod.card, threshold]
    push_cast
    rfl
  rw [hcard]
  simp_rw [character_phase P L k t c he a hcoeff]
  change ‖avgChar (2^(k+1)) (phase P L c)‖ ≤ _
  by_contra! hbig
  obtain ⟨T, htop, hdiag⟩ := exists_top (phase P L c) k (phase_degree P L k c hp)
  have heps : 0 < threshold (Fintype.card D) L := by unfold threshold; positivity
  have hs := (pow_le_pow_left₀ heps.le hbig.le _).trans (tensor_bias _ k T htop)
  obtain ⟨n, hn, A, ha', f, g, part⟩ := bound k hk T hs
  have hr := polar_rank P L k c (fun i => polar (hp i 0 (Nat.zero_le _)))
    (fun i => polar_apply _) T hdiag A ha' f g part
  rw [Fintype.card_fin] at hr
  have hc' : (fun i => (c i : ZMod 2)) ≠ 0 := by
    obtain ⟨i, hi⟩ := hc
    exact fun h => hi (congrFun h i)
  apply (rank _ hc').not_ge
  refine hr.trans ((Nat.mul_le_mul_left _ hn).trans ?_)
  exact le_sup (f := fun k => (k+1) * r k) (mem_range.mpr (Nat.lt_succ_iff.mpr hk))


/-- Lemma `lem:digits` in the manuscript. The threshold is chosen before
the binary vector space, the coordinate set and the polynomials.
L+1 is the number of digits and d is the number of outputs. -/
theorem digits (inverse : TensorInverse) (d L : ℕ) :
    ∃ R : ℕ, ∀ (D : Type) [Fintype D], Fintype.card D = d →
      ∀ (E : Type) [AddCommGroup E] [Module (ZMod 2) E] [Fintype E]
        (P : D → ℕ → E → ℤ) (hp : ∀ i j, j ≤ L → BitPoly (j+2) (P i j)),
      (∀ a : D → ZMod 2, a ≠ 0 → R <
        finrank (ZMod 2) (LinearMap.range (∑ i, a i • polar (hp i 0 (Nat.zero_le _))))) →
      Function.Surjective (output P L) := by
  have heps : 0 < threshold d L := by unfold threshold; positivity
  choose r hr using fun k => inverse k _ (pow_pos heps (2^(k+2)))
  refine ⟨cutoff L r, ?_⟩
  intro D _ hd E _ _ _ P hp rank
  apply surjective_of_partitions P L hp r _ rank
  rw [hd]
  exact fun k _ => hr k E

/-- Literal polynomial statement. For fixed d and L+1 there is a uniform
rank cutoff. The bit set I is arbitrary and every target z is attained. -/
theorem digits_polynomial (inverse : TensorInverse) (d L : ℕ) :
    ∃ R : ℕ, ∀ (I D : Type) [Fintype I] [DecidableEq I] [Fintype D],
      Fintype.card D = d → ∀ (P : D → ℕ → MvPolynomial I ℤ)
        (hp : ∀ i j, j ≤ L → (P i j).totalDegree ≤ j+2),
      (∀ a : D → ZMod 2, a ≠ 0 → R < finrank (ZMod 2)
        (LinearMap.range (∑ i, a i • polar
          (BitPoly.of_coordinates (P i 0) (hp i 0 (Nat.zero_le _)))))) →
      ∀ z : D → ZMod (2^(L+1)), ∃ x : I → ZMod 2, ∀ i,
        ↑(∑ j ∈ range (L+1), (2:ℤ)^j *
          MvPolynomial.eval (fun b => ((x b).val : ℤ)) (P i j)) = z i := by
  obtain ⟨R, hr⟩ := digits inverse d L
  refine ⟨R, ?_⟩
  intro I D _ _ _ hd P hp rank z
  let F := fun i j (x : I → ZMod 2) =>
    MvPolynomial.eval (fun b => ((x b).val : ℤ)) (P i j)
  obtain ⟨x, hx⟩ := hr D hd (I → ZMod 2) F
    (fun i j hj => BitPoly.of_coordinates _ (hp i j hj)) rank z
  exact ⟨x, congrFun hx⟩

end Nilsson.Digits
