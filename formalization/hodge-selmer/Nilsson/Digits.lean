module

public import Mathlib.FieldTheory.ChevalleyWarning
public import Mathlib.LinearAlgebra.Multilinear.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Algebra.Group.ForwardDiff

/-!
# Partition rank bounds polar rank

The last tensor step of Lemma `lem:digits` in §8.1 of Nilsson's
`selmer-patterns/selmer.tex`. Instead of a density estimate, restrict to a
complement to the polar kernel and apply Chevalley–Warning there.
-/

public section

namespace Nilsson.Digits

open Module MvPolynomial

variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] {I J R : Type*}

section Coordinates
variable [Fintype I] [DecidableEq I] [Fintype J]

/-- Pull a multilinear form back to the diagonal in coordinates. -/
noncomputable def poly (v : J → V) (f : MultilinearMap (RingHom.id K) (fun _ : I => V) K) :
    MvPolynomial J K :=
  ∑ r : I → J, (∏ i, X (r i)) * C (f (fun i => v (r i)))

lemma poly_degree (v : J → V) (f : MultilinearMap (RingHom.id K) (fun _ : I => V) K) :
    (poly v f).totalDegree ≤ Fintype.card I := by
  apply (totalDegree_finsetSum _ _).trans
  apply Finset.sup_le
  intro r _
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, add_zero]
  refine (totalDegree_finsetProd _ _).trans ?_
  simp

lemma eval_poly (v : J → V) (f : MultilinearMap (RingHom.id K) (fun _ : I => V) K) (x : J → K) :
    eval x (poly v f) = f (fun _ => ∑ j, x j • v j) := by
  rw [poly, map_sum, f.map_sum (α := fun _ => J) (fun _ j => x j • v j)]
  apply Finset.sum_congr rfl
  intro r _
  rw [map_mul, map_prod, eval_C,
    f.map_smul_univ (fun i => x (r i)) (fun i => v (r i))]
  simp

end Coordinates

variable [Fintype K] [FiniteDimensional K V] [Fintype R]

/-- If the simultaneous diagonal zeros of nonempty multilinear forms
are contained in ker B, then the rank of B is at most the sum of their
arities. Holds over every finite field. -/
theorem rank_of_diagonal_zeros (B : V →ₗ[K] W)
    (A : R → Type*) [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    (f : ∀ i, MultilinearMap (RingHom.id K) (fun _ : A i => V) K)
    (h : ∀ x, (∀ i, f i (fun _ => x) = 0) → B x = 0) :
    finrank K (LinearMap.range B) ≤ ∑ i, Fintype.card (A i) := by
  classical
  let n := finrank K (LinearMap.range B)
  let b := finBasis K (LinearMap.range B)
  choose v hv using fun i : Fin n => LinearMap.mem_range.mp (b i).property
  let p := fun i => poly v (f i)
  by_contra! hlt
  have hd : (∑ i, (p i).totalDegree) < Fintype.card (Fin n) := by
    rw [Fintype.card_fin]
    exact lt_of_le_of_lt (Finset.sum_le_sum fun i _ => poly_degree v (f i)) hlt
  have hc := char_dvd_card_solutions_of_fintype_sum_lt (ringChar K) hd
  have he : Fintype.card {x : Fin n → K // ∀ i, eval x (p i) = 0} = 1 := by
    apply Fintype.card_eq_one_iff.mpr
    refine ⟨⟨0, ?_⟩, ?_⟩
    · intro i
      rw [eval_poly]
      simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero]
      exact (f i).map_zero
    · rintro ⟨x, hx⟩
      have hz := h (∑ i, x i • v i) fun i => (eval_poly v (f i) x).symm.trans (hx i)
      have hsum : (∑ i, x i • b i) = 0 := by
        rw [← Submodule.subtype_injective (LinearMap.range B) |>.eq_iff, map_sum, map_zero]
        rw [map_sum] at hz
        simpa only [map_smul, hv, Submodule.subtype_apply] using hz
      exact Subtype.ext (funext ((Fintype.linearIndependent_iff.mp b.linearIndependent) x hsum))
  rw [he] at hc
  exact CharP.char_ne_one K _ (Nat.eq_one_of_dvd_one hc)

/-- Write the final tensor variable separately. In each term `A i`
indexes exactly the slots in the factor omitting this variable. -/
theorem rank_of_partition [Fintype I] [DecidableEq I]
    (T : MultilinearMap (RingHom.id K) (fun _ : I => V) W) (B : V →ₗ[K] W)
    (diag : ∀ x, T (fun _ => x) = B x)
    (A : R → Finset I) (hn : ∀ i, (A i).Nonempty)
    (f : ∀ i, MultilinearMap (RingHom.id K) (fun _ : ↥(A i) => V) K)
    (g : ∀ i, MultilinearMap (RingHom.id K) (fun _ : ↥((A i)ᶜ) => V) W)
    (partition : ∀ x, T x = ∑ i, f i (fun a => x a.val) • g i (fun a => x a.val)) :
    finrank K (LinearMap.range B) ≤ Fintype.card I * Fintype.card R := by
  let _ : ∀ i, Nonempty ↥(A i) := fun i => (hn i).to_subtype
  apply le_trans (rank_of_diagonal_zeros B (fun i => ↥(A i)) f ?_)
  · calc
      _ ≤ ∑ _ : R, Fintype.card I := by
        apply Finset.sum_le_sum
        intro i _
        exact Fintype.card_le_of_injective Subtype.val Subtype.val_injective
      _ = _ := by simp [Nat.mul_comm]
  · intro x hx
    rw [← diag, partition]
    simp [hx]

section Binary
open scoped fwdDiff
variable {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]

/-- On a binary group every repeated difference along one direction
costs precisely a factor -2 after the first. -/
theorem repeat_difference (x : E) (F : E → ℤ) (k : ℕ) (s : E) :
    (Δ_[x]^[k+1] F) s = (-2)^k * Δ_[x] F s := by
  induction k generalizing s with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply' _ (k+1), fwdDiff, ih, ih, ← mul_sub,
      pow_succ, mul_assoc]
    congr 1
    simp only [fwdDiff, add_assoc, ZModModule.add_self, add_zero]
    omega

/-- The diagonal of the normalized (k+2)-fold difference is exactly the
polar form of the lowest bit, for any integer lift. Here ℓ = k+1. -/
theorem difference_diagonal (F : E → ℤ) (k : ℕ) (x y : E) :
    (↑((Δ_[x]^[k+1] (Δ_[y] F) 0) / 2^k) : ZMod 2) = ↑(Δ_[x] (Δ_[y] F) 0) := by
  rw [repeat_difference, show (-2 : ℤ) = 2 * (-1) by decide, mul_pow, mul_assoc,
    Int.mul_ediv_cancel_left _ (pow_ne_zero _ (by decide : (2 : ℤ) ≠ 0))]
  simp [ZMod.neg_eq_self_mod_two]

/-- Integer numerator of a character evaluated on weighted digit polynomials.
The input includes L+1 digits indexed from zero. -/
@[expose] def phase {D : Type*} [Fintype D] (P : D → ℕ → E → ℤ) (L : ℕ) (c : D → ℤ) (s : E) : ℤ :=
  ∑ i, c i * ∑ j ∈ Finset.range (L+1), 2^j * P i j s

omit [AddCommGroup E] [Module (ZMod 2) E] in
lemma phase_mod_two {D : Type*} [Fintype D] (P : D → ℕ → E → ℤ)
    (L : ℕ) (c : D → ℤ) (s : E) :
    (phase P L c s : ZMod 2) = ∑ i, (c i : ZMod 2) * P i 0 s := by
  rw [phase, Int.cast_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_range_succ']
  simp [pow_succ, show (2 : ZMod 2) = 0 by decide]

/-- Apply the tensor bound to a character numerator. The bilinear forms B
are the polar forms of the zeroth digit. The tensor is supplied by the
additive degree argument, and its partition is supplied by the inverse
theorem. Only the repeated-direction evaluations of that tensor are needed. -/
theorem polar_rank [FiniteDimensional (ZMod 2) E]
    {D : Type*} [Fintype D] (P : D → ℕ → E → ℤ) (L k : ℕ) (c : D → ℤ)
    (B : D → E →ₗ[ZMod 2] E →ₗ[ZMod 2] ZMod 2)
    (polar : ∀ i x y, B i x y = ↑(Δ_[x] (Δ_[y] (P i 0)) 0))
    (T : MultilinearMap (RingHom.id (ZMod 2)) (fun _ : Fin (k+1) => E)
      (E →ₗ[ZMod 2] ZMod 2))
    (top : ∀ x y, T (fun _ => x) y = ↑((Δ_[x]^[k+1] (Δ_[y] (phase P L c)) 0) / 2^k))
    (A : R → Finset (Fin (k+1))) (hn : ∀ i, (A i).Nonempty)
    (f : ∀ i, MultilinearMap (RingHom.id (ZMod 2)) (fun _ : ↥(A i) => E) (ZMod 2))
    (g : ∀ i, MultilinearMap (RingHom.id (ZMod 2)) (fun _ : ↥((A i)ᶜ) => E)
      (E →ₗ[ZMod 2] ZMod 2))
    (partition : ∀ x, T x = ∑ i, f i (fun a => x a.val) • g i (fun a => x a.val)) :
    finrank (ZMod 2) (LinearMap.range (∑ i, (c i : ZMod 2) • B i)) ≤
      (k+1) * Fintype.card R := by
  have diag : ∀ x, T (fun _ => x) = (∑ i, (c i : ZMod 2) • B i) x := by
    intro x
    apply LinearMap.ext
    intro y
    rw [top, difference_diagonal]
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, polar, fwdDiff,
      Int.cast_sub, phase_mod_two, ← Finset.sum_sub_distrib, mul_sub]
  simpa only [Fintype.card_fin] using rank_of_partition T _ diag A hn f g partition

end Binary
end Nilsson.Digits
