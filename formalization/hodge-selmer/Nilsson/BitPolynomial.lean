module

public import Nilsson.Degree

/-! # Evaluating ordinary integer polynomials on lifted binary coordinates -/

public section

namespace Nilsson.Digits

open MvPolynomial

variable {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
variable {I : Type*}

namespace BitPoly

theorem mono {d e : ℕ} {f : E → ℤ} (hf : BitPoly d f) (h : d ≤ e) : BitPoly e f := by
  induction e, h using Nat.le_induction with
  | base => exact hf
  | succ _ _ ih => exact ih.promote

theorem mul {d e : ℕ} {f g : E → ℤ} (hf : BitPoly d f) (hg : BitPoly e g) :
    BitPoly (d+e) (f*g) := by
  induction hf with
  | const a => exact (hg.scale a).mono (Nat.le_add_left _ _)
  | add _ _ h₁ h₂ => rw [add_mul]; exact h₁.add h₂
  | @mulBit n F b _ ih =>
    rw [mul_assoc, show n+1+e = n+e+1 by omega]
    exact .mulBit b ih

theorem bit_pow (b : E →ₗ[ZMod 2] ZMod 2) (n : ℕ) :
    BitPoly n (bit b ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact .const 1
  | succ n ih => rw [pow_succ']; exact .mulBit b ih

theorem finset_sum {d : ℕ} (u : Finset I) (f : I → E → ℤ)
    (h : ∀ i ∈ u, BitPoly d (f i)) : BitPoly d (∑ i ∈ u, f i) := by
  classical
  induction u using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact .const 0
  | @insert i u hi ih =>
    rw [Finset.sum_insert hi]
    exact .add (h i (Finset.mem_insert_self _ _))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem finset_prod (u : Finset I) (d : I → ℕ) (f : I → E → ℤ)
    (h : ∀ i ∈ u, BitPoly (d i) (f i)) :
    BitPoly (∑ i ∈ u, d i) (∏ i ∈ u, f i) := by
  classical
  induction u using Finset.induction_on with
  | empty => rw [Finset.prod_empty]; exact .const 1
  | @insert i u hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).mul
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

/-- The usual total degree bounds the degree in lifted bit variables.
The ambient binary linear forms may be repeated or linearly dependent. -/
theorem of_totalDegree {d : ℕ} (p : MvPolynomial I ℤ) (hp : p.totalDegree ≤ d)
    (b : I → E →ₗ[ZMod 2] ZMod 2) :
    BitPoly d (fun s => eval (fun i => bit (b i) s) p) := by
  classical
  have he : (fun s => eval (fun i => bit (b i) s) p) =
      ∑ m ∈ p.support, (p.coeff m) • ∏ i ∈ m.support, bit (b i) ^ m i := by
    funext s
    conv => lhs; rw [p.as_sum]
    simp only [MvPolynomial.eval_sum, eval_monomial, Finsupp.prod, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, Finset.prod_apply, Pi.pow_apply]
  rw [he]
  refine finset_sum _ _ (fun m hm => ?_)
  exact ((finset_prod m.support m (fun i => bit (b i) ^ m i)
    (fun i _ => bit_pow _ _)).scale (p.coeff m)).mono ((le_totalDegree hm).trans hp)

/-- Specialization to the literal bit coordinates of an integer polynomial. -/
theorem of_coordinates {d : ℕ} (p : MvPolynomial I ℤ) (hp : p.totalDegree ≤ d) :
    BitPoly d (fun s : I → ZMod 2 => eval (fun i => ((s i).val : ℤ)) p) :=
  of_totalDegree p hp (fun i => LinearMap.proj i)

end BitPoly

/-- Character-degree step directly for `MvPolynomial` inputs. -/
theorem polynomial_phase_degree {D : Type*} [Fintype D]
    (P : D → ℕ → MvPolynomial I ℤ) (L k : ℕ) (c : D → ℤ)
    (hp : ∀ i j, j ≤ L → (P i j).totalDegree ≤ j+2) :
    ∀ v s, (2 : ℤ) ^ (k+1) ∣ cube (phase
      (fun i j (x : I → ZMod 2) => eval (fun a => ((x a).val : ℤ)) (P i j))
      L c) (k+3) v s :=
  phase_degree _ L k c (fun i j hj => BitPoly.of_coordinates _ (hp i j hj))

end Nilsson.Digits
