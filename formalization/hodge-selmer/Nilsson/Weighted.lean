module

public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Group.Pi.Units
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.Ring

/-!
# Weighted polynomial elimination for §8.2

An entry at precision `n` is a sum of powers of two times integer
polynomials, the coefficient of `2^j` having ordinary degree at most `j`.
-/

@[expose] public section
noncomputable section
namespace Nilsson.Weighted
open MvPolynomial

abbrev Bits (B : Type*) := B → ZMod 2
abbrev R (n : ℕ) := ZMod (2 ^ n)
variable {B I J K : Type*} {n : ℕ}

def liftBits (x : Bits B) (b : B) : ℤ := (x b).val

def term (n j : ℕ) (p : MvPolynomial B ℤ) (x : Bits B) : R n :=
  2 ^ j * (eval (liftBits x) p : ℤ)

/-- Truncated weighted polynomial expansion. -/
def Good (f : Bits B → R n) : Prop :=
  ∃ P : ℕ → MvPolynomial B ℤ, (∀ j < n, (P j).totalDegree ≤ j) ∧
    ∀ x, f x = ∑ j ∈ Finset.range n, term n j (P j) x

namespace Good

variable {f g : Bits B → R n}

theorem add (hf : Good f) (hg : Good g) : Good (fun x => f x + g x) := by
  obtain ⟨P, hp, ef⟩ := hf
  obtain ⟨Q, hq, eg⟩ := hg
  refine ⟨fun j => P j + Q j, fun j hj =>
    (totalDegree_add _ _).trans (max_le (hp j hj) (hq j hj)), fun x => ?_⟩
  simp only [ef, eg, term, map_add, Int.cast_add, mul_add, Finset.sum_add_distrib]

theorem sub (hf : Good f) (hg : Good g) : Good (fun x => f x - g x) := by
  obtain ⟨P, hp, ef⟩ := hf
  obtain ⟨Q, hq, eg⟩ := hg
  refine ⟨fun j => P j - Q j, fun j hj =>
    (totalDegree_sub _ _).trans (max_le (hp j hj) (hq j hj)), fun x => ?_⟩
  simp only [ef, eg, term, map_sub, Int.cast_sub, mul_sub, Finset.sum_sub_distrib]

theorem zero : Good (fun _ : Bits B => (0 : R n)) :=
  ⟨fun _ => 0, by simp, by simp [term]⟩

theorem single (n j : ℕ) (p : MvPolynomial B ℤ) (hp : p.totalDegree ≤ j) :
    Good (term n j p) := by
  by_cases hj : j < n
  · refine ⟨fun i => if i = j then p else 0, ?_, ?_⟩
    · intro i _
      dsimp only
      split
      · next h => exact h.symm ▸ hp
      · simp
    · intro x
      rw [Finset.sum_eq_single_of_mem j (Finset.mem_range.mpr hj)]
      · simp
      · intro i _ hi
        simp [hi, term]
  · have hn : (2 : R n)^n = 0 := by
      simpa only [Nat.cast_pow, Nat.cast_ofNat] using ZMod.natCast_self (2^n)
    have he : term n j p = fun _ => 0 := by
      funext x
      simp only [term, pow_eq_zero_of_le (Nat.le_of_not_gt hj) hn, zero_mul]
    rw [he]
    exact zero

theorem const (a : R n) : Good (fun _ : Bits B => a) := by
  have h := single n 0 (C (σ := B) (a.val : ℤ)) (by rw [totalDegree_C])
  have he : term n 0 (C (σ := B) (a.val : ℤ)) = fun _ => a := by
    funext x
    rw [term, pow_zero, one_mul, eval_C, Int.cast_natCast, ZMod.natCast_zmod_val]
  rwa [he] at h

theorem sum (s : Finset I) (F : I → Bits B → R n) (h : ∀ i ∈ s, Good (F i)) :
    Good (fun x => ∑ i ∈ s, F i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact zero
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem mul (hf : Good f) (hg : Good g) : Good (fun x => f x * g x) := by
  obtain ⟨P, hp, ef⟩ := hf
  obtain ⟨Q, hq, eg⟩ := hg
  simp only [ef, eg, Finset.sum_mul]
  simp only [Finset.mul_sum]
  refine sum _ (fun i x => ∑ j ∈ Finset.range n,
    term n i (P i) x * term n j (Q j) x) (fun i hi => ?_)
  refine sum _ (fun j x => term n i (P i) x * term n j (Q j) x) (fun j hj => ?_)
  have h := single n (i+j) (P i * Q j) ((totalDegree_mul _ _).trans
    (Nat.add_le_add (hp _ (Finset.mem_range.mp hi)) (hq _ (Finset.mem_range.mp hj))))
  convert h using 1
  funext x
  simp only [term, map_mul, Int.cast_mul, pow_add]
  ring

end Good

/-- Reduction of a positive-precision residue to a bit. -/
def reduce (n : ℕ) : R (n+1) →+* ZMod 2 :=
  ZMod.castHom (dvd_pow_self 2 n.succ_ne_zero) _

theorem Good.reduce_eq {f : Bits B → R (n+1)} (hf : Good f) (x : Bits B) :
    reduce n (f x) = reduce n (f 0) := by
  obtain ⟨P, hp, ef⟩ := hf
  have hc := totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero (hp 0 n.zero_lt_succ))
  obtain ⟨c,hc⟩ : ∃ c, P 0 = C c := ⟨_, hc⟩
  simp only [ef, Finset.sum_range_succ', term, hc, eval_C, map_add, map_sum,
    map_mul, map_pow, map_ofNat, show (2 : ZMod 2) = 0 by decide,
    pow_succ, mul_zero, zero_mul, Finset.sum_const_zero]

/-- Entrywise weighted expansion for a family of matrices. -/
def Family (A : Bits B → Matrix I J (R n)) := ∀ i j, Good (fun x => A x i j)

namespace Family

theorem const (A : Matrix I J (R n)) : Family (fun _ : Bits B => A) :=
  fun i j => Good.const (A i j)

theorem sub {A C : Bits B → Matrix I J (R n)} (ha : Family A) (hc : Family C) :
    Family (fun x => A x - C x) :=
  fun i j => (ha i j).sub (hc i j)

theorem mul [Fintype J] {A : Bits B → Matrix I J (R n)} {C : Bits B → Matrix J K (R n)}
    (ha : Family A) (hc : Family C) : Family (fun x => A x * C x) :=
  fun i k => Good.sum Finset.univ (fun j x => A x i j * C x j k)
    (fun j _ => (ha i j).mul (hc j k))

variable [Fintype I] [DecidableEq I]

theorem pow {A : Bits B → Matrix I I (R n)} (ha : Family A) (k : ℕ) :
    Family (fun x => A x ^ k) := by
  induction k with
  | zero => simp only [pow_zero]; exact const 1
  | succ k ih => simp only [pow_succ]; exact ih.mul ha

variable {A : Bits B → Matrix I I (R (n+1))}

/-- Invertibility at just the zero bit vector after reduction mod two
implies invertibility at every bit vector to full precision. -/
theorem unit (ha : Family A) (h0 : IsUnit ((A 0).map (reduce n))) (x : Bits B) :
    IsUnit (A x) := by
  have hm : (A x).map (reduce n) = (A 0).map (reduce n) :=
    Matrix.ext fun i j => (ha i j).reduce_eq x
  have hdet : IsUnit (reduce n (A x).det) := by
    rw [RingHom.map_det, RingHom.mapMatrix_apply, hm]
    exact (Matrix.isUnit_iff_isUnit_det _).mp h0
  rw [Matrix.isUnit_iff_isUnit_det]
  have lift (a : R (n+1)) (h : IsUnit (reduce n a)) : IsUnit a := by
    rw [← ZMod.natCast_zmod_val a, map_natCast, ZMod.isUnit_iff_coprime] at h
    rw [← ZMod.natCast_zmod_val a, ZMod.isUnit_iff_coprime,
      Nat.coprime_pow_right_iff n.zero_lt_succ]
    exact h
  exact lift _ hdet

/-- All inverses are given by the same nonnegative power. This proves
weighted closure without choosing a lift of the inverse at each precision. -/
theorem inv [Finite B] (ha : Family A) (h0 : IsUnit ((A 0).map (reduce n))) :
    Family (fun x => (A x)⁻¹) := by
  have h : IsUnit A := Pi.isUnit_iff.mpr (ha.unit h0)
  obtain ⟨k, hk, hk'⟩ := h.isOfFinOrder.exists_pow_eq_one
  have he : (fun x => (A x)⁻¹) = fun x => (A x)^(k-1) := by
    funext x
    apply Matrix.inv_eq_left_inv
    rw [← pow_succ, Nat.sub_add_cancel hk]
    exact congrFun hk' x
  rw [he]
  exact ha.pow _

/-- Eliminate an invertible complementary block, allowing rectangular
off-diagonal blocks and arbitrary finite precision. -/
theorem schur [Finite B] {D : Bits B → Matrix J K (R (n+1))}
    {C : Bits B → Matrix J I (R (n+1))} {E : Bits B → Matrix I K (R (n+1))}
    (ha : Family A) (h0 : IsUnit ((A 0).map (reduce n)))
    (hd : Family D) (hc : Family C) (he : Family E) :
    Family (fun x => D x - C x * (A x)⁻¹ * E x) := hd.sub ((hc.mul (ha.inv h0)).mul he)

end Family


end Nilsson.Weighted
end
