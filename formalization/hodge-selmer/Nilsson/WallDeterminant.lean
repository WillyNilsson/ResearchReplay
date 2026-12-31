module

public import Nilsson.WallRecurrence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The exact determinant product in ranks.tex, equation det.
The factor (-1)^(n choose 2) removes the column reversal. -/
@[expose] public section
noncomputable section
namespace Nilsson.Wall
open Matrix Finset

def term (m k n i : ℕ) : ℚ :=
  (m+i).factorial * ((n-1-i).factorial : ℚ) /
  ((m-k-i).factorial * ((k+n-1+i).factorial : ℚ))

theorem term_zero (m k n : ℕ) (h : k ≤ m) :
    term m k (n+1) 0 = (m.choose k : ℚ) * k.factorial * n.factorial / (k+n).factorial := by
  have he := congrArg (Nat.cast : ℕ → ℚ) (Nat.choose_mul_factorial_mul_factorial h)
  simp only [Nat.cast_mul] at he
  simp only [term,Nat.add_zero,Nat.add_succ,Nat.succ_sub_one,Nat.sub_zero]
  rw [← he]
  have h1 : ((m-k).factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (m-k)
  have h2 : ((k+n).factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (k+n)
  field_simp

theorem term_succ (m k n i : ℕ) :
    term m k (n+1) (i+1) = term (m+1) (k+2) n i := by
  unfold term
  rw [show m + (i+1) = m+1+i by omega,show n+1-1-(i+1) = n-1-i by omega,
    show m-k-(i+1) = m+1-(k+2)-i by omega,show k+(n+1)-1+(i+1) = k+2+n-1+i by omega]

theorem det_terms (m k n : ℕ) (h : k+n ≤ m+1) :
    (M m k n).det = (-1:ℚ)^(n.choose 2) * ∏ i ∈ range n, term m k n i := by
  induction n generalizing m k with
  | zero => simp
  | succ n ih =>
    rw [det_step,ih (m+1) (k+2) (by omega),Finset.prod_range_succ',term_zero m k n (by omega)]
    simp_rw [term_succ]
    rw [Nat.choose_succ_succ' n 1,Nat.choose_one_right,pow_add]
    ac_rfl

/-- Unsigned product as printed, indexed by the size of the square. -/
def volume (m k n : ℕ) : ℚ :=
  ∏ i ∈ range n, ((m+i).factorial:ℚ) * i.factorial /
    (((m+1-(k+n)+i).factorial : ℚ) * (k+n-1+i).factorial)

theorem volume_eq (m k n : ℕ) (h : k+n ≤ m+1) :
    ∏ i ∈ range n, term m k n i = volume m k n := by
  let a := fun i : ℕ => ((m+i).factorial:ℚ)/(k+n-1+i).factorial
  let b := fun i : ℕ => (i.factorial:ℚ)/(m+1-(k+n)+i).factorial
  calc
    _ = ∏ i ∈ range n, a i * b (n-1-i) := by
      apply prod_congr rfl
      intro i hi
      have := mem_range.mp hi
      unfold term a b
      rw [show m+1-(k+n)+(n-1-i) = m-k-i by omega,div_mul_div_comm,mul_comm
        ((k+n-1+i).factorial : ℚ)]
    _ = (∏ i ∈ range n, a i) * ∏ i ∈ range n, b i := by
      rw [prod_mul_distrib,prod_range_reflect]
    _ = volume m k n := by
      rw [← prod_mul_distrib]
      apply prod_congr rfl
      intro i _
      unfold a b
      rw [div_mul_div_comm,mul_comm ((k+n-1+i).factorial : ℚ)]

theorem det (m k n : ℕ) (h : k+n ≤ m+1) :
    (M m k n).det = (-1:ℚ)^(n.choose 2) * volume m k n := by
  rw [det_terms m k n h,volume_eq m k n h]

end Nilsson.Wall
