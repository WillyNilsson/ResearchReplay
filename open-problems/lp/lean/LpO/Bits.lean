import LpO.Mean

/-!
# Bessel inequality for the first Walsh coefficients
-/
noncomputable section
open Finset
namespace LpO

abbrev Bits (k : ℕ) := Fin k → Bool
variable {k : ℕ}

def turn (i : Fin k) : Equiv.Perm (Bits k) where
  toFun e := Function.update e i (!e i)
  invFun e := Function.update e i (!e i)
  left_inv e := by simp
  right_inv e := by simp

def bit (i : Fin k) (e : Bits k) : ℝ := if e i then 1 else -1

def fix (i : Fin k) (b : Bool) (g : Bits k → ℝ) :=
  av (fun e ↦ g (Function.update e i b))

def coef (g : Bits k → ℝ) (i : Fin k) := av (fun e ↦ bit i e * g e)

theorem bit_turn (i : Fin k) (e : Bits k) : bit i (turn i e) = -bit i e := by
  cases h : e i <;> simp [bit,turn,h]

theorem bit_other {i j : Fin k} (h : j ≠ i) (e : Bits k) :
    bit j (turn i e) = bit j e := by simp [bit,turn,h]

theorem odd_zero (g : Bits k → ℝ) (i : Fin k)
    (h : ∀ e, g (turn i e) = -g e) : av g = 0 := by
  have hh := av.perm (turn i) g
  simp only [h, av, sum_neg_distrib,mul_neg] at hh
  unfold av
  linarith

theorem bit_zero (i : Fin k) : av (bit i) = 0 := odd_zero _ i (bit_turn i)

theorem bit_coef (i j : Fin k) : coef (bit j) i = if i = j then 1 else 0 := by
  unfold coef
  split
  · next h =>
    subst j
    have hh (e : Bits k) : bit i e * bit i e = 1 := by cases h : e i <;> simp [bit,h]
    simp only [hh,av.const]
  · next h =>
    apply odd_zero _ i
    intro e
    rw [bit_turn,bit_other (Ne.symm h),neg_mul]

theorem coef_sub (g : Bits k → ℝ) (c : ℝ) (i : Fin k) :
    coef (fun e ↦ g e - c) i = coef g i := by
  simp only [coef,mul_sub,av.sub,av.right,bit_zero,zero_mul,sub_zero]

def approx (g : Bits k → ℝ) (e : Bits k) := ∑ i, coef g i * bit i e

theorem coef_approx (g : Bits k → ℝ) (i : Fin k) : coef (approx g) i = coef g i := by
  change av (fun e ↦ bit i e * ∑ j, coef g j * bit j e) = _
  have h (e : Bits k) (j : Fin k) :
      bit i e * (coef g j * bit j e) = coef g j * (bit i e * bit j e) := by ring
  simp only [mul_sum,h,av.sum,av.left,← show ∀ j, coef (bit j) i =
    av (fun e ↦ bit i e * bit j e) from fun _ ↦ rfl,bit_coef]
  simp

theorem approx_eval (g f : Bits k → ℝ) :
    av (fun e ↦ approx g e * f e) = ∑ i, coef g i * coef f i := by
  simp only [approx,Finset.sum_mul,mul_assoc,av.sum,av.left]
  rfl

theorem bessel (g : Bits k → ℝ) (c : ℝ) :
    ∑ i, (coef g i)^2 ≤ av (fun e ↦ (g e-c)^2) := by
  let f := fun e ↦ g e-c
  have h : 0 ≤ av (fun e ↦ f e ^2 - 2*(approx f e*f e) + approx f e*approx f e) := by
    exact av.nonneg fun e ↦ by nlinarith [sq_nonneg (f e-approx f e)]
  rw [av.add,av.sub,av.left,approx_eval,approx_eval] at h
  simp only [coef_approx,show ∀ i, coef f i = coef g i from coef_sub g c,← sq] at h
  change _ ≤ av (fun e ↦ f e ^ 2)
  linarith

theorem fix_eq (g : Bits k → ℝ) (i : Fin k) (b : Bool) :
    fix i b g = av g + (if b then 1 else -1) * coef g i := by
  let f := fun e ↦ g e + (if b then (1:ℝ) else -1) * (bit i e * g e)
  have he (e : Bits k) : f e + f (turn i e) = 2*g (Function.update e i b) := by
    have hh : Function.update e i (e i) = e := Function.update_eq_self _ _
    cases h : e i <;> cases b <;> simp only [h] at hh <;>
      simp [f,bit,h,turn,hh] <;> ring
  have hh : av (fun e ↦ f e + f (turn i e)) = 2*fix i b g := by
    simp only [he,av.left,fix]
  rw [av.add,av.perm] at hh
  have ht : av f = av g + (if b then 1 else -1) * coef g i := by
    unfold f coef
    rw [av.add,av.left]
  linarith

theorem fix_abs (g : Bits k → ℝ) (i : Fin k) (b : Bool) :
    |fix i b g| ≤ 2*av (fun e ↦ |g e|) := by
  have ha : |coef g i| ≤ av (fun e ↦ |g e|) := by
    have he (e : Bits k) : |bit i e * g e| = |g e| := by
      cases h : e i <;> simp [bit,h]
    simpa only [he,coef] using av.abs (fun e ↦ bit i e * g e)
  rw [fix_eq]
  apply (abs_add_le _ _).trans
  cases b <;> simp <;> linarith [av.abs g]

theorem fix_diff (g : Bits k → ℝ) (i : Fin k) :
    fix i true g - fix i false g = 2*coef g i := by
  simp [fix_eq]; ring

end LpO
