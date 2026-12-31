import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# QuarticExtrema

Explicit extremes of the noncentral derivative (Section 13, display (3)).
All weights are multiplied by 3, so everything is an integer:

* standard factor: `4/3, -2/3`  ↦  `4, -2`
* dual factor: `2/3, -4/3`  ↦  `2, -4`
* binary (SL₂) factor: `1, -1`  ↦  `3, -3`

A block has `p` standard, `q` dual and `a` binary factors. Its integer numerator
sum lies between `(p - q) - 3(p+q+a)` and `(p - q) + 3(p+q+a)`, and both endpoints
are attained. The same holds for products of finitely many blocks.

The Hodge-theoretic input is isolated as an explicit hypothesis `H`. Rationality of
`U` (weight `n`, level `≤ d`) forces every extremal exponent to be an integer `e`
with `|e| ≤ d` and `e ≡ n (mod 2)`. From the two realized endpoints we derive
`λ ∈ ℤ`, `|λ| ≤ d - m` and `λ ≡ n - m (mod 2)`.
-/

namespace QuarticExtrema

open Finset

def stdW (b : Bool) : ℤ := if b then 4 else -2
def dualW (b : Bool) : ℤ := if b then 2 else -4
def binW (b : Bool) : ℤ := if b then 3 else -3

lemma stdW_le (b : Bool) : stdW b ≤ 4 := by cases b <;> norm_num [stdW]
lemma stdW_ge (b : Bool) : -2 ≤ stdW b := by cases b <;> norm_num [stdW]
lemma dualW_le (b : Bool) : dualW b ≤ 2 := by cases b <;> norm_num [dualW]
lemma dualW_ge (b : Bool) : -4 ≤ dualW b := by cases b <;> norm_num [dualW]
lemma binW_le (b : Bool) : binW b ≤ 3 := by cases b <;> norm_num [binW]
lemma binW_ge (b : Bool) : -3 ≤ binW b := by cases b <;> norm_num [binW]

/-- A block: numbers of standard, dual and binary factors. -/
structure Block where
  p : ℕ
  q : ℕ
  a : ℕ

/-- A choice of extremal weight for every factor of a block. -/
structure Choice (B : Block) where
  s : Fin B.p → Bool
  t : Fin B.q → Bool
  u : Fin B.a → Bool

/-- Integer numerator (3 × eigenvalue) of a choice. -/
def numer {B : Block} (c : Choice B) : ℤ :=
  ∑ i, stdW (c.s i) + ∑ j, dualW (c.t j) + ∑ k, binW (c.u k)

def Block.m (B : Block) : ℤ := (B.p : ℤ) + B.q + B.a
def Block.center (B : Block) : ℤ := (B.p : ℤ) - B.q

lemma sum_const_fin (n : ℕ) (x : ℤ) : ∑ _i : Fin n, x = n * x := by simp

theorem numer_le {B : Block} (c : Choice B) : numer c ≤ B.center + 3 * B.m := by
  have h1 : ∑ i, stdW (c.s i) ≤ ∑ _i : Fin B.p, (4:ℤ) :=
    Finset.sum_le_sum (fun i _ => stdW_le _)
  have h2 : ∑ j, dualW (c.t j) ≤ ∑ _j : Fin B.q, (2:ℤ) :=
    Finset.sum_le_sum (fun j _ => dualW_le _)
  have h3 : ∑ k, binW (c.u k) ≤ ∑ _k : Fin B.a, (3:ℤ) :=
    Finset.sum_le_sum (fun k _ => binW_le _)
  rw [sum_const_fin] at h1 h2 h3
  unfold numer Block.center Block.m
  linarith

theorem numer_ge {B : Block} (c : Choice B) : B.center - 3 * B.m ≤ numer c := by
  have h1 : ∑ _i : Fin B.p, (-2:ℤ) ≤ ∑ i, stdW (c.s i) :=
    Finset.sum_le_sum (fun i _ => stdW_ge _)
  have h2 : ∑ _j : Fin B.q, (-4:ℤ) ≤ ∑ j, dualW (c.t j) :=
    Finset.sum_le_sum (fun j _ => dualW_ge _)
  have h3 : ∑ _k : Fin B.a, (-3:ℤ) ≤ ∑ k, binW (c.u k) :=
    Finset.sum_le_sum (fun k _ => binW_ge _)
  rw [sum_const_fin] at h1 h2 h3
  unfold numer Block.center Block.m
  linarith

def maxChoice (B : Block) : Choice B := ⟨fun _ => true, fun _ => true, fun _ => true⟩
def minChoice (B : Block) : Choice B := ⟨fun _ => false, fun _ => false, fun _ => false⟩

theorem numer_max (B : Block) : numer (maxChoice B) = B.center + 3 * B.m := by
  have h : numer (maxChoice B)
      = ∑ _i : Fin B.p, (4:ℤ) + ∑ _j : Fin B.q, (2:ℤ) + ∑ _k : Fin B.a, (3:ℤ) := by
    simp [numer, maxChoice, stdW, dualW, binW]
  rw [h, sum_const_fin, sum_const_fin, sum_const_fin]
  unfold Block.center Block.m
  ring

theorem numer_min (B : Block) : numer (minChoice B) = B.center - 3 * B.m := by
  have h : numer (minChoice B)
      = ∑ _i : Fin B.p, (-2:ℤ) + ∑ _j : Fin B.q, (-4:ℤ) + ∑ _k : Fin B.a, (-3:ℤ) := by
    simp [numer, minChoice, stdW, dualW, binW]
  rw [h, sum_const_fin, sum_const_fin, sum_const_fin]
  unfold Block.center Block.m
  ring

/-! Products of finitely many blocks. -/

def totalNumer {k : ℕ} (B : Fin k → Block) (c : ∀ i, Choice (B i)) : ℤ :=
  ∑ i, numer (c i)
def totalCenter {k : ℕ} (B : Fin k → Block) : ℤ := ∑ i, (B i).center
def totalM {k : ℕ} (B : Fin k → Block) : ℤ := ∑ i, (B i).m

theorem total_bounds {k : ℕ} (B : Fin k → Block) (c : ∀ i, Choice (B i)) :
    totalCenter B - 3 * totalM B ≤ totalNumer B c ∧
      totalNumer B c ≤ totalCenter B + 3 * totalM B := by
  constructor
  · have h := Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset (Fin k))) =>
      numer_ge (c i))
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at h
    exact h
  · have h := Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset (Fin k))) =>
      numer_le (c i))
    rw [Finset.sum_add_distrib, ← Finset.mul_sum] at h
    exact h

theorem total_max {k : ℕ} (B : Fin k → Block) :
    totalNumer B (fun i => maxChoice (B i)) = totalCenter B + 3 * totalM B := by
  unfold totalNumer totalCenter totalM
  rw [Finset.sum_congr rfl (fun i _ => numer_max (B i)), Finset.sum_add_distrib,
    ← Finset.mul_sum]

theorem total_min {k : ℕ} (B : Fin k → Block) :
    totalNumer B (fun i => minChoice (B i)) = totalCenter B - 3 * totalM B := by
  unfold totalNumer totalCenter totalM
  rw [Finset.sum_congr rfl (fun i _ => numer_min (B i)), Finset.sum_sub_distrib,
    ← Finset.mul_sum]

/-- Sharp bound and parity for λ = central part + Σ(p-q)/3.

Hypothesis `H` isolates the Hodge-theoretic input from rationality of `U`: for every
choice of extremal weights, the exponent `cen + numer/3` is an integer `e` with
`|e| ≤ d` and `e ≡ n (mod 2)`. Only the two realized endpoints are used. -/
theorem lambda_bounds {k : ℕ} (B : Fin k → Block) (cen : ℝ) (n d : ℤ)
    (H : ∀ c : ∀ i, Choice (B i), ∃ e : ℤ,
      cen + (totalNumer B c : ℝ) / 3 = e ∧ |e| ≤ d ∧ Even (e - n)) :
    ∃ l : ℤ, cen + (totalCenter B : ℝ) / 3 = l ∧ |l| ≤ d - totalM B ∧
      Even (l - (n - totalM B)) := by
  obtain ⟨e1, he1, hb1, hp1⟩ := H (fun i => maxChoice (B i))
  obtain ⟨e2, he2, hb2, _⟩ := H (fun i => minChoice (B i))
  rw [total_max] at he1
  rw [total_min] at he2
  push_cast at he1 he2
  refine ⟨e1 - totalM B, ?_, ?_, ?_⟩
  · push_cast
    linarith
  · have hr : (e2 : ℝ) = (e1 : ℝ) - 2 * (totalM B : ℝ) := by linarith
    have hz : e2 = e1 - 2 * totalM B := by exact_mod_cast hr
    rw [abs_le] at hb1 hb2 ⊢
    constructor <;> linarith [hb1.1, hb1.2, hb2.1, hb2.2]
  · have h : e1 - totalM B - (n - totalM B) = e1 - n := by ring
    rw [h]
    exact hp1

end QuarticExtrema

-- Scope: integer numerator bounds for a single block (upper/lower endpoints).
#print axioms QuarticExtrema.numer_le
#print axioms QuarticExtrema.numer_ge
-- Scope: both endpoints realized by explicit choices (single block).
#print axioms QuarticExtrema.numer_max
#print axioms QuarticExtrema.numer_min
-- Scope: bounds and realization for products of finitely many blocks.
#print axioms QuarticExtrema.total_bounds
#print axioms QuarticExtrema.total_max
#print axioms QuarticExtrema.total_min
-- Scope: integrality, sharp |λ| ≤ d - m bound and parity λ ≡ n - m (mod 2) from both endpoints.
#print axioms QuarticExtrema.lambda_bounds
