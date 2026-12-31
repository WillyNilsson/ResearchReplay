import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# JetNilpotence

Formalization of the algebraic mechanisms in Section 4 of the manuscript:
* the iterated-squaring chain `z₀ = t, z_{i+1} = z_i², z_h = 0` is solvable
  iff `t^(2^h) = 0`, with sharp threshold `N ≤ 2^h` for nilpotency order `N`;
* the concrete specialization to `ZMod (p^N)` with `t = p`;
* the ideal-product mechanism: if `t ∈ P i` for all `i` and `∏ P i ^ m i ≤ J`
  then `t ^ (∑ m i) ∈ J`.
The geometric (Bézout-type) estimate itself is NOT asserted here.
-/

namespace JetNilpotence

/-- Any solution of the chain satisfies `z i = t^(2^i)` for `i ≤ h`. -/
lemma chain_eq {A : Type*} [CommRing A] (t : A) (h : ℕ) (z : ℕ → A)
    (h0 : z 0 = t) (hs : ∀ i < h, z (i + 1) = z i ^ 2) :
    ∀ i ≤ h, z i = t ^ (2 ^ i) := by
  intro i
  induction i with
  | zero => intro _; simp [h0]
  | succ k ih =>
    intro hk
    rw [hs k (by omega), ih (by omega), ← pow_mul, pow_succ 2 k]

-- Scope: the iterated-squaring chain of length h starting at t is solvable iff t^(2^h) = 0.
theorem chain_iff {A : Type*} [CommRing A] (t : A) (h : ℕ) :
    (∃ z : ℕ → A, z 0 = t ∧ (∀ i < h, z (i + 1) = z i ^ 2) ∧ z h = 0) ↔
      t ^ (2 ^ h) = 0 := by
  constructor
  · rintro ⟨z, h0, hs, hh⟩
    rw [← chain_eq t h z h0 hs h le_rfl]
    exact hh
  · intro ht
    refine ⟨fun i => t ^ (2 ^ i), by simp, fun i _ => ?_, ht⟩
    show t ^ (2 ^ (i + 1)) = (t ^ (2 ^ i)) ^ 2
    rw [← pow_mul, pow_succ]

-- Scope: for t of nilpotency order exactly N, the chain is solvable iff N ≤ 2^h (sharp).
theorem threshold {A : Type*} [CommRing A] (t : A) (N h : ℕ)
    (hN : t ^ N = 0) (hmin : ∀ M < N, t ^ M ≠ 0) :
    (∃ z : ℕ → A, z 0 = t ∧ (∀ i < h, z (i + 1) = z i ^ 2) ∧ z h = 0) ↔
      N ≤ 2 ^ h := by
  rw [chain_iff]
  constructor
  · intro ht
    by_contra hlt
    exact hmin _ (by omega) ht
  · intro hle
    rw [← Nat.add_sub_of_le hle, pow_add, hN, zero_mul]

/-- In `ZMod (p^N)`, `p^M = 0` iff `N ≤ M`. -/
theorem zmod_pow_eq_zero_iff (p N M : ℕ) (hp : 2 ≤ p) :
    ((p : ZMod (p ^ N))) ^ M = 0 ↔ N ≤ M := by
  rw [← Nat.cast_pow, CharP.cast_eq_zero_iff (ZMod (p ^ N)) (p ^ N)]
  constructor
  · intro hd
    by_contra hlt
    have h1 : p ^ (M + 1) ∣ p ^ M := dvd_trans (pow_dvd_pow p (by omega)) hd
    have hpos : 0 < p ^ M := pow_pos (by omega) M
    have h2 := Nat.le_of_dvd hpos h1
    rw [pow_succ] at h2
    have h3 : p ^ M * 2 ≤ p ^ M * p := Nat.mul_le_mul_left _ hp
    linarith
  · intro hle
    exact pow_dvd_pow p hle

/-- `p` has nilpotency order exactly `N` in `ZMod (p^N)`. -/
theorem zmod_nilpotency_order (p N : ℕ) (hp : 2 ≤ p) :
    ((p : ZMod (p ^ N))) ^ N = 0 ∧ ∀ M < N, ((p : ZMod (p ^ N))) ^ M ≠ 0 := by
  refine ⟨(zmod_pow_eq_zero_iff p N N hp).2 le_rfl, fun M hM hz => ?_⟩
  have := (zmod_pow_eq_zero_iff p N M hp).1 hz
  omega

-- Scope: concrete specialization to ZMod (p^N), t = p: chain solvable iff N ≤ 2^h.
theorem zmod_chain (p N h : ℕ) (hp : 2 ≤ p) (_hN : 1 ≤ N) :
    (∃ z : ℕ → ZMod (p ^ N), z 0 = (p : ZMod (p ^ N)) ∧
        (∀ i < h, z (i + 1) = z i ^ 2) ∧ z h = 0) ↔ N ≤ 2 ^ h := by
  rw [chain_iff, zmod_pow_eq_zero_iff p N (2 ^ h) hp]

-- Scope: ideal product mechanism of the vertical bound (not the geometric estimate).
theorem ideal_prod_mechanism {A ι : Type*} [CommRing A] [Fintype ι]
    (P : ι → Ideal A) (m : ι → ℕ) (J : Ideal A) (t : A)
    (ht : ∀ i, t ∈ P i) (hJ : (∏ i, P i ^ m i) ≤ J) :
    t ^ (∑ i, m i) ∈ J := by
  apply hJ
  rw [← Finset.prod_pow_eq_pow_sum]
  exact Ideal.prod_mem_prod (fun i _ => Ideal.pow_mem_pow (ht i) (m i))

end JetNilpotence

#print axioms JetNilpotence.chain_iff
#print axioms JetNilpotence.threshold
#print axioms JetNilpotence.zmod_chain
#print axioms JetNilpotence.ideal_prod_mechanism
