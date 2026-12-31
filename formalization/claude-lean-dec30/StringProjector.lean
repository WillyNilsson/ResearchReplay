import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# StringProjector

Strings `v s i` in a `ℚ`-vector space `V`. String `s` has length `n s` with
`0 < n s ≤ N`, and `v s i = 0` for `i ≥ n s`.
`L` raises: `L (v s i) = v s (i+1)`.
`C` lowers: `C (v s 0) = 0` and `C (v s (i+1)) = g (n s) (i+1) • v s i` when `i+1 < n s`.
The weights `g N a` are nonzero for `0 < a < N`.

We prove:
* the powers formulas;
* the projector `P = (∏ g)⁻¹ C^{N-1} L^{N-1}` fixes bottoms of maximal strings and
  kills every other basis vector, including all vectors of shorter strings;
* `L^i P C^j / ∏_{a=1}^j g N a` acts as the matrix unit `E_{ij}` on every string.

No basis assumption is used. Everything is stated on the vectors `v s k`.
-/

namespace StringProjector

variable {V : Type*} [AddCommGroup V] [Module ℚ V] {S : Type*}

/-- `gp g m i k = g m (i+1) * ... * g m (i+k)`. -/
def gp (g : ℕ → ℕ → ℚ) (m i k : ℕ) : ℚ := ∏ a ∈ Finset.range k, g m (i + 1 + a)

lemma gp_ne_zero (g : ℕ → ℕ → ℚ) (N i k : ℕ)
    (hg : ∀ a, 0 < a → a < N → g N a ≠ 0) (h : i + k < N) : gp g N i k ≠ 0 := by
  unfold gp
  rw [Finset.prod_ne_zero_iff]
  intro a ha
  rw [Finset.mem_range] at ha
  exact hg _ (by omega) (by omega)

theorem L_pow_apply (L : V →ₗ[ℚ] V) (v : S → ℕ → V)
    (hL : ∀ s i, L (v s i) = v s (i + 1)) :
    ∀ k s i, (L ^ k) (v s i) = v s (i + k) := by
  intro k
  induction k with
  | zero => intro s i; rw [pow_zero, Nat.add_zero]; rfl
  | succ k ih =>
    intro s i
    rw [pow_succ]
    show (L ^ k) (L (v s i)) = _
    rw [hL, ih]
    congr 1
    omega

theorem C_pow_apply (C : V →ₗ[ℚ] V) (v : S → ℕ → V) (n : S → ℕ) (g : ℕ → ℕ → ℚ)
    (hC : ∀ s i, i + 1 < n s → C (v s (i + 1)) = g (n s) (i + 1) • v s i) :
    ∀ k s i, i + k < n s → (C ^ k) (v s (i + k)) = gp g (n s) i k • v s i := by
  intro k
  induction k with
  | zero =>
    intro s i _
    rw [pow_zero, Nat.add_zero]
    show v s i = gp g (n s) i 0 • v s i
    rw [gp, Finset.prod_range_zero, one_smul]
  | succ k ih =>
    intro s i h
    have e : i + (k + 1) = (i + k) + 1 := by omega
    rw [e, pow_succ]
    show (C ^ k) (C (v s (i + k + 1))) = _
    rw [hC s (i + k) (by omega), map_smul (C ^ k), ih s i (by omega), smul_smul]
    congr 1
    simp only [gp, Finset.prod_range_succ]
    rw [show i + 1 + k = i + k + 1 by omega]
    ring

theorem C_pow_kill (C : V →ₗ[ℚ] V) (v : S → ℕ → V) (n : S → ℕ) (g : ℕ → ℕ → ℚ)
    (hC0 : ∀ s, C (v s 0) = 0)
    (hC : ∀ s i, i + 1 < n s → C (v s (i + 1)) = g (n s) (i + 1) • v s i)
    (hz : ∀ s i, n s ≤ i → v s i = 0) :
    ∀ k s j, j < k → (C ^ k) (v s j) = 0 := by
  intro k
  induction k with
  | zero => intro s j hj; omega
  | succ k ih =>
    intro s j hj
    rw [pow_succ]
    show (C ^ k) (C (v s j)) = 0
    rcases j with _ | j
    · rw [hC0, map_zero]
    · by_cases h : j + 1 < n s
      · rw [hC s j h, map_smul (C ^ k), ih s j (by omega), smul_zero]
      · rw [hz s (j + 1) (by omega), map_zero, map_zero]

/-- The projector `P = (g N 1 ⋯ g N (N-1))⁻¹ • C^{N-1} L^{N-1}`. -/
def proj (L C : V →ₗ[ℚ] V) (g : ℕ → ℕ → ℚ) (N : ℕ) : V →ₗ[ℚ] V :=
  (gp g N 0 (N - 1))⁻¹ • (C ^ (N - 1) * L ^ (N - 1))

lemma proj_apply (L C : V →ₗ[ℚ] V) (g : ℕ → ℕ → ℚ) (N : ℕ) (x : V) :
    proj L C g N x = (gp g N 0 (N - 1))⁻¹ • (C ^ (N - 1)) ((L ^ (N - 1)) x) := rfl

-- Scope: P fixes the bottom of each string of maximal length N.
-- P kills every other basis vector, including all vectors of shorter strings.
theorem proj_basis (L C : V →ₗ[ℚ] V) (v : S → ℕ → V) (n : S → ℕ) (g : ℕ → ℕ → ℚ) (N : ℕ)
    (hL : ∀ s i, L (v s i) = v s (i + 1))
    (hC0 : ∀ s, C (v s 0) = 0)
    (hC : ∀ s i, i + 1 < n s → C (v s (i + 1)) = g (n s) (i + 1) • v s i)
    (hz : ∀ s i, n s ≤ i → v s i = 0)
    (hn : ∀ s, 0 < n s ∧ n s ≤ N)
    (hg : ∀ a, 0 < a → a < N → g N a ≠ 0) :
    ∀ s i, proj L C g N (v s i) = if n s = N ∧ i = 0 then v s 0 else 0 := by
  intro s i
  rw [proj_apply, L_pow_apply L v hL]
  by_cases h : n s = N ∧ i = 0
  · obtain ⟨h1, h2⟩ := h
    subst h2
    have hpos := (hn s).1
    rw [if_pos (show n s = N ∧ (0:ℕ) = 0 from ⟨h1, rfl⟩),
      C_pow_apply C v n g hC (N - 1) s 0 (by omega), h1, smul_smul,
      inv_mul_cancel₀ (gp_ne_zero g N 0 (N - 1) hg (by omega)), one_smul]
  · rw [if_neg h]
    have hle : n s ≤ i + (N - 1) := by
      by_cases h1 : n s = N
      · have : i ≠ 0 := fun hi => h ⟨h1, hi⟩
        omega
      · have := (hn s).2
        omega
    rw [hz s _ hle, map_zero, smul_zero]

-- Scope: P is idempotent on every string vector.
theorem proj_proj (L C : V →ₗ[ℚ] V) (v : S → ℕ → V) (n : S → ℕ) (g : ℕ → ℕ → ℚ) (N : ℕ)
    (hL : ∀ s i, L (v s i) = v s (i + 1))
    (hC0 : ∀ s, C (v s 0) = 0)
    (hC : ∀ s i, i + 1 < n s → C (v s (i + 1)) = g (n s) (i + 1) • v s i)
    (hz : ∀ s i, n s ≤ i → v s i = 0)
    (hn : ∀ s, 0 < n s ∧ n s ≤ N)
    (hg : ∀ a, 0 < a → a < N → g N a ≠ 0) (s : S) (i : ℕ) :
    proj L C g N (proj L C g N (v s i)) = proj L C g N (v s i) := by
  rw [proj_basis L C v n g N hL hC0 hC hz hn hg s i]
  by_cases h : n s = N ∧ i = 0
  · rw [if_pos h, proj_basis L C v n g N hL hC0 hC hz hn hg s 0,
      if_pos (show n s = N ∧ (0:ℕ) = 0 from ⟨h.1, rfl⟩)]
  · rw [if_neg h, map_zero]

/-- The candidate matrix unit `L^i P C^j / (g N 1 ⋯ g N j)`. -/
def munit (L C : V →ₗ[ℚ] V) (g : ℕ → ℕ → ℚ) (N i j : ℕ) : V →ₗ[ℚ] V :=
  (gp g N 0 j)⁻¹ • (L ^ i * proj L C g N * C ^ j)

lemma munit_apply (L C : V →ₗ[ℚ] V) (g : ℕ → ℕ → ℚ) (N i j : ℕ) (x : V) :
    munit L C g N i j x = (gp g N 0 j)⁻¹ • (L ^ i) (proj L C g N ((C ^ j) x)) := rfl

-- Scope: on every string, shorter ones included, `munit i j` sends v s j to v s i
-- when n s = N and kills all other basis vectors.
-- Only j < N is needed. The case i ≥ N holds too, since then v s i = 0.
theorem munit_basis (L C : V →ₗ[ℚ] V) (v : S → ℕ → V) (n : S → ℕ) (g : ℕ → ℕ → ℚ) (N : ℕ)
    (hL : ∀ s i, L (v s i) = v s (i + 1))
    (hC0 : ∀ s, C (v s 0) = 0)
    (hC : ∀ s i, i + 1 < n s → C (v s (i + 1)) = g (n s) (i + 1) • v s i)
    (hz : ∀ s i, n s ≤ i → v s i = 0)
    (hn : ∀ s, 0 < n s ∧ n s ≤ N)
    (hg : ∀ a, 0 < a → a < N → g N a ≠ 0) (i j : ℕ) (hj : j < N) :
    ∀ s k, munit L C g N i j (v s k) = if n s = N ∧ k = j then v s i else 0 := by
  intro s k
  rw [munit_apply]
  by_cases hkj : k < j
  · rw [C_pow_kill C v n g hC0 hC hz j s k hkj, map_zero, map_zero, smul_zero,
      if_neg (show ¬(n s = N ∧ k = j) from fun h => by have := h.2; omega)]
  · obtain ⟨m, rfl⟩ : ∃ m, k = m + j := ⟨k - j, by omega⟩
    by_cases hk : m + j < n s
    · rw [C_pow_apply C v n g hC j s m hk, map_smul (proj L C g N),
        proj_basis L C v n g N hL hC0 hC hz hn hg s m]
      by_cases hm : n s = N ∧ m = 0
      · obtain ⟨h1, h2⟩ := hm
        subst h2
        rw [if_pos (show n s = N ∧ (0:ℕ) = 0 from ⟨h1, rfl⟩),
          if_pos (show n s = N ∧ 0 + j = j from ⟨h1, by omega⟩),
          map_smul (L ^ i), L_pow_apply L v hL, h1, smul_smul,
          inv_mul_cancel₀ (gp_ne_zero g N 0 j hg (by omega)), one_smul, Nat.zero_add]
      · rw [if_neg hm, smul_zero, map_zero, smul_zero,
          if_neg (show ¬(n s = N ∧ m + j = j) from
            fun h => hm ⟨h.1, by have := h.2; omega⟩)]
    · rw [hz s _ (by omega), map_zero, map_zero, map_zero, smul_zero,
        if_neg (show ¬(n s = N ∧ m + j = j) from
          fun h => by have := h.1; have := h.2; omega)]

end StringProjector

#print axioms StringProjector.L_pow_apply
#print axioms StringProjector.C_pow_apply
#print axioms StringProjector.C_pow_kill
#print axioms StringProjector.proj_basis
#print axioms StringProjector.proj_proj
#print axioms StringProjector.munit_basis
