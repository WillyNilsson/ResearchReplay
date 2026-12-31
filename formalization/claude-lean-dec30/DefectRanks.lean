import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace DefectRanks

/-- `R L k = ∑_{N ∈ L} (N - k)` with truncated subtraction:
the rank of the `k`-th power of a nilpotent operator with Jordan strings of lengths `L`. -/
def R (L : List ℕ) (k : ℕ) : ℕ := (L.map (fun N => N - k)).sum

/-- Number of strings of length `> k`. -/
def C (L : List ℕ) (k : ℕ) : ℕ := L.countP (fun N => k < N)

/-- Trace contribution `∑_{N ∈ L} ∑_{i<N} i (N - i)`. -/
def T (L : List ℕ) : ℕ := (L.map (fun N => ∑ i ∈ Finset.range N, i * (N - i))).sum

theorem R_cons (a : ℕ) (L : List ℕ) (k : ℕ) : R (a :: L) k = (a - k) + R L k := by
  simp [R]

theorem R_single (N k : ℕ) : R [N] k = N - k := by
  simp [R]

theorem C_cons (a : ℕ) (L : List ℕ) (k : ℕ) :
    C (a :: L) k = C L k + if k < a then 1 else 0 := by
  simp [C, List.countP_cons]

theorem R_zero_eq_sum (L : List ℕ) : R L 0 = L.sum := by
  induction L with
  | nil => simp [R]
  | cons a L ih => rw [R_cons, ih, List.sum_cons]; omega

theorem R_zero (L : List ℕ) (k : ℕ) (h : ∀ N ∈ L, N ≤ k) : R L k = 0 := by
  induction L with
  | nil => simp [R]
  | cons a L ih =>
    rw [R_cons, ih (fun N hN => h N (by simp [hN]))]
    have := h a (by simp)
    omega

theorem C_zero (L : List ℕ) (k : ℕ) (h : ∀ N ∈ L, N ≤ k) : C L k = 0 := by
  induction L with
  | nil => simp [C]
  | cons a L ih =>
    rw [C_cons, ih (fun N hN => h N (by simp [hN]))]
    have := h a (by simp)
    rw [if_neg (by omega)]

/-- First finite difference: `R L k - R L (k+1) = #{N ∈ L : N > k}`. -/
theorem step1 (L : List ℕ) (k : ℕ) : R L k = R L (k + 1) + C L k := by
  induction L with
  | nil => simp [R, C]
  | cons a L ih =>
    rw [R_cons, R_cons, C_cons, ih]
    split_ifs <;> omega

/-- Second finite difference: `C L k - C L (k+1) = multiplicity of length k+1`. -/
theorem step2 (L : List ℕ) (k : ℕ) : C L k = C L (k + 1) + L.count (k + 1) := by
  induction L with
  | nil => simp [C]
  | cons a L ih =>
    have hc : (a :: L).count (k + 1) = L.count (k + 1) + if a = k + 1 then 1 else 0 := by
      first
        | simp [List.count_cons]
        | (rw [List.count_cons]; simp [beq_iff_eq])
    rw [C_cons, C_cons, hc, ih]
    split_ifs <;> omega

/-- Downward induction from a cutoff. -/
theorem down (f g : ℕ → ℕ) (M : ℕ) (hf : ∀ k, M ≤ k → f k = 0)
    (hg : ∀ k, M ≤ k → g k = 0) (hs : ∀ k, f (k + 1) = g (k + 1) → f k = g k) :
    ∀ k, f k = g k := by
  have key : ∀ d k, M ≤ k + d → f k = g k := by
    intro d
    induction d with
    | zero => intro k hk; rw [hf k (by omega), hg k (by omega)]
    | succ d ih => intro k hk; exact hs k (ih (k + 1) (by omega))
  intro k
  exact key M k (by omega)

-- Scope: single string: ∑_{i=0}^{N-1} i(N-i) = ∑_{k=1}^{N-1} k·R([N],k).
theorem single_string (N : ℕ) :
    ∑ i ∈ Finset.range N, i * (N - i) = ∑ k ∈ Finset.Ico 1 N, k * R [N] k := by
  cases N with
  | zero => simp
  | succ n =>
    rw [Finset.sum_range_succ', Finset.sum_Ico_eq_sum_range,
      show n + 1 - 1 = n by omega, zero_mul, add_zero]
    apply Finset.sum_congr rfl
    intro i _
    rw [R_single, add_comm 1 i]

theorem trunc_sum (a M : ℕ) (h : a ≤ M) :
    ∑ k ∈ Finset.range M, k * (a - k) = ∑ i ∈ Finset.range a, i * (a - i) := by
  obtain ⟨b, rfl⟩ : ∃ b, M = a + b := ⟨M - a, by omega⟩
  rw [Finset.sum_range_add]
  have : ∑ x ∈ Finset.range b, (a + x) * (a - (a + x)) = 0 :=
    Finset.sum_eq_zero (fun x _ => by rw [show a - (a + x) = 0 by omega, mul_zero])
  rw [this, add_zero]

-- Scope: list version with any cutoff M ≥ all lengths.
theorem weighted (L : List ℕ) (M : ℕ) (h : ∀ N ∈ L, N ≤ M) :
    ∑ k ∈ Finset.range M, k * R L k = T L := by
  induction L with
  | nil => simp [R, T]
  | cons a L ih =>
    simp only [R_cons, mul_add, Finset.sum_add_distrib, T, List.map_cons, List.sum_cons]
    rw [trunc_sum a M (h a (by simp)), ih (fun N hN => h N (by simp [hN]))]
    rfl

-- Scope: defect formula (4): ∑_k k (R L k - R L' k) = T L - T L' in ℤ.
theorem defect_formula (L L' : List ℕ) (M : ℕ) (hM : ∀ N ∈ L, N ≤ M)
    (hM' : ∀ N ∈ L', N ≤ M) :
    ∑ k ∈ Finset.range M, (k : ℤ) * ((R L k : ℤ) - (R L' k : ℤ)) =
      (T L : ℤ) - (T L' : ℤ) := by
  rw [← weighted L M hM, ← weighted L' M hM']
  push_cast
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro k _
  ring

-- Scope: converse. Under rank domination and equal total length,
-- zero weighted defect ↔ all ranks equal ↔ equal multiplicities of positive lengths.
theorem converse (L L' : List ℕ) (M : ℕ) (hM : ∀ N ∈ L, N ≤ M)
    (hM' : ∀ N ∈ L', N ≤ M) (hdom : ∀ k, R L' k ≤ R L k) (hsum : L.sum = L'.sum) :
    ((∑ k ∈ Finset.range M, (k : ℤ) * ((R L k : ℤ) - (R L' k : ℤ)) = 0) ↔
        ∀ k, R L k = R L' k) ∧
      ((∀ k, R L k = R L' k) ↔ ∀ n, 0 < n → L.count n = L'.count n) := by
  constructor
  · constructor
    · intro hz
      have hnn : ∀ k ∈ Finset.range M, 0 ≤ (k : ℤ) * ((R L k : ℤ) - (R L' k : ℤ)) :=
        fun k _ => mul_nonneg (Nat.cast_nonneg _) (by have := hdom k; omega)
      have hall := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hz
      intro k
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · rw [R_zero_eq_sum, R_zero_eq_sum, hsum]
      · by_cases hkM : k < M
        · have h1 := hall k (Finset.mem_range.mpr hkM)
          rcases mul_eq_zero.mp h1 with h2 | h2 <;> omega
        · rw [R_zero L k (fun N hN => le_trans (hM N hN) (by omega)),
            R_zero L' k (fun N hN => le_trans (hM' N hN) (by omega))]
    · intro h
      apply Finset.sum_eq_zero
      intro k _
      rw [h k, sub_self, mul_zero]
  · constructor
    · intro h n hn
      obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
      have hC : ∀ j, C L j = C L' j := fun j => by
        have a := step1 L j
        have b := step1 L' j
        have := h j
        have := h (j + 1)
        omega
      have := step2 L k
      have := step2 L' k
      have := hC k
      have := hC (k + 1)
      omega
    · intro h
      have hC : ∀ j, C L j = C L' j :=
        down (C L) (C L') M
          (fun k hk => C_zero L k (fun N hN => le_trans (hM N hN) hk))
          (fun k hk => C_zero L' k (fun N hN => le_trans (hM' N hN) hk))
          (fun k hk1 => by
            have := step2 L k
            have := step2 L' k
            have := h (k + 1) (by omega)
            omega)
      exact down (R L) (R L') M
        (fun k hk => R_zero L k (fun N hN => le_trans (hM N hN) hk))
        (fun k hk => R_zero L' k (fun N hN => le_trans (hM' N hN) hk))
        (fun k hk1 => by
          have := step1 L k
          have := step1 L' k
          have := hC k
          omega)

#print axioms DefectRanks.single_string
#print axioms DefectRanks.weighted
#print axioms DefectRanks.defect_formula
#print axioms DefectRanks.converse

end DefectRanks
