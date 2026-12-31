import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# GraphFourthMoment

Fourth moment bound `E[(∑ X_i)^4] ≤ 48 n²` for bounded centered summands
on a finite probability space (weights `w ≥ 0` summing to one).

The probabilistic input is isolated as an explicit hypothesis `hmom`:
every mixed fourth moment `E[X_i X_j X_k X_l]` vanishes whenever some
index occurs exactly once among `i, j, k, l`.  This is the standard
consequence of independence plus centering used in the manuscript.
No graph existence is assumed anywhere.
-/

namespace GraphFourthMoment

variable {Ω ι : Type*} [Fintype Ω] [DecidableEq ι]

/-- Some index among `i, j, k, l` occurs exactly once. -/
def HasSingleIndex (i j k l : ι) : Prop :=
  (i ≠ j ∧ i ≠ k ∧ i ≠ l) ∨ (j ≠ i ∧ j ≠ k ∧ j ≠ l) ∨
  (k ≠ i ∧ k ≠ j ∧ k ≠ l) ∨ (l ≠ i ∧ l ≠ j ∧ l ≠ k)

/-- Combinatorial core: either one of the three pairings holds,
or some index occurs exactly once. -/
theorem pairing_or_single (i j k l : ι) :
    (i = j ∧ k = l) ∨ (i = k ∧ j = l) ∨ (i = l ∧ j = k) ∨ HasSingleIndex i j k l := by
  unfold HasSingleIndex
  rcases eq_or_ne i j with hij | hij
  · rcases eq_or_ne k l with hkl | hkl
    · exact Or.inl ⟨hij, hkl⟩
    · rcases eq_or_ne i k with hik | hik
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          ⟨fun h => hkl (hik.symm.trans h.symm),
           fun h => hkl (hik.symm.trans (hij.trans h.symm)),
           fun h => hkl h.symm⟩)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          ⟨fun h => hik h.symm, fun h => hik (hij.trans h.symm), hkl⟩)))))
  · rcases eq_or_ne i k with hik | hik
    · rcases eq_or_ne j l with hjl | hjl
      · exact Or.inr (Or.inl ⟨hik, hjl⟩)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          ⟨fun h => hij h.symm, fun h => hij (hik.trans h.symm), hjl⟩))))
    · rcases eq_or_ne i l with hil | hil
      · rcases eq_or_ne j k with hjk | hjk
        · exact Or.inr (Or.inr (Or.inl ⟨hil, hjk⟩))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
            ⟨fun h => hij h.symm, hjk, fun h => hij (hil.trans h.symm)⟩))))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hij, hik, hil⟩)))

-- Scope: real summands, |X_i| ≤ 2 on every atom, finite probability weights,
-- vanishing of mixed fourth moments with a singleton index (hypothesis `hmom`).
-- Conclusion: E[(∑ X_i)^4] ≤ 48 n², n = card I (n = 0 included).
theorem fourth_moment_bound (w : Ω → ℝ) (hw0 : ∀ ω, 0 ≤ w ω) (hw1 : ∑ ω, w ω = 1)
    (I : Finset ι) (X : ι → Ω → ℝ) (hX : ∀ i ∈ I, ∀ ω, |X i ω| ≤ 2)
    (hmom : ∀ i ∈ I, ∀ j ∈ I, ∀ k ∈ I, ∀ l ∈ I, HasSingleIndex i j k l →
      ∑ ω, w ω * (X i ω * X j ω * X k ω * X l ω) = 0) :
    ∑ ω, w ω * (∑ i ∈ I, X i ω) ^ 4 ≤ 48 * (I.card : ℝ) ^ 2 := by
  have hexp : ∀ ω, (∑ i ∈ I, X i ω) ^ 4 =
      ∑ i ∈ I, ∑ j ∈ I, ∑ k ∈ I, ∑ l ∈ I, X i ω * X j ω * X k ω * X l ω := by
    intro ω
    have h2 : (∑ i ∈ I, X i ω) * (∑ i ∈ I, X i ω) = ∑ i ∈ I, ∑ j ∈ I, X i ω * X j ω := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl (fun i _ => by rw [Finset.mul_sum])
    have h3 : (∑ i ∈ I, X i ω) * (∑ i ∈ I, X i ω) * (∑ i ∈ I, X i ω) =
        ∑ i ∈ I, ∑ j ∈ I, ∑ k ∈ I, X i ω * X j ω * X k ω := by
      rw [h2, Finset.sum_mul]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl (fun j _ => by rw [Finset.mul_sum])
    have h4 : (∑ i ∈ I, X i ω) * (∑ i ∈ I, X i ω) * (∑ i ∈ I, X i ω) * (∑ i ∈ I, X i ω) =
        ∑ i ∈ I, ∑ j ∈ I, ∑ k ∈ I, ∑ l ∈ I, X i ω * X j ω * X k ω * X l ω := by
      rw [h3, Finset.sum_mul]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl (fun k _ => by rw [Finset.mul_sum])
    rw [← h4]
    ring
  have hswap : ∑ ω, w ω * (∑ i ∈ I, X i ω) ^ 4 =
      ∑ i ∈ I, ∑ j ∈ I, ∑ k ∈ I, ∑ l ∈ I, ∑ ω, w ω * (X i ω * X j ω * X k ω * X l ω) := by
    simp only [hexp, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [Finset.sum_comm]
  have hbound16 : ∀ i ∈ I, ∀ j ∈ I, ∀ k ∈ I, ∀ l ∈ I,
      ∑ ω, w ω * (X i ω * X j ω * X k ω * X l ω) ≤ 16 := by
    intro i hi j hj k hk l hl
    have hpt : ∀ ω, w ω * (X i ω * X j ω * X k ω * X l ω) ≤ w ω * 16 := by
      intro ω
      refine mul_le_mul_of_nonneg_left ?_ (hw0 ω)
      have a := hX i hi ω
      have b := hX j hj ω
      have c := hX k hk ω
      have d := hX l hl ω
      have h12 : |X i ω| * |X j ω| ≤ 2 * 2 := mul_le_mul a b (abs_nonneg _) (by norm_num)
      have h123 : |X i ω| * |X j ω| * |X k ω| ≤ 2 * 2 * 2 :=
        mul_le_mul h12 c (abs_nonneg _) (by norm_num)
      have h1234 : |X i ω| * |X j ω| * |X k ω| * |X l ω| ≤ 2 * 2 * 2 * 2 :=
        mul_le_mul h123 d (abs_nonneg _) (by norm_num)
      have habs : |X i ω * X j ω * X k ω * X l ω| =
          |X i ω| * |X j ω| * |X k ω| * |X l ω| := by
        rw [abs_mul, abs_mul, abs_mul]
      have := le_abs_self (X i ω * X j ω * X k ω * X l ω)
      linarith
    calc ∑ ω, w ω * (X i ω * X j ω * X k ω * X l ω) ≤ ∑ ω, w ω * 16 :=
          Finset.sum_le_sum (fun ω _ => hpt ω)
      _ = 16 := by rw [← Finset.sum_mul, hw1, one_mul]
  have hc1 : ∀ i ∈ I, ∀ j ∈ I, ∀ k ∈ I,
      ∑ l ∈ I, ∑ ω, w ω * (X i ω * X j ω * X k ω * X l ω)
        ≤ 16 * (if i = j then 1 else 0) + (if i = k then 16 else 0) +
          (if j = k then 16 else 0) := by
    intro i hi j hj k hk
    calc _ ≤ ∑ l ∈ I, ((if l = k then 16 * (if i = j then (1:ℝ) else 0) else 0)
          + (if l = j then (if i = k then (16:ℝ) else 0) else 0)
          + (if l = i then (if j = k then (16:ℝ) else 0) else 0)) := by
          refine Finset.sum_le_sum (fun l hl => ?_)
          have hE := hbound16 i hi j hj k hk l hl
          rcases pairing_or_single i j k l with h | h | h | h
          · rw [if_pos h.2.symm, if_pos h.1]
            split_ifs <;> linarith
          · rw [if_pos h.2.symm, if_pos h.1]
            split_ifs <;> linarith
          · rw [if_pos h.1.symm, if_pos h.2]
            split_ifs <;> linarith
          · rw [hmom i hi j hj k hk l hl h]
            split_ifs <;> norm_num
      _ = 16 * (if i = j then 1 else 0) + (if i = k then 16 else 0) +
          (if j = k then 16 else 0) := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
          simp only [Finset.sum_ite_eq, Finset.sum_ite_eq', if_pos hk, if_pos hj, if_pos hi]
  have hc2 : ∀ i ∈ I, ∀ j ∈ I,
      ∑ k ∈ I, ∑ l ∈ I, ∑ ω, w ω * (X i ω * X j ω * X k ω * X l ω)
        ≤ (if i = j then 16 * (I.card : ℝ) else 0) + 32 := by
    intro i hi j hj
    calc _ ≤ ∑ k ∈ I, (16 * (if i = j then (1:ℝ) else 0) + (if i = k then (16:ℝ) else 0)
            + (if j = k then (16:ℝ) else 0)) :=
          Finset.sum_le_sum (fun k hk => hc1 i hi j hj k hk)
      _ = (I.card : ℝ) * (16 * (if i = j then (1:ℝ) else 0)) + 16 + 16 := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
          simp only [Finset.sum_ite_eq, Finset.sum_ite_eq', if_pos hi, if_pos hj]
      _ = (if i = j then 16 * (I.card : ℝ) else 0) + 32 := by
          by_cases h : i = j
          · rw [if_pos h, if_pos h]; ring
          · rw [if_neg h, if_neg h]; ring
  have hc3 : ∀ i ∈ I,
      ∑ j ∈ I, ∑ k ∈ I, ∑ l ∈ I, ∑ ω, w ω * (X i ω * X j ω * X k ω * X l ω)
        ≤ 48 * (I.card : ℝ) := by
    intro i hi
    calc _ ≤ ∑ j ∈ I, ((if i = j then 16 * (I.card : ℝ) else 0) + 32) :=
          Finset.sum_le_sum (fun j hj => hc2 i hi j hj)
      _ = 16 * (I.card : ℝ) + (I.card : ℝ) * 32 := by
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
          simp only [Finset.sum_ite_eq, Finset.sum_ite_eq', if_pos hi]
      _ = 48 * (I.card : ℝ) := by ring
  rw [hswap]
  calc _ ≤ ∑ i ∈ I, 48 * (I.card : ℝ) := Finset.sum_le_sum (fun i hi => hc3 i hi)
    _ = 48 * (I.card : ℝ) ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]; ring

-- Scope: complex phases Z_i = X_i + i·Y_i with real and imaginary parts each
-- satisfying the hypotheses above; |∑ Z_i|^4 = ((∑X)^2 + (∑Y)^2)^2 and
-- E|∑ Z_i|^4 ≤ 192 n².
theorem complex_fourth_moment_bound (w : Ω → ℝ) (hw0 : ∀ ω, 0 ≤ w ω)
    (hw1 : ∑ ω, w ω = 1) (I : Finset ι) (X Y : ι → Ω → ℝ)
    (hX : ∀ i ∈ I, ∀ ω, |X i ω| ≤ 2) (hY : ∀ i ∈ I, ∀ ω, |Y i ω| ≤ 2)
    (hmomX : ∀ i ∈ I, ∀ j ∈ I, ∀ k ∈ I, ∀ l ∈ I, HasSingleIndex i j k l →
      ∑ ω, w ω * (X i ω * X j ω * X k ω * X l ω) = 0)
    (hmomY : ∀ i ∈ I, ∀ j ∈ I, ∀ k ∈ I, ∀ l ∈ I, HasSingleIndex i j k l →
      ∑ ω, w ω * (Y i ω * Y j ω * Y k ω * Y l ω) = 0) :
    ∑ ω, w ω * ((∑ i ∈ I, X i ω) ^ 2 + (∑ i ∈ I, Y i ω) ^ 2) ^ 2
      ≤ 192 * (I.card : ℝ) ^ 2 := by
  have h1 := fourth_moment_bound w hw0 hw1 I X hX hmomX
  have h2 := fourth_moment_bound w hw0 hw1 I Y hY hmomY
  have hp : ∀ a b : ℝ, (a ^ 2 + b ^ 2) ^ 2 ≤ 2 * a ^ 4 + 2 * b ^ 4 :=
    fun a b => by nlinarith [sq_nonneg (a ^ 2 - b ^ 2)]
  calc _ ≤ ∑ ω, (2 * (w ω * (∑ i ∈ I, X i ω) ^ 4) + 2 * (w ω * (∑ i ∈ I, Y i ω) ^ 4)) := by
        refine Finset.sum_le_sum (fun ω _ => ?_)
        calc w ω * ((∑ i ∈ I, X i ω) ^ 2 + (∑ i ∈ I, Y i ω) ^ 2) ^ 2
            ≤ w ω * (2 * (∑ i ∈ I, X i ω) ^ 4 + 2 * (∑ i ∈ I, Y i ω) ^ 4) :=
              mul_le_mul_of_nonneg_left (hp _ _) (hw0 ω)
          _ = 2 * (w ω * (∑ i ∈ I, X i ω) ^ 4) + 2 * (w ω * (∑ i ∈ I, Y i ω) ^ 4) := by ring
    _ = 2 * ∑ ω, w ω * (∑ i ∈ I, X i ω) ^ 4 + 2 * ∑ ω, w ω * (∑ i ∈ I, Y i ω) ^ 4 := by
        rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    _ ≤ 192 * (I.card : ℝ) ^ 2 := by linarith

-- Scope: Markov step used for the union bound: the probability that
-- (∑ X_i)^4 ≥ t, multiplied by t, is at most 48 n².
theorem markov_fourth (w : Ω → ℝ) (hw0 : ∀ ω, 0 ≤ w ω) (hw1 : ∑ ω, w ω = 1)
    (I : Finset ι) (X : ι → Ω → ℝ) (hX : ∀ i ∈ I, ∀ ω, |X i ω| ≤ 2)
    (hmom : ∀ i ∈ I, ∀ j ∈ I, ∀ k ∈ I, ∀ l ∈ I, HasSingleIndex i j k l →
      ∑ ω, w ω * (X i ω * X j ω * X k ω * X l ω) = 0) (t : ℝ) :
    (∑ ω ∈ Finset.univ.filter (fun ω => t ≤ (∑ i ∈ I, X i ω) ^ 4), w ω) * t
      ≤ 48 * (I.card : ℝ) ^ 2 := by
  have hmain := fourth_moment_bound w hw0 hw1 I X hX hmom
  rw [Finset.sum_mul]
  calc _ ≤ ∑ ω ∈ Finset.univ.filter (fun ω => t ≤ (∑ i ∈ I, X i ω) ^ 4),
          w ω * (∑ i ∈ I, X i ω) ^ 4 := by
        refine Finset.sum_le_sum (fun ω hω => ?_)
        exact mul_le_mul_of_nonneg_left (Finset.mem_filter.mp hω).2 (hw0 ω)
    _ ≤ ∑ ω, w ω * (∑ i ∈ I, X i ω) ^ 4 := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun ω _ _ => ?_)
        exact mul_nonneg (hw0 ω) (by nlinarith [sq_nonneg ((∑ i ∈ I, X i ω) ^ 2)])
    _ ≤ _ := hmain

end GraphFourthMoment

#print axioms GraphFourthMoment.fourth_moment_bound
#print axioms GraphFourthMoment.complex_fourth_moment_bound
#print axioms GraphFourthMoment.markov_fourth
