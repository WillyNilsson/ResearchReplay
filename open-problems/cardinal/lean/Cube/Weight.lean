import Cube.States
import Mathlib.Algebra.Ring.GeomSum

/-! Counting lattice points with a product of geometric weights. -/

namespace Cube.Rounding

open Finset

noncomputable section

theorem symmetric_sum {q : ℝ} (hq : 0 ≤ q) (B : ℕ) :
    ∑ z ∈ symmetric B, q ^ z.natAbs ≤ 2 * ∑ i ∈ range (B+1), q^i := by
  let P := (range (B+1)).image (fun n : ℕ => (n : ℤ))
  let N := (range (B+1)).image (fun n : ℕ => -(n : ℤ))
  let f (z : ℤ) := q ^ z.natAbs
  have hp : ∑ z ∈ P, f z ≤ ∑ i ∈ range (B+1), q^i := by
    refine (sum_image_le_of_nonneg (f := f) (s := range (B+1))
      (g := fun n : ℕ => (n : ℤ)) (fun _ _ => pow_nonneg hq _)).trans ?_
    simp [f]
  have hn : ∑ z ∈ N, f z ≤ ∑ i ∈ range (B+1), q^i := by
    refine (sum_image_le_of_nonneg (f := f) (s := range (B+1))
      (g := fun n : ℕ => -(n : ℤ)) (fun _ _ => pow_nonneg hq _)).trans ?_
    simp [f]
  have hi : 0 ≤ ∑ z ∈ P ∩ N, f z := sum_nonneg fun _ _ => pow_nonneg hq _
  have he := sum_union_inter (s₁ := P) (s₂ := N) (f := f)
  change ∑ z ∈ P ∪ N, f z ≤ _
  linarith

def discount (k : ℕ) : ℝ := 1 - 1 / (2 * k : ℝ)

theorem discount_nonneg {k : ℕ} (hk : 0 < k) : 0 ≤ discount k := by
  have he : (1 : ℝ) ≤ k := by exact_mod_cast hk
  unfold discount
  exact sub_nonneg.mpr ((div_le_iff₀ (by linarith : 0 < (2 * k : ℝ))).mpr (by linarith))

theorem discount_pow {k : ℕ} (hk : 0 < k) : 1/2 ≤ discount k ^ k := by
  have he : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have ha := discount_nonneg hk
  unfold discount at *
  rw [sub_eq_add_neg]
  refine le_trans ?_ (one_add_mul_le_pow (a := -(1 / (2 * k : ℝ))) (by linarith) k)
  field_simp
  linarith

theorem symmetric_weight {k : ℕ} (hk : 0 < k) (B : ℕ) :
    ∑ z ∈ symmetric B, discount k ^ z.natAbs ≤ (4*k : ℝ) := by
  have hq := discount_nonneg hk
  have he := geom_sum_mul_neg (discount k) (B+1)
  have he' : (∑ i ∈ range (B+1), discount k ^ i) ≤ (2*k : ℝ) := by
    rw [show 1 - discount k = 1/(2*k : ℝ) by unfold discount; ring, ← mul_div_assoc,
      mul_one] at he
    exact (div_le_one (by positivity : 0 < (2*k : ℝ))).mp
      (he.trans_le (sub_le_self _ (pow_nonneg hq _)))
  exact (symmetric_sum hq B).trans (by linarith)

theorem states_weight (ι : Type*) [Fintype ι] [DecidableEq ι] {k : ℕ} (hk : 0 < k) :
    ∑ x ∈ states ι k, discount k ^ length x ≤ (4*k : ℝ) ^ Fintype.card ι := by
  let B := Fintype.card ι * k
  let T := Fintype.piFinset (fun _ : ι => symmetric B)
  calc
    _ ≤ ∑ x ∈ T, discount k ^ length x := by
      exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ =>
        pow_nonneg (discount_nonneg hk) _
    _ = ∑ x ∈ T, ∏ i, discount k ^ (x i).natAbs := by
      exact sum_congr rfl fun x _ => (prod_pow_eq_pow_sum _ _ _).symm
    _ = ∏ _i : ι, ∑ z ∈ symmetric B, discount k ^ z.natAbs :=
      sum_prod_piFinset (ι := ι) (symmetric B) (fun (_ : ι) (z : ℤ) => discount k ^ z.natAbs)
    _ ≤ _ := by
      rw [prod_const, card_univ]
      exact pow_le_pow_left₀ (sum_nonneg fun _ _ => pow_nonneg (discount_nonneg hk) _)
        (symmetric_weight hk B) _

/-- The integer one-norm ball of radius k times the dimension contains
at most (8k)^n states. -/
theorem card_states (ι : Type*) [Fintype ι] [DecidableEq ι] {k : ℕ} (hk : 0 < k) :
    (states ι k).card ≤ (8*k) ^ Fintype.card ι := by
  have he : ((states ι k).card : ℝ) * (1/2 : ℝ)^Fintype.card ι ≤
      (4*k : ℝ)^Fintype.card ι := by
    refine le_trans ?_ (states_weight ι hk)
    rw [← nsmul_eq_mul, ← sum_const]
    refine sum_le_sum fun x hx => ?_
    have hq : discount k ≤ 1 := sub_le_self _ (by positivity)
    have hl := mem_states.mp hx
    have hu := pow_le_pow_of_le_one (discount_nonneg hk) hq hl
    rw [Nat.mul_comm, pow_mul] at hu
    exact (pow_le_pow_left₀ (by norm_num) (discount_pow hk) _).trans hu
  have hcard : ((states ι k).card : ℝ) ≤ (8*k : ℝ) ^ Fintype.card ι := by
    apply le_of_mul_le_mul_right _ (by positivity : 0 < (1/2 : ℝ)^Fintype.card ι)
    rw [← mul_pow, show (8*k : ℝ) * (1/2) = 4*k by ring]
    exact he
  exact_mod_cast hcard

end
end Cube.Rounding
