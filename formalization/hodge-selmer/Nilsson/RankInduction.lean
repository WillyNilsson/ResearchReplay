module

public import Nilsson.RankBlocks

/-! Algebraic induction on the roots of ordinary Lefschetz strings. -/
@[expose] public section
noncomputable section
namespace Nilsson.CycleRank.Strings
open Module LinearMap Finset

variable {K E : Type*} [Field K] [CharZero K] [AddCommGroup E] [Module K E]
    [Module ℚ E] [IsScalarTower ℚ K E] {n : ℕ}
    (S : Strings K E n) (A : Subalgebra ℚ (End K E)) (hL : S.L ∈ A)

/-- Only ask for a primitive inverse after all previous degrees have split. -/
def Steps : Prop :=
  ∀ i, ∀ hi : i < n, S.rest i ∈ A → (1 : End K (S.root i)) ∈ S.action A hL i hi.le

theorem unit_of_rest (step : S.Steps A hL) {i : ℕ} (hi : i < n)
    (hr : S.rest i ∈ A) (a b : ℕ) (hb : b ≤ n-i) : S.unit i a b ∈ A := by
  have he := step i hi hr
  rw [mem_action,block_one] at he
  rw [← S.translate hi.le a b hb]
  exact A.mul_mem (A.mul_mem (A.pow_mem hL _) he) (A.pow_mem hL _)

theorem rest_mem (step : S.Steps A hL) (i : ℕ) (hi : i ≤ n) : S.rest i ∈ A := by
  induction i with
  | zero => rw [rest_zero]; exact A.one_mem
  | succ i ih =>
    rw [rest_succ]
    have hr := ih (by omega)
    exact A.sub_mem hr (A.sum_mem fun a ha =>
      S.unit_of_rest A hL step (by omega : i < n) hr a a
        (Nat.le_of_lt_succ (mem_range.mp ha)))

theorem unit_mem (step : S.Steps A hL) {i : ℕ} (hi : i < n)
    (a b : ℕ) (hb : b ≤ n-i) : S.unit i a b ∈ A :=
  S.unit_of_rest A hL step hi (S.rest_mem A hL step i hi.le) a b hb

def inverse (h : ℕ) : End K E :=
  ∑ i ∈ range (h+1), if (h-i)%2 = 0 then S.unit i ((h-i)/2) (n-i-(h-i)/2) else 0

theorem inverse_mem (step : S.Steps A hL) (h : ℕ) (hh : h < n) : S.inverse h ∈ A := by
  apply A.sum_mem
  intro i hi
  split
  · exact S.unit_mem A hL step (by have := mem_range.mp hi; omega) _ _ (by omega)
  exact A.zero_mem

end Nilsson.CycleRank.Strings
