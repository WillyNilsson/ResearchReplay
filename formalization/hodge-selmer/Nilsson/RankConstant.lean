module

public import Nilsson.RankIdentify
public import Nilsson.RankBridge
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! The shared integer in the two tests and its vanishing criterion.
No assumption of the vanishing criterion is needed. -/
@[expose] public section
noncomputable section
namespace Nilsson.CycleRank.Strings
open Module LinearMap

variable {K E : Type*} [Field K] [CharZero K] [AddCommGroup E] [Module K E]
    [Module ℚ E] [IsScalarTower ℚ K E] [FiniteDimensional K E]
    {r : ℕ} (S : Strings K E (r+1)) (A : Subalgebra ℚ (End K E)) (hL : S.L ∈ A)
    (h : S.Prior A) (ht : Traced (S.full A hL r))

/-- The integer of equation (s). -/
def s := defect (S.full A hL r)

include h ht in
theorem constant : defect (S.action A hL r (by omega)) = S.s A hL :=
  (S.compression A hL h).defect_eq ht

include h in
omit [FiniteDimensional K E] in
theorem last_step : S.B A ↔ (1 : End K (S.root r)) ∈ S.action A hL r (by omega) := by
  rw [S.algebraic_iff A hL]
  constructor
  · intro step
    exact step r (by omega) (S.prior_rest A hL h r le_rfl)
  intro x i hi hr
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|e
  · exact x
  exact S.prior_step A hL h _ e hr

include h ht in
/-- First assertion of Theorem growth, from the two-slot data. -/
theorem vanishing : S.B A ↔ S.s A hL = 0 := by
  rw [S.last_step A hL h,← S.constant A hL h ht,zero_iff ((S.compression A hL h).traced ht)]

include h ht in
theorem mass (N : ℕ) :
    Cup.mass (S.action A hL r (by omega)) (r+1-r) N =
      (N:ℚ)^2 * (S.s A hL : ℚ) / 2 := by
  rw [Cup.mass,S.constant A hL h ht,Nat.add_sub_cancel_left]
  norm_num [Nat.choose]
  ring

end Nilsson.CycleRank.Strings
