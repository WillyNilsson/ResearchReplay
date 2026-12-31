module

public import Nilsson.RankFull

/-! The sum of the already-split string inverses supplies the projector
onto the old part of H^r(X) in Proposition constant. -/
@[expose] public section
noncomputable section
namespace Nilsson.CycleRank.Strings
open Module LinearMap Finset

variable {K E : Type*} [Field K] [CharZero K] [AddCommGroup E] [Module K E]
    [Module ℚ E] [IsScalarTower ℚ K E] {r : ℕ}
    (S : Strings K E (r+1)) (A : Subalgebra ℚ (End K E)) (hL : S.L ∈ A)

/-- The lower inverse conclusion of Lemma spread. -/
def Prior : Prop :=
  ∀ i < r, ∃ z ∈ A, S.Lowers z (r+1-i) ∧ S.Inverts i z

theorem prior_step (h : S.Prior A) (i : ℕ) (hi : i < r) (hr : S.rest i ∈ A) :
    (1 : End K (S.root i)) ∈ S.action A hL i (by omega) := by
  obtain ⟨z,hz,hl,he⟩ := h i hi
  rw [S.action_iff A hL i (by omega) hr]
  refine ⟨z,hz,hl,?_⟩
  ext x
  have ht := (he.1 _ (S.mem_grade i 0 x (by omega) (Nat.zero_le _) (by simp))).2
  rw [S.powers _ (by omega),zero_add] at ht
  rw [acts,comp_apply,comp_apply,ht,S.same _ (by omega) _ (Nat.zero_le _)]
  rfl

include hL in
theorem prior_block (h : S.Prior A) (i : ℕ) (hi : i < r) (hr : S.rest i ∈ A)
    (a b : ℕ) (hb : b ≤ r+1-i) : S.unit i a b ∈ A := by
  have he := S.prior_step A hL h i hi hr
  rw [mem_action,block_one] at he
  rw [← S.translate (by omega) a b hb]
  exact A.mul_mem (A.mul_mem (A.pow_mem hL _) he) (A.pow_mem hL _)

include hL in
theorem prior_rest (h : S.Prior A) (i : ℕ) (hi : i ≤ r) : S.rest i ∈ A := by
  induction i with
  | zero => rw [rest_zero]; exact A.one_mem
  | succ i ih =>
    rw [rest_succ]
    have hr := ih (by omega)
    exact A.sub_mem hr (A.sum_mem fun a ha =>
      S.prior_block A hL h i (by omega) hr a a
        (Nat.le_of_lt_succ (mem_range.mp ha)))

def old : End K E := S.inverse r - S.unit r 0 1

include hL in
theorem old_mem (h : S.Prior A) : S.old ∈ A := by
  rw [old,inverse,sum_range_succ]
  simp only [Nat.sub_self,Nat.zero_mod,ite_true,Nat.zero_div,Nat.add_sub_cancel_left,
    Nat.sub_zero,add_sub_cancel_right]
  apply A.sum_mem
  intro i hi
  split
  · exact S.prior_block A hL h i (mem_range.mp hi)
      (S.prior_rest A hL h i (mem_range.mp hi).le) _ _ (by omega)
  exact A.zero_mem

omit [CharZero K] [Module ℚ E] [IsScalarTower ℚ K E] in
theorem old_lowers : S.Lowers S.old 1 := by
  have ha := S.inverse_lowers r (by omega)
  have hb := S.block_lowers r (by omega) 1
  rw [block_one,Nat.add_sub_cancel_left] at hb
  rw [Nat.add_sub_cancel_left] at ha
  intro i hi a h j hj b h' e x
  rw [old,LinearMap.sub_apply,map_sub,ha _ hi _ h _ hj _ h' e,hb _ hi _ h _ hj _ h' e,sub_self]

end Nilsson.CycleRank.Strings
