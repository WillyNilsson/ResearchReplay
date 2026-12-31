module

public import Nilsson.RankPrior

/-! Compare the whole grade-r action with the primitive action of the
last unresolved degree. All compression laws are consequences of the
string identities and algebraicity of the earlier inverses. -/
@[expose] public section
noncomputable section
namespace Nilsson.CycleRank.Strings
open Module LinearMap Finset

variable {K E : Type*} [Field K] [AddCommGroup E] [Module K E]
    {r : ℕ} (S : Strings K E (r+1))

def insertRoot : S.root r →ₗ[K] S.grade r :=
  (S.inc r 0).codRestrict (S.grade r) (fun u =>
    S.mem_grade r 0 u (by omega) (by omega) (by omega))

def projectRoot : S.grade r →ₗ[K] S.root r :=
  (S.pr r 0).comp (S.grade r).subtype

theorem pr_raise (x : E) : S.pr r 1 (S.L x) = S.pr r 0 x := by
  rw [← S.total x,map_sum,map_sum,map_sum]
  refine sum_congr rfl fun i hi => ?_
  rw [map_sum,map_sum,map_sum]
  refine sum_congr rfl fun a ha => ?_
  have hi := Nat.le_of_lt_succ (mem_range.mp hi)
  rw [S.step _ hi]
  by_cases e : r = i ∧ 0 = a
  · rcases e with ⟨rfl,rfl⟩
    rw [S.same _ hi _ (by omega),S.same _ hi _ (by omega)]
  rw [S.other _ (by omega) _ (by omega) _ hi _ (by omega),
    S.other _ (by omega) _ (by omega) _ hi _ (by omega)]

theorem old_apply (x : S.grade r) :
    S.old (S.L x) = (x - S.insertRoot (S.projectRoot x)).val := by
  have he := ((S.inverts r (by omega)).1 x x.2).2
  rw [Nat.add_sub_cancel_left,pow_one] at he
  rw [old,LinearMap.sub_apply,he,unit,comp_apply,S.pr_raise]
  rfl

variable [CharZero K] [Module ℚ E] [IsScalarTower ℚ K E]
    (A : Subalgebra ℚ (End K E)) (hL : S.L ∈ A) (h : S.Prior A)

include h in
theorem compress_mem {f : End K (S.grade r)} (hf : f ∈ S.full A hL r) :
    S.projectRoot.comp (f.comp S.insertRoot) ∈ S.action A hL r (by omega) := by
  obtain ⟨z,hz,hl,he⟩ := hf
  rw [S.action_iff A hL r (by omega) (S.prior_rest A hL h r le_rfl),
    Nat.add_sub_cancel_left]
  refine ⟨z,hz,hl,?_⟩
  apply LinearMap.ext
  intro u
  change S.pr r 0 (z (S.inc r (r+1-r) u)) = S.pr r 0 (f (S.insertRoot u)).val
  rw [he,Nat.add_sub_cancel_left]
  change _ = S.pr r 0 (z (S.L (S.inc r 0 u)))
  rw [S.step _ (by omega)]

theorem lift_mem {f : End K (S.root r)} (hf : f ∈ S.action A hL r (by omega)) :
    S.insertRoot.comp (f.comp S.projectRoot) ∈ S.full A hL r := by
  rw [mem_action,Nat.add_sub_cancel_left] at hf
  have hl := S.block_lowers r (by omega) f
  rw [Nat.add_sub_cancel_left] at hl
  refine ⟨S.block r 0 1 f,hf,hl,?_⟩
  intro x
  change S.inc r 0 (f (S.pr r 0 x)) = S.inc r 0 (f (S.pr r 1 (S.L x)))
  rw [S.pr_raise]

def compression (h : S.Prior A) :
    Compression (S.action A hL r (by omega)) (S.full A hL r) where
  inc := S.insertRoot
  pr := S.projectRoot
  split := LinearMap.ext (fun u => S.same r (by omega) 0 (by omega) u)
  lower := ⟨S.old,S.old_mem A hL h,S.old_lowers,fun x => (S.old_apply x).symm⟩
  restrict _ hf := S.compress_mem A hL h hf
  extend _ hf := S.lift_mem A hL hf

end Nilsson.CycleRank.Strings
